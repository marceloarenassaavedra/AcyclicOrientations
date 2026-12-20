import AO.Statistic
import AO.Confidence
import AO.ChainArithmetic

/-!
# Integer representation of the actual estimator on flags

One factorial is shared by the correction at all stages. The sample mean,
the clipped deletion ratio and the reciprocal product are computed by
natural-number arithmetic without any rounding of the output.
-/

open Finset AO.Profiles AO.Flats AO.Sampling
open scoped Classical
noncomputable section

namespace AO.Profiles

def corrNum : List ℕ → ℕ
  | [] => 1
  | a :: xs => (a + xs.sum + 1) * corrNum xs

theorem correction_ratio (xs : List ℕ) : correction xs = (corrNum xs:ℝ) / den xs := by
  induction xs with
  | nil => simp [correction,corrNum,den]
  | cons a xs ih =>
    rw [correction,corrNum,den,ih,div_mul_div_comm,Nat.cast_mul,Nat.cast_mul,Nat.cast_succ]

def corrTickets (m : ℕ) (xs : List ℕ) := corrNum xs * (m.factorial / den xs)

theorem corrTickets_spec {xs : List ℕ} {m : ℕ} (hx : good xs) (he : xs.sum ≤ m) :
    correction xs = (corrTickets m xs:ℝ) / m.factorial := by
  obtain ⟨hlo,hle,_⟩ := ratio_bounds hx he
  have hd : 0 < (den xs:ℝ) := by exact_mod_cast (hlo.trans hle : 1 ≤ den xs)
  have hm : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [corrTickets,correction_ratio,div_eq_div_iff hd.ne' hm.ne']
  exact_mod_cast (by rw [mul_assoc,Nat.div_mul_cancel (den_dvd hx he)] :
    corrNum xs * m.factorial =
      corrNum xs * (m.factorial / den xs) * den xs)

end AO.Profiles

namespace AO.Input

variable {p n M : ℕ} {E : Type} [Fintype E] (G : Input E p n)

def common (_G : Input E p n) := (Fintype.card E).factorial

def valueNum (i : Fin p) (z : G.State i) : ℕ :=
  if z.val (0 : Fin (n+1)).succ = {G.label i} then
    corrTickets (Fintype.card E) (profile z).dropLast else 0

theorem valueNum_spec (i : Fin p) (z : G.State i) :
    G.X i z = (valueNum G i z : ℝ) / common G := by
  have hg : good (profile z).dropLast :=
    fun a ha => profile_good z a ((profile z).dropLast_subset ha)
  have he : (profile z).dropLast.sum ≤ Fintype.card E := by
    have hl := (profile z).dropLast_sublist.sum_le_sum (fun a _ => Nat.zero_le a)
    exact hl.trans ((profile_sum z).le.trans (card_le_univ _))
  unfold X valueNum common
  split
  · exact corrTickets_spec hg he
  · simp

def meanNum (i : Fin p) (x : Fin M → G.State i) := ∑ j, valueNum G i (x j)
def meanDen (M : ℕ) := common G * M

theorem mean_spec (i : Fin p) (x : Fin M → G.State i) :
    Law.sampleMean M (G.X i) x = (meanNum G i x:ℝ) / meanDen G M := by
  unfold Law.sampleMean meanNum meanDen
  simp_rw [fun j => valueNum_spec G i (x j)]
  rw [← sum_div,div_div,Nat.cast_sum,Nat.cast_mul]

/-- Clipping to 1/r with a common denominator r*d. -/
def clipped (r u d : ℕ) := max d (r * (d - u))

theorem clipped_spec {r : ℕ} (hr : 0 < r) (u d : ℕ) (hd : 0 < d) :
    clip r (1 - (u:ℝ)/d) = (clipped r u d:ℝ) / (r*d : ℕ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have ha : (1:ℝ)/r = (d:ℝ) / ((r:ℝ)*d) := by field_simp
  rw [clip,clipped,Nat.cast_max,Nat.cast_mul,Nat.cast_mul,← max_div_div_right (by positivity),← ha]
  by_cases h : u ≤ d
  · rw [Nat.cast_sub h]
    congr 1
    field_simp
    ring
  · have hu : 1 ≤ (u:ℝ)/d := (one_le_div hd').mpr (by exact_mod_cast le_of_not_ge h)
    rw [max_eq_left ((sub_nonpos.mpr hu).trans (by positivity : (0:ℝ) ≤ 1/r)),
      Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    simp only [Nat.cast_zero,mul_zero,zero_div]
    exact (max_eq_left (by positivity : (0:ℝ) ≤ 1/r)).symm

def ratioNum (i : Fin p) (x : Fin M → G.State i) :=
  clipped (n+1) (meanNum G i x) (meanDen G M)

def ratioDen (M : ℕ) := (n+1) * meanDen G M

theorem meanDen_pos (hM : 0 < M) : 0 < meanDen G M := Nat.mul_pos (Nat.factorial_pos _) hM

theorem ratio_spec (hM : 0 < M) (i : Fin p) (x : Fin M → G.State i) :
    clip (n+1:ℕ) (1 - Law.sampleMean M (G.X i) x) = (ratioNum G i x:ℝ) / ratioDen G M ∧
    0 < ratioNum G i x := by
  have hd := meanDen_pos G hM
  rw [mean_spec G i x]
  exact ⟨clipped_spec (Nat.succ_pos n) _ _ hd,hd.trans_le (le_max_left _ _)⟩

/-- Integer output is the reciprocal of the product of clipped ratios. -/
def resultNum (M : ℕ) := (ratioDen G M)^p
def resultDen (x : (i : Fin p) → Fin M → G.State i) :=
  ∏ i, ratioNum G i (x i)

theorem result_spec (hM : 0 < M) (x : (i : Fin p) → Fin M → G.State i) :
    answer (n+1:ℕ) G.X x = (resultNum G M:ℝ) / resultDen G x ∧
    0 < resultDen G x := by
  have h i := ratio_spec G hM i (x i)
  refine ⟨?_,prod_pos (fun i _ => (h i).2)⟩
  · unfold answer resultNum resultDen
    simp_rw [fun i => (h i).1]
    rw [prod_div_distrib,one_div,inv_div,prod_const,card_univ,Fintype.card_fin,
      Nat.cast_prod,Nat.cast_pow]

end AO.Input
