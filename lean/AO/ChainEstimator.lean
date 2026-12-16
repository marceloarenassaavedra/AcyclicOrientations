import AO.Algorithm
import AO.ChainArithmetic

/-!
# Integer representation of the actual estimator on flags

One factorial is shared by the correction at all stages. The sample mean,
the clipped deletion ratio and the reciprocal product are computed by
natural-number arithmetic without any rounding of the output.
-/

open Finset AO.Orientation AO.Profiles AO.Flats AO.Sampling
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
    correction xs = (corrTickets m xs:ℝ) / m.factorial ∧
    corrTickets m xs ≤ (xs.length+1) * m.factorial := by
  obtain ⟨hlo,hle,_⟩ := ratio_bounds hx he
  have hd : 0 < (den xs:ℝ) := by exact_mod_cast (hlo.trans hle : 1 ≤ den xs)
  have hm : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hr : correction xs = (corrTickets m xs:ℝ) / m.factorial := by
    rw [corrTickets,correction_ratio,div_eq_div_iff hd.ne' hm.ne']
    exact_mod_cast (by rw [mul_assoc,Nat.div_mul_cancel (den_dvd hx he)] :
      corrNum xs * m.factorial =
        corrNum xs * (m.factorial / den xs) * den xs)
  have hc := (correction_bounds hx).2
  rw [hr,div_le_iff₀ hm] at hc
  exact ⟨hr,by exact_mod_cast hc⟩

end AO.Profiles

namespace AO.Algorithm.Arithmetic

variable {p n M : ℕ} {V : Type} [Fintype V] (G : Graph V (Fin p))

def common (_G : Graph V (Fin p)) := (Fintype.card V + p).factorial

def valueNum (i : Fin p) (z : State G n i) : ℕ :=
  if z.val (0 : Fin (n+1)).succ = {(φ G i).e} then
    corrTickets (Fintype.card V + p) (profile z).dropLast else 0

theorem valueNum_spec (i : Fin p) (z : State G n i) :
    X G n i z = (valueNum G i z : ℝ) / common G ∧
    valueNum G i z ≤ (n+1) * common G := by
  have hg : good (profile z).dropLast :=
    fun a ha => profile_good z a ((profile z).dropLast_subset ha)
  have he : (profile z).dropLast.sum ≤ Fintype.card V + p := by
    have hl := (profile z).dropLast_sublist.sum_le_sum (fun a _ => Nat.zero_le a)
    have hlen : (profile z).sum = size G i := profile_sum z
    rw [hlen,size_eq] at hl
    omega
  have h := corrTickets_spec hg he
  rw [List.length_dropLast,profile_length,Nat.add_sub_cancel] at h
  unfold X Contraction.value valueNum common
  split
  · exact h
  · simp

def meanNum (i : Fin p) (x : Fin M → State G n i) := ∑ j, valueNum G i (x j)
def meanDen (M : ℕ) := common G * M

theorem mean_spec (i : Fin p) (x : Fin M → State G n i) :
    Law.sampleMean M (X G n i) x = (meanNum G i x:ℝ) / meanDen G M ∧
    meanNum G i x ≤ (n+1) * meanDen G M := by
  constructor
  · unfold Law.sampleMean meanNum meanDen
    simp_rw [(fun j => (valueNum_spec G i (x j)).1)]
    rw [← sum_div,div_div,Nat.cast_sum,Nat.cast_mul]
  · calc
      _ ≤ ∑ _ : Fin M, (n+1) * common G := sum_le_sum fun j _ => (valueNum_spec G i (x j)).2
      _ = _ := by simp [meanDen]; ring

/-- Numerator of the clipped ratio over the doubled mean denominator.
The subtraction saturates at one half independently of the sample. -/
def clipped (u d : ℕ) := d + (d - 2*u)

theorem clipped_spec (u d : ℕ) (hd : 0 < d) :
    clip (1 - (u:ℝ)/d) = (clipped u d:ℝ) / (2*d : ℕ) ∧
    d ≤ clipped u d ∧ clipped u d ≤ 2*d := by
  refine ⟨?_,by unfold clipped; omega,by unfold clipped; omega⟩
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hu : 0 ≤ (u:ℝ)/d := by positivity
  rw [clip,min_eq_right (by linarith : 1 - (u:ℝ)/d ≤ 1),clipped,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h : 2*u ≤ d
  · have h₁ : (u:ℝ)/d ≤ 1/2 := (div_le_div_iff₀ hd' (by norm_num : (0:ℝ)<2)).mpr
      (by linarith [show (2:ℝ)*u ≤ d by exact_mod_cast h])
    rw [max_eq_right (by linarith), Nat.cast_add,Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  · have h₁ : 1/2 ≤ (u:ℝ)/d := (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) hd').mpr
      (by linarith [show (d:ℝ) ≤ 2*u by exact_mod_cast (le_of_not_ge h)])
    rw [max_eq_left (by linarith),Nat.sub_eq_zero_of_le (le_of_not_ge h),add_zero]
    field_simp

def ratioNum (i : Fin p) (x : Fin M → State G n i) :=
  clipped (meanNum G i x) (meanDen G M)

def ratioDen (M : ℕ) := 2 * meanDen G M

theorem meanDen_pos (hM : 0 < M) : 0 < meanDen G M := Nat.mul_pos (Nat.factorial_pos _) hM

theorem ratio_spec (hM : 0 < M) (i : Fin p) (x : Fin M → State G n i) :
    clip (1 - Law.sampleMean M (X G n i) x) = (ratioNum G i x:ℝ) / ratioDen G M ∧
    0 < ratioNum G i x ∧ ratioNum G i x ≤ ratioDen G M := by
  rw [(mean_spec G i x).1]
  have hd := meanDen_pos G hM
  obtain ⟨hval,hlo,hhi⟩ := clipped_spec (meanNum G i x) _ hd
  exact ⟨hval,hd.trans_le hlo,hhi⟩

/-- Integer output is the reciprocal of the product of clipped ratios. -/
def resultNum (M : ℕ) := (ratioDen G M)^p
def resultDen (x : (i : Fin p) → Fin M → State G n i) :=
  ∏ i, ratioNum G i (x i)

theorem result_spec (hM : 0 < M) (x : (i : Fin p) → Fin M → State G n i) :
    answer (X G n) x = (resultNum G M:ℝ) / resultDen G x ∧
    0 < resultDen G x ∧ resultDen G x ≤ resultNum G M := by
  have h i := ratio_spec G hM i (x i)
  refine ⟨?_,prod_pos (fun i _ => (h i).2.1),?_⟩
  · unfold answer resultNum resultDen
    simp_rw [fun i => (h i).1]
    rw [prod_div_distrib,one_div,inv_div,prod_const,card_univ,Fintype.card_fin,
      Nat.cast_prod,Nat.cast_pow]
  · calc
      _ ≤ ∏ _ : Fin p, ratioDen G M :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => (h i).2.2)
      _ = _ := by simp [resultNum]

def stageBits (p r M : ℕ) := (r+p)^2 + M + r + 1
def resultBits (p r M : ℕ) := stageBits p r M * (p+1)

theorem stage_bits (hn : Fintype.card V = n+1) (i : Fin p) (x : Fin M → State G n i) :
    let b := stageBits p (n+1) M
    meanNum G i x < 2^b ∧ ratioDen G M < 2^b ∧ ratioNum G i x < 2^b := by
  intro b
  let r := n+1
  let m := r+p
  have hc : common G ≤ 2^(m^2) := by
    unfold common
    rw [hn]
    refine (Nat.factorial_le_pow m).trans ?_
    rw [sq,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hd : meanDen G M < 2^(m^2+M) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right M hc).trans_lt
      (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity))
  have hb : meanDen G M * 2^r < 2^(m^2+M+r) := by
    rw [pow_add (2:ℕ) (m^2+M) r]
    exact Nat.mul_lt_mul_of_pos_right hd (by positivity)
  have hb' : meanDen G M * 2^r < 2^b :=
    hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _))
  have h2 : 2 ≤ 2^r := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ r from Nat.succ_pos _)
  have hden : ratioDen G M < 2^b := by
    rw [ratioDen,mul_comm]
    exact (Nat.mul_le_mul_left _ h2).trans_lt hb'
  refine ⟨(mean_spec G i x).2.trans_lt ?_,hden,?_⟩
  · rw [mul_comm]
    exact (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans_lt hb'
  · have h : ratioNum G i x ≤ ratioDen G M := by unfold ratioNum clipped ratioDen; omega
    exact h.trans_lt hden

theorem result_bits (hM : 0 < M) (hp : 0 < p) (hn : Fintype.card V = n+1)
    (x : (i : Fin p) → Fin M → State G n i) :
    answer (X G n) x = (resultNum G M:ℝ) / resultDen G x ∧
    0 < resultDen G x ∧ resultDen G x ≤ resultNum G M ∧
    resultNum G M < 2^resultBits p (n+1) M := by
  obtain ⟨heq,hlo,hhi⟩ := result_spec G hM x
  refine ⟨heq,hlo,hhi,?_⟩
  let i : Fin p := ⟨0,hp⟩
  have h := (stage_bits G hn i (x i)).2.1
  rw [resultNum,resultBits,pow_mul]
  exact (Nat.pow_le_pow_left h.le p).trans_lt
    (pow_lt_pow_right₀ (one_lt_pow₀ (by decide : 1 < 2)
      (by unfold stageBits; omega)) (Nat.lt_succ_self _))

end AO.Algorithm.Arithmetic
