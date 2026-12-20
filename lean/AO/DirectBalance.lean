import AO.DirectTilt

/-! Comparing the two finite probability measures uniformly. -/
open Finset AO.Flats AO.Chain
open scoped Classical
noncomputable section
namespace AO.Direct

private lemma product_lower {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (h : ∀ i, 0 ≤ a i) (h' : ∀ i, a i ≤ 1) :
    1 - (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h' i)))
    have := mul_nonneg (h i) (sum_nonneg (s := s) (fun j _ => h j))
    linarith

variable {E : Type} [Fintype E] {G : Minor E} {r : ℕ}

theorem r_le (x : Flag G r) : r ≤ Fintype.card E := by
  refine le_trans ?_ (Finset.card_le_univ G.top)
  simpa only [profile_sum,profile_length] using Profiles.size_lower (profile_good x)

theorem rightShare_nonneg (i : Fin (r-1)) (x : Flag G r) : 0 ≤ rightShare i x := by
  have he : (left i).succ = (right i).castSucc := rfl
  unfold rightShare β
  rw [size_add x (left i),he,size_add x (right i)]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (adj_card _ _).le)
    (mul_nonneg (by positivity) (adj_card _ (left i)).le)

theorem leftShare_nonneg (i : Fin (r-1)) (x : Flag G r) : 0 ≤ leftShare i x := by
  have hm : (1:ℝ) ≤ Fintype.card E :=
    (card_pos x (left i)).trans (Nat.cast_le.mpr (card_le_univ _))
  unfold leftShare γ
  rw [size_add x (left i)]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (adj_nonneg hm (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_univ _))))
    (mul_nonneg (by positivity) (adj_card _ _).le)

theorem weight_bounds (hm : 1 ≤ Fintype.card E) (x : Flag G r) :
    Profiles.weight (profile x) ≤ weight x ∧ weight x ≤ 2 * Profiles.weight (profile x) := by
  let m : ℝ := Fintype.card E
  have hm1 : 1 ≤ m := by unfold m; exact_mod_cast hm
  have hm0 : 0 < m := zero_lt_one.trans_le hm1
  let a : Fin r → ℝ := fun i => eps m * (x.val i.succ).card
  have he := eps_pos hm0
  have ha (i : Fin r) : 0 ≤ a i := mul_nonneg he.le (Nat.cast_nonneg _)
  have ha' (i : Fin r) : a i ≤ 1 :=
    (small hm1 (Nat.cast_le.mpr (card_le_univ _))).trans (by norm_num)
  have hsum : ∑ i, a i ≤ 1/4 := by
    calc
      _ ≤ ∑ _i : Fin r, eps m * m := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) he.le
      _ = (r:ℝ) * (eps m * m) := by simp
      _ ≤ m * (eps m * m) := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (r_le x)) (by positivity)
      _ = 1/4 := by unfold eps; field_simp; ring
  have hlo : 1/2 ≤ ∏ i, (1-a i) := le_trans (by linarith) (product_lower _ _ ha ha')
  have hhi : ∏ i, (1-a i) ≤ 1 :=
    prod_le_one (fun i _ => sub_nonneg.mpr (ha' i)) (fun i _ => sub_le_self _ (ha i))
  have hprod : Profiles.weight (profile x) = weight x * ∏ i, (1-a i) := by
    rw [profile_weight,weight,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hp : 0 < 1 - a i := by
      have hh : a i ≤ 1/4 := small hm1 (Nat.cast_le.mpr (card_le_univ _))
      linarith
    change (delta x i:ℝ) / (x.val i.succ).card =
      (delta x i:ℝ) / adj m (x.val i.succ).card * (1 - a i)
    rw [adj_factor]
    change _ = (delta x i:ℝ) / ((x.val i.succ).card * (1-a i)) * (1-a i)
    rw [← div_div, div_mul_cancel₀ _ hp.ne']
  rw [hprod]
  have hw := (weight_pos x).le
  exact ⟨mul_le_of_le_one_right hw hhi,by linarith [mul_le_mul_of_nonneg_left hlo hw]⟩

variable [Nonempty (Flag G r)]

theorem law_bounds (hm : 1 ≤ Fintype.card E) (x : Flag G r) :
    (prob G r).p x ≤ 2 * (TiltLaw G r).p x ∧
    (TiltLaw G r).p x ≤ 2 * (prob G r).p x := by
  let a (z : Flag G r) := Profiles.weight (profile z)
  let b (z : Flag G r) := weight z
  have ha (z : Flag G r) : 0 < a z := Profiles.weight_pos (profile_good z)
  have hb (z : Flag G r) : 0 < b z := weight_pos z
  have A : 0 < ∑ z, a z := sum_pos (fun z _ => ha z) univ_nonempty
  have B : 0 < ∑ z, b z := sum_pos (fun z _ => hb z) univ_nonempty
  have h : ∑ z, a z ≤ ∑ z, b z := sum_le_sum fun z _ => (weight_bounds hm z).1
  have g : ∑ z, b z ≤ 2 * ∑ z, a z := by
    rw [mul_sum]; exact sum_le_sum fun z _ => (weight_bounds hm z).2
  have h1 : a x ≤ b x := (weight_bounds hm x).1
  have h2 : b x ≤ 2 * a x := (weight_bounds hm x).2
  change a x / (∑ z, a z) ≤ 2 * (b x / (∑ z, b z)) ∧
    b x / (∑ z, b z) ≤ 2 * (a x / (∑ z, a z))
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ A B,div_le_div_iff₀ B A]
  exact ⟨by linarith [mul_le_mul h1 g B.le (hb x).le],
    mul_le_mul h2 h A.le (by have := ha x; positivity)⟩

end AO.Direct
