import AO.Sampling

/-! Error budget for deletion ratios. The products are controlled on both sides
by a finite Bernoulli bound, avoiding a logarithmic estimate. -/
namespace AO.Sampling
noncomputable section
open Finset

def clip (z : ℝ) := max (1/2) (min 1 z)

theorem clip_mem (z : ℝ) : 1/2 ≤ clip z ∧ clip z ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_dist {r z : ℝ} (hr : 1/2 ≤ r ∧ r ≤ 1) :
    |clip z - r| ≤ |z-r| := by
  rw [abs_le]
  have h : -|z-r| ≤ z-r ∧ z-r ≤ |z-r| := abs_le.mp le_rfl
  unfold clip
  constructor
  · rw [le_sub_iff_add_le]
    exact le_max_of_le_right (le_min (by linarith [abs_nonneg (z-r)]) (by linarith))
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [abs_nonneg (z-r)]) (min_le_of_right_le (by linarith))

private theorem prod_lower {I : Type} [Fintype I] (f : I → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hf : ∀ i, 0 ≤ f i ∧ 1 - a ≤ f i) :
    1 - (Fintype.card I : ℝ) * a ≤ ∏ i, f i := by
  have aux (s : Finset I) : 1 - (s.card : ℝ) * a ≤ ∏ i ∈ s, f i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      rw [prod_insert his, card_insert_of_not_mem his, Nat.cast_add, Nat.cast_one]
      by_cases h : 0 ≤ 1 - (s.card : ℝ)*a
      · have hmul := mul_le_mul (hf i).2 ih h (hf i).1
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sq_nonneg a)]
      · have := mul_nonneg (hf i).1 (prod_nonneg (s := s) fun j _ => (hf j).1)
        linarith
  simpa using aux univ

variable {p : ℕ}

theorem ratio_lower {a b ξ : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) (hξ : 0 ≤ ξ)
    (h : |a-b| ≤ ξ) : 0 ≤ a / b ∧ 1-2*ξ ≤ a / b := by
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  apply (le_div_iff₀ (by linarith : 0 < b)).mpr
  nlinarith [(abs_le.mp h).1]

theorem product_accuracy (R S : Fin p → ℝ) (A ε ξ : ℝ)
    (hε : 0 < ε ∧ ε ≤ 1) (hξ : 0 ≤ ξ) (hbudget : (p : ℝ)*ξ ≤ ε/8)
    (hR : ∀ i, 1/2 ≤ R i) (hS : ∀ i, 1/2 ≤ S i)
    (hclose : ∀ i, |S i - R i| ≤ ξ)
    (hA : 0 < A) (htel : (∏ i, R i) * A = 1) :
    |1/(∏ i, S i) - A| ≤ ε * A := by
  have hl := prod_lower (fun i => R i / S i) (2*ξ) (by positivity) (fun i =>
    ratio_lower (hR i) (hS i) hξ ((abs_sub_comm _ _).le.trans (hclose i)))
  have hu := prod_lower (fun i => S i / R i) (2*ξ) (by positivity) (fun i =>
    ratio_lower (hS i) (hR i) hξ (hclose i))
  rw [Fintype.card_fin, prod_div_distrib] at hl hu
  have hposS : 0 < ∏ i, S i := prod_pos (fun i _ => by linarith [hS i])
  have hposR : 0 < ∏ i, R i := prod_pos (fun i _ => by linarith [hR i])
  have low : (1-ε/4) * (∏ i, S i) ≤ ∏ i, R i :=
    (le_div_iff₀ hposS).mp (by linarith)
  have up : (1-ε/4) * (∏ i, R i) ≤ ∏ i, S i :=
    (le_div_iff₀ hposR).mp (by linarith)
  have a : (1-ε/4) * (∏ i, S i) * A ≤ 1 :=
    (mul_le_mul_of_nonneg_right low hA.le).trans_eq htel
  have b : 1-ε/4 ≤ (∏ i, S i) * A := by
    have c := mul_le_mul_of_nonneg_right up hA.le
    rwa [mul_assoc, htel, mul_one] at c
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hposS]
    nlinarith only [a, mul_nonneg hε.1.le (mul_nonneg hA.le hposS.le)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hposS]
    nlinarith only [b, mul_le_mul_of_nonneg_left b hε.1.le, hε.1, mul_le_mul_of_nonneg_left hε.2 hε.1.le]

/-- Ratios of successive counts telescope with no rounding error. -/
theorem telescope (a : ℕ → ℝ) (ha : ∀ i ≤ p, 0 < a i) :
    (∏ i : Fin p, a (i.val + 1) / a i.val) * a 0 = a p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_last, Fin.coe_castSucc]
    have hs := ih (fun i hi => ha i (by omega))
    have hne := (ha p (by omega)).ne'
    rw [mul_right_comm, hs]
    field_simp

end
end AO.Sampling

