import AO.ChainMix

/-!
# Perturbation and the number of steps

The implemented transition matrix J is allowed to differ from the exact
heat bath K. The assumption on row-wise L¹ error is kept explicit.
-/

open Finset
open scoped Classical
noncomputable section

namespace AO.Chain
variable {Ω I Q : Type*} [Fintype Ω]
variable {J K : Ω → Ω → ℝ} {δ : ℝ}

/-- A one-step L¹ estimate, using the triangle inequality and nonnegative rows. -/
theorem one_step_error {p q : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (hk : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y = 1)
    (hclose : ∀ x, ∑ y, |J x y - K x y| ≤ δ) :
    ∑ y, |forward J p y - forward K q y| ≤ δ + ∑ x, |p x - q x| := by
  calc
    _ ≤ ∑ y, ∑ x, (p x * |J x y - K x y| + |p x - q x| * K x y) := by
      refine Finset.sum_le_sum fun y _ => ?_
      unfold forward
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [show p x * J x y - q x * K x y =
          p x * (J x y - K x y) + (p x - q x) * K x y from by ring]
      refine (abs_add _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hp x), abs_of_nonneg (hk x y)]
    _ ≤ ∑ x, (p x * δ + |p x - q x|) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr x, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_left (hclose x) (hp x)) le_rfl
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ht, one_mul]

theorem dist_error (start : Ω) (t : ℕ)
    (hj : ∀ x y, 0 ≤ J x y) (hs : ∀ x, ∑ y, J x y = 1)
    (hk : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y = 1)
    (hclose : ∀ x, ∑ y, |J x y - K x y| ≤ δ) :
    ∑ x, |dist J start t x - dist K start t x| ≤ (t : ℝ) * δ := by
  induction t with
  | zero => simp [dist]
  | succ t ih =>
    simp only [dist, Nat.cast_succ]
    refine (one_step_error (dist_prob hj start t) (dist_total hs start t) hk hr hclose).trans ?_
    linarith

theorem exp_budget {M B δ T : ℝ}
    (hM : 0 < M) (hB : 1 < B) (hδ : 0 < δ)
    (hT : B * (Real.log M + Real.log (1 / δ)) ≤ T) :
    M * Real.exp (-T / B) ≤ δ := by
  have hb : 0 < B := lt_trans zero_lt_one hB
  have h := (le_div_iff₀ hb).mpr (by simpa only [mul_comm B] using hT :
      (Real.log M + Real.log (1 / δ)) * B ≤ T)
  rw [Real.log_div one_ne_zero hδ.ne', Real.log_one] at h
  calc
    _ = Real.exp (Real.log M + -T / B) := by rw [Real.exp_add, Real.exp_log hM]
    _ ≤ Real.exp (Real.log δ) := by
      rw [Real.exp_le_exp, neg_div]
      linarith
    _ = δ := Real.exp_log hδ

/-- Rounding and burn-in each use at most half the TV budget. -/
theorem budget [Fintype I] [Nonempty I]
    (μ : Law Ω) (obs : I → Ω → Q) (start : Ω) {J : Ω → Ω → ℝ} {M B δ : ℝ} {T : ℕ}
    (hM : 0 < M) (hB : 1 < B) (hinit : 1 ≤ M^2 * μ.p start)
    (hgap : Gap μ (heat μ obs) B) (hδ : 0 < δ) (ht : 0 < T)
    (hT : B * (Real.log M + Real.log (1/δ)) ≤ T)
    (hJ : ∀ x y, 0 ≤ J x y) (hrows : ∀ x, ∑ y, J x y = 1)
    (hclose : ∀ x, ∑ y, |J x y - heat μ obs x y| ≤ δ / T) :
    ∑ x, |dist J start T x - μ.p x| ≤ 2 * δ := by
  have h := heat_reversible μ obs
  have h₁ := dist_error start T hJ hrows h.prob h.rows hclose
  rw [mul_div_cancel₀ _ (by exact_mod_cast ht.ne' : (T : ℝ) ≠ 0)] at h₁
  have h₂ := (mixing μ obs start hM.le hB hinit hgap T).trans (exp_budget hM hB hδ hT)
  calc
    _ ≤ ∑ x, (|dist J start T x - dist (heat μ obs) start T x| +
              |dist (heat μ obs) start T x - μ.p x|) := by
      exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _
    _ ≤ 2 * δ := by rw [Finset.sum_add_distrib]; linarith

end AO.Chain
