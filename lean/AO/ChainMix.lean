import AO.Chain
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From a finite Poincaré inequality to an explicit mixing bound

This part is independent of the flag geometry. It gives the contraction
by a direct quadratic argument, then compares exact and perturbed walks.
-/

open Finset
open scoped Classical
noncomputable section

namespace AO.Chain
variable {Ω I Q : Type*} [Fintype Ω]

/-- The Poincaré inequality on the subspace of mean-zero functions. -/
def Gap (μ : Law Ω) (K : Ω → Ω → ℝ) (B : ℝ) : Prop :=
  ∀ f : Ω → ℝ, mean μ f = 0 →
    pair μ f f ≤ B * (pair μ f f - pair μ f (act K f))

def forward (K : Ω → Ω → ℝ) (p : Ω → ℝ) (y : Ω) : ℝ :=
  ∑ x, p x * K x y

/-- Starting from a specified state, use exactly t transitions. -/
def dist (K : Ω → Ω → ℝ) (start : Ω) : ℕ → Ω → ℝ
  | 0 => fun x => if x = start then 1 else 0
  | t+1 => forward K (dist K start t)

def centered (μ : Law Ω) (p : Ω → ℝ) (x : Ω) : ℝ := p x / μ.p x - 1

variable {μ : Law Ω} {K : Ω → Ω → ℝ} {B : ℝ}

theorem dist_prob (h : ∀ x y, 0 ≤ K x y) (start : Ω) (t : ℕ) :
    ∀ y, 0 ≤ dist K start t y := by
  induction t with
  | zero =>
    intro y
    simp only [dist]
    split <;> simp
  | succ t ih =>
    intro y
    rw [dist, forward]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (h x y)

theorem dist_total (h : ∀ x, ∑ y, K x y = 1) (start : Ω) (t : ℕ) :
    ∑ y, dist K start t y = 1 := by
  induction t with
  | zero => simp [dist]
  | succ t ih =>
    simp only [dist, forward]
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, h, mul_one] using ih

theorem centered_mean (μ : Law Ω) (p : Ω → ℝ) (h : ∑ x, p x = 1) :
    mean μ (centered μ p) = 0 := by
  simp only [mean, centered, mul_sub, mul_div_cancel₀ _ (μ.pos _).ne',
    mul_one, Finset.sum_sub_distrib, h, μ.total, sub_self]

theorem centered_forward (hK : Reversible μ K) (p : Ω → ℝ) :
    centered μ (forward K p) = act K (centered μ p) := by
  funext y
  simp only [centered, forward, act, Finset.sum_div, mul_sub, mul_one,
    Finset.sum_sub_distrib, hK.rows]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := (μ.pos x).ne'
  have hy := (μ.pos y).ne'
  field_simp
  linear_combination p x * hK.balance x y

theorem centered_initial (μ : Law Ω) (K : Ω → Ω → ℝ) (start : Ω) :
    pair μ (centered μ (dist K start 0)) (centered μ (dist K start 0)) =
      1 / μ.p start - 1 := by
  calc
    _ = ∑ x, (μ.p x + if x = start then 1 / μ.p x - 2 else 0) := by
      unfold pair
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [centered, dist]
      by_cases he : x = start
      · rw [if_pos he, if_pos he]
        have hx := (μ.pos x).ne'
        field_simp
        ring
      · simp only [if_neg he, zero_div, zero_sub, add_zero]
        ring
    _ = _ := by rw [Finset.sum_add_distrib, μ.total]; simp; ring

theorem weighted_abs_sq (μ : Law Ω) (f : Ω → ℝ) :
    (∑ x, μ.p x * |f x|)^2 ≤ pair μ f f := by
  let a := ∑ x, μ.p x * |f x|
  have h : 0 ≤ ∑ x, μ.p x * (|f x| - a)^2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (μ.pos x).le (sq_nonneg _)
  have he : (∑ x, μ.p x * (|f x| - a)^2) =
      pair μ f f - 2 * a * (∑ x, μ.p x * |f x|) + a^2 * (∑ x, μ.p x) := by
    unfold pair
    rw [Finset.mul_sum (a := a^2), Finset.mul_sum (a := 2 * a), ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sub_sq, sq_abs]
    ring
  rw [he, μ.total] at h
  change 0 ≤ pair μ f f - 2 * a * a + a^2 * 1 at h
  change a^2 ≤ pair μ f f
  linarith

theorem centered_abs_sq (μ : Law Ω) (p : Ω → ℝ) :
    (∑ x, |p x - μ.p x|)^2 ≤ pair μ (centered μ p) (centered μ p) := by
  have h : (∑ x, |p x - μ.p x|) = ∑ x, μ.p x * |centered μ p x| := by
    refine Finset.sum_congr rfl fun x _ => ?_
    calc
      _ = |μ.p x * centered μ p x| := by
        rw [centered, mul_sub, mul_div_cancel₀ _ (μ.pos x).ne', mul_one]
      _ = _ := by rw [abs_mul, abs_of_pos (μ.pos x)]
  rw [h]
  exact weighted_abs_sq μ _

theorem Gap.rayleigh (hg : Gap μ K B) (hp : 0 < B)
    (f : Ω → ℝ) (hf : mean μ f = 0) :
    pair μ f (act K f) ≤ (1 - 1 / B) * pair μ f f := by
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  have h := (div_le_iff₀ hp).mpr (by simpa only [mul_comm B] using hg f hf :
    pair μ f f ≤ (pair μ f f - pair μ f (act K f)) * B)
  linarith

theorem Gap.contract (hg : Gap μ K B) (hB : 1 < B)
    (hr : Reversible μ K) (hps : ∀ f, 0 ≤ pair μ f (act K f))
    (f : Ω → ℝ) (hf : mean μ f = 0) :
    pair μ (act K f) (act K f) ≤ (1 - 1 / B)^2 * pair μ f f := by
  let q := 1 - 1 / B
  have hp : 0 < B := lt_trans zero_lt_one hB
  have hq : 0 < q := sub_pos.mpr ((div_lt_one hp).mpr hB)
  let g := act K f
  have hm : mean μ g = 0 := by rw [show g = _ from rfl, hr.stationary, hf]
  have ha : act K (fun x => q * f x - g x) = fun x => q * g x - act K g x := by
    funext x
    change (∑ y, K x y * (q * f y - g y)) =
      q * (∑ y, K x y * f y) - ∑ y, K x y * g y
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hqf : 0 ≤ q^2 * pair μ f g - q * pair μ f (act K g) -
      q * pair μ g g + pair μ g (act K g) := by
    have h := hps (fun x => q * f x - g x)
    rw [ha] at h
    apply le_trans h
    apply le_of_eq
    unfold pair
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hr.adjoint f g] at hqf
  change 0 ≤ q^2 * pair μ f g - q * pair μ g g - q * pair μ g g +
    pair μ g (act K g) at hqf
  have h1 : pair μ f g ≤ q * pair μ f f := hg.rayleigh hp f hf
  have h2 : pair μ g (act K g) ≤ q * pair μ g g := hg.rayleigh hp g hm
  change pair μ g g ≤ q^2 * pair μ f f
  apply le_of_mul_le_mul_left _ hq
  linarith only [hqf, h2, mul_le_mul_of_nonneg_left h1 (sq_nonneg q)]

theorem Gap.dist_l2 (hg : Gap μ K B) (hB : 1 < B)
    (hr : Reversible μ K) (hps : ∀ f, 0 ≤ pair μ f (act K f))
    (start : Ω) {M : ℝ} (hinit : 1 ≤ M^2 * μ.p start) (t : ℕ) :
    pair μ (centered μ (dist K start t)) (centered μ (dist K start t)) ≤
      (M * (1 - 1 / B)^t)^2 := by
  induction t with
  | zero =>
    rw [centered_initial, pow_zero, mul_one]
    linarith [(div_le_iff₀ (μ.pos start)).mpr hinit]
  | succ t ih =>
    rw [dist, centered_forward hr]
    have hm := centered_mean μ _ (dist_total hr.rows start t)
    refine (hg.contract hB hr hps _ hm).trans ?_
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans (le_of_eq ?_)
    ring

variable [Fintype I] [Nonempty I]

/-- Explicit L¹ bound, whose half is the total variation distance. -/
theorem mixing (μ : Law Ω) (obs : I → Ω → Q) (start : Ω) {M B : ℝ}
    (hM : 0 ≤ M) (hB : 1 < B) (hinit : 1 ≤ M^2 * μ.p start)
    (hgap : Gap μ (heat μ obs) B) (t : ℕ) :
    ∑ x, |dist (heat μ obs) start t x - μ.p x| ≤ M * Real.exp (-(t : ℝ) / B) := by
  have hq : 0 ≤ 1 - 1/B := sub_nonneg.mpr
    ((div_le_one (lt_trans zero_lt_one hB)).mpr hB.le)
  have h1 := (centered_abs_sq μ _).trans
    (hgap.dist_l2 hB (heat_reversible μ obs) (heat_psd μ obs) start hinit t)
  have h2 := (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (mul_nonneg hM (pow_nonneg hq t))).mp h1
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ hM)
  have h3 : 1 - 1/B ≤ Real.exp (-1/B) := by
    rw [sub_eq_add_neg, add_comm, ← neg_div]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ hq h3 t).trans ?_
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  ring

end AO.Chain
