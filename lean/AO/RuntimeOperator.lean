import AO.RuntimeGap

/-! A weighted resampling operator. Projection on each fibre is taken
with respect to the law tilted by the (possibly state-dependent) rate. -/
noncomputable section
open scoped Classical
open Finset
namespace AO.Chain

variable {Ω I Q : Type*} [Fintype Ω] [Fintype I]
  (μ : Law Ω) (obs : I → Ω → Q) (R : I → Ω → ℝ)
  (P : I → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))

structure Weighted : Prop where
  pos : ∀ i x, 0 < R i x
  fibre : ∀ i f x y, obs i x = obs i y → P i f x = P i f y
  orthogonal : ∀ i (f g : Ω → ℝ), (∀ x y, obs i x = obs i y → g x = g y) →
    ∑ x, μ.p x * R i x * (f x - P i f x) * g x = 0

def diff (i : I) (f : Ω → ℝ) (x : Ω) := R i x * (f x - P i f x)

def operator : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun f x := ∑ i, diff R P i f x
  map_add' := by
    intro f g
    ext x
    simp only [Pi.add_apply,diff,map_add, ←sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  map_smul' := by
    intro c f
    ext x
    simp only [Pi.smul_apply,diff,map_smul,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring

namespace Weighted

variable {μ obs R P}
omit [Fintype I] in
lemma at_site (w : Weighted μ obs R P) (i : I) (f g : Ω → ℝ) :
    pair μ f (diff R P i g) =
    ∑ x, μ.p x * R i x * (f x - P i f x) * (g x - P i g x) := by
  have h := w.orthogonal i g (P i f) (w.fibre i f)
  rw [← add_zero (∑ x, μ.p x * R i x * (f x - P i f x) * (g x - P i g x)),
    ← h, ← sum_add_distrib]
  unfold pair diff
  exact sum_congr rfl fun x _ => by ring

lemma pair_op (μ : Law Ω) (R : I → Ω → ℝ)
    (P : I → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (f g : Ω → ℝ) :
    pair μ f (operator R P g) = ∑ i, pair μ f (diff R P i g) := by
  simp only [operator,pair,LinearMap.coe_mk,AddHom.coe_mk,mul_sum]
  rw [sum_comm]

lemma adjoint (w : Weighted μ obs R P) (f g : Ω → ℝ) :
    pair μ f (operator R P g) = pair μ (operator R P f) g := by
  rw [pair_symm _ (operator R P f),pair_op,pair_op]
  apply sum_congr rfl
  intro i _
  rw [w.at_site,w.at_site]
  exact sum_congr rfl fun x _ => by ring

lemma energy (w : Weighted μ obs R P) (f : Ω → ℝ) :
    pair μ f (operator R P f) =
    ∑ i, ∑ x, μ.p x * R i x * (f x - P i f x)^2 := by
  rw [pair_op]
  apply sum_congr rfl
  intro i _
  rw [w.at_site]
  exact sum_congr rfl fun x _ => by ring

lemma positive (w : Weighted μ obs R P) (f : Ω → ℝ) :
    0 ≤ pair μ f (operator R P f) := by
  rw [w.energy]
  exact sum_nonneg fun i _ => sum_nonneg fun x _ =>
    mul_nonneg (mul_pos (μ.pos x) (w.pos i x)).le (sq_nonneg _)

lemma kernel (w : Weighted μ obs R P) (f : Ω → ℝ) (hz : operator R P f = 0)
    (i : I) (x : Ω) : f x = P i f x := by
  have h0 := (w.energy f).symm
  rw [hz] at h0
  simp only [pair,Pi.zero_apply,mul_zero,sum_const_zero] at h0
  have hnn (j : I) (y : Ω) := mul_nonneg (mul_pos (μ.pos y) (w.pos j y)).le
    (sq_nonneg (f y - P j f y))
  have h1 := (sum_eq_zero_iff_of_nonneg (fun j _ => sum_nonneg (fun y _ => hnn j y))).mp
    h0 i (mem_univ _)
  have h2 := (sum_eq_zero_iff_of_nonneg (fun y _ => hnn i y)).mp h1 x (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left
    (mul_pos (μ.pos x) (w.pos i x)).ne'))

omit [Fintype I] in
lemma minimize (w : Weighted μ obs R P) (i : I) (f g : Ω → ℝ)
    (hg : ∀ x y, obs i x = obs i y → g x = g y) :
    ∑ x, μ.p x * R i x * (f x - P i f x)^2 ≤
    ∑ x, μ.p x * R i x * (f x - g x)^2 := by
  have h := w.orthogonal i f (fun x => P i f x - g x)
    (fun x y h => by dsimp only; rw [w.fibre i f x y h,hg x y h])
  have ht :
      (∑ x, μ.p x * R i x * (f x - g x)^2) =
      (∑ x, μ.p x * R i x * (f x - P i f x)^2) +
      2 * (∑ x, μ.p x * R i x * (f x - P i f x) * (P i f x - g x)) +
      (∑ x, μ.p x * R i x * (P i f x - g x)^2) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [ht,h,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ =>
    mul_nonneg (mul_pos (μ.pos x) (w.pos i x)).le (sq_nonneg _))


lemma compare (w : Weighted μ obs R P) {m : ℝ} (hR : ∀ i x, R i x ≤ m) (f : Ω → ℝ) :
    pair μ f (operator R P f) ≤
      m * (∑ i, ∑ x, μ.p x * (act (site μ (obs i)) f x - f x)^2) := by
  rw [w.energy,mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine (w.minimize i f (act (site μ (obs i)) f)
    (fun _ _ h => site_const_on_fibre μ (obs i) f h)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [show (f x - act (site μ (obs i)) f x)^2 =
    (act (site μ (obs i)) f x - f x)^2 from by ring, mul_left_comm m, ← mul_assoc (μ.p x) m]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR i x) (μ.pos x).le)
    (sq_nonneg _)

lemma only_constants (w : Weighted μ obs R P)
    (connected : ∀ (f : Ω → ℝ), (∀ i x y, obs i x = obs i y → f x = f y) →
      ∀ x y, f x = f y) (f : Ω → ℝ) (hz : operator R P f = 0) :
    ∀ x y, f x = f y := by
  apply connected f
  intro i x y h
  exact (w.kernel f hz i x).trans ((w.fibre i f x y h).trans (w.kernel f hz i y).symm)

lemma gap (w : Weighted μ obs R P)
    (connected : ∀ (f : Ω → ℝ), (∀ i x y, obs i x = obs i y → f x = f y) →
      ∀ x y, f x = f y) (δ : ℝ) (hd : 0 < δ)
    (h : ∀ f, δ * pair μ f (operator R P f) ≤ pair μ (operator R P f) (operator R P f))
    (f : Ω → ℝ) (hf : mean μ f = 0) :
    δ * pair μ f f ≤ pair μ f (operator R P f) :=
  finite_gap μ (operator R P) w.adjoint (w.only_constants connected) w.positive δ hd h f hf

end Weighted
end AO.Chain
