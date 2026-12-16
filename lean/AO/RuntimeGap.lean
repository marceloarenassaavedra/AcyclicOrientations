import AO.ChainMix
import Mathlib.LinearAlgebra.FiniteDimensional

/-! The finite weighted analogue of Bochner's argument. It requires
neither diagonalization nor square roots of the stationary masses. -/
open Finset
open scoped Classical
noncomputable section
namespace AO.Chain
variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (D : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))

private lemma centered_solve
    (hD : ∀ f g, pair μ f (D g) = pair μ (D f) g)
    (zero : ∀ f, D f = 0 → ∀ x y, f x = f y)
    (f : Ω → ℝ) (hf : mean μ f = 0) : ∃ g, D g = f := by
  by_cases hi : Function.Injective D
  · exact LinearMap.surjective_of_injective hi f
  have hx : ∃ z, D z = 0 ∧ z ≠ 0 := by
    by_contra! h
    exact hi (injective_iff_map_eq_zero D |>.mpr h)
  obtain ⟨z,hz,hn⟩ := hx
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  have hm (g : Ω → ℝ) : mean μ (D g) = 0 := by
    apply (mul_eq_zero.mp (show z x * mean μ (D g) = 0 from ?_)).resolve_left hx
    have h := hD z g
    rw [hz] at h
    rw [mean,mul_sum]
    refine Eq.trans ?_ (h.trans (by simp [pair]))
    exact sum_congr rfl fun y _ => by rw [zero z hz y x]; ring
  let T : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) :=
    { toFun := fun g y => D g y + mean μ g
      map_add' := by
        intro g k
        ext y
        simp only [map_add,Pi.add_apply,mean,mul_add,Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro c g
        ext y
        simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mean,mul_add]
        rw [Finset.mul_sum]
        congr 1
        exact sum_congr rfl fun y _ => by ring }
  have ma (g) : mean μ (T g) = mean μ g := by
    change (∑ y, μ.p y * (D g y + mean μ g)) = _
    simp only [mul_add,sum_add_distrib, ←sum_mul,μ.total,one_mul]
    exact (congrArg (· + mean μ g) (hm g)).trans (zero_add _)
  have ti : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro g hg
    have hc : mean μ g = 0 := by rw [← ma,hg]; simp [mean]
    have he : D g = 0 := by
      ext y
      have hty : D g y + mean μ g = 0 := congrFun hg y
      simpa only [hc,add_zero] using hty
    ext y
    have hy : mean μ g = g y := by
      unfold mean
      simp_rw [fun v => zero g he v y]
      rw [← sum_mul,μ.total,one_mul]
    exact hy.symm.trans hc
  obtain ⟨g,hg⟩ := LinearMap.surjective_of_injective ti f
  have hc : mean μ g = 0 := by rw [← ma,hg,hf]
  exact ⟨g, funext fun y => by simpa [T,hc] using congrFun hg y⟩

theorem finite_gap
    (hD : ∀ f g, pair μ f (D g) = pair μ (D f) g)
    (zero : ∀ f, D f = 0 → ∀ x y, f x = f y)
    (pos : ∀ f, 0 ≤ pair μ f (D f))
    (δ : ℝ) (hd : 0 < δ)
    (h : ∀ f, δ * pair μ f (D f) ≤ pair μ (D f) (D f))
    (f : Ω → ℝ) (hf : mean μ f = 0) : δ * pair μ f f ≤ pair μ f (D f) := by
  obtain ⟨g,rfl⟩ := centered_solve μ D hD zero f hf
  have hq : pair μ (D g - δ • g) (D (D g - δ • g)) =
      pair μ (D g) (D (D g)) - δ * pair μ g (D (D g)) -
      δ * pair μ (D g) (D g) + δ * (δ * pair μ g (D g)) := by
    rw [map_sub,map_smul]
    simp only [pair,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
      ← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [hD g (D g)] at hq
  linarith only [pos (D g - δ • g),hq,mul_le_mul_of_nonneg_left (h g) hd.le]

end AO.Chain
