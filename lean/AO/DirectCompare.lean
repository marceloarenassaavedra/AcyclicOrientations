import AO.RuntimeCommute
import AO.DirectBalance
import AO.DirectSum

/-! Finite comparison for the flag walk via the tilted generator.
The uniform averages are projections for the tilted site rates.
Only the original law and the original heat bath appear in the output. -/
open Finset AO.Orientation AO.Flats AO.Chain
open scoped Classical
noncomputable section
namespace AO.Direct

variable {Ω I Q : Type} [Fintype Ω] [Fintype I]

private theorem compare_center (μ ν : Law Ω) (h : ∀ x, μ.p x ≤ 2 * ν.p x)
    (f : Ω → ℝ) (hf : mean μ f = 0) (c : ℝ) :
    pair μ f f ≤ 2 * pair ν (fun x => f x - c) (fun x => f x - c) := by
  have hsq : ∑ x, μ.p x * (f x - c)^2 = pair μ f f + c^2 := by
    calc
      _ = pair μ f f - (mean μ f)* (2*c) + (∑ x, μ.p x) * c^2 := by
        unfold pair mean
        rw [sum_mul,sum_mul,← sum_sub_distrib,← sum_add_distrib]
        exact sum_congr rfl fun x _ => by ring
      _ = _ := by rw [hf,μ.total]; ring
  refine le_trans (le_add_of_nonneg_right (sq_nonneg c)) ?_
  rw [← hsq,pair,mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine le_trans (mul_le_mul_of_nonneg_right (h x) (sq_nonneg (f x-c))) ?_
  exact le_of_eq (by ring)

theorem compare_energy (μ ν : Law Ω) (o : I → Ω → Q) (R : I → Ω → ℝ)
    (P : I → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) {m : ℝ} (hm : 0 < m)
    (w : Weighted ν o R P) (hR : ∀ i x, R i x ≤ m)
    (hlaw : ∀ x, μ.p x ≤ 2 * ν.p x ∧ ν.p x ≤ 2 * μ.p x)
    (connected : ∀ (f : Ω → ℝ), (∀ i x y, o i x = o i y → f x = f y) → ∀ x y, f x = f y)
    (h : ∀ f, eps m * pair ν f (operator R P f) ≤ pair ν (operator R P f) (operator R P f))
    (f : Ω → ℝ) (hf : mean μ f = 0) :
    pair μ f f ≤ (16*m^3) * ∑ i, ∑ x, μ.p x * (act (site μ (o i)) f x - f x)^2 := by
  let c := mean ν f
  let g (x : Ω) := f x - c
  have hg : mean ν g = 0 := by
    simp only [g,mean,mul_sub,sum_sub_distrib,← sum_mul,ν.total,one_mul]
    exact sub_self _
  have hp := w.gap connected (eps m) (eps_pos hm) h g hg
  have hv := compare_center μ ν (fun x => (hlaw x).1) f hf c
  have hcomp : pair ν g (operator R P g) ≤
      2*m * ∑ i, ∑ x, μ.p x * (act (site μ (o i)) f x - f x)^2 := by
    rw [w.energy,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hmin := w.minimize i g (fun x => act (site μ (o i)) f x - c)
      (fun x y e => congrArg (· - c) (site_const_on_fibre μ (o i) f e))
    refine hmin.trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [show (g x - (act (site μ (o i)) f x - c))^2 =
      (act (site μ (o i)) f x - f x)^2 by unfold g; ring]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hlaw x).2 (hR i x) (w.pos i x).le (by have := μ.pos x; positivity))
      (sq_nonneg _)) ?_
    exact le_of_eq (by ring)
  have hδ := eps_pos hm
  have hq := mul_le_mul_of_nonneg_left hv hδ.le
  change eps m * pair μ f f ≤ eps m * (2 * pair ν g g) at hq
  let D := ∑ i, ∑ x, μ.p x * (act (site μ (o i)) f x - f x)^2
  change pair ν g (operator R P g) ≤ 2*m*D at hcomp
  have ht : eps m * pair μ f f ≤ 4*m*D := by linarith only [hq,hp,hcomp]
  refine le_of_mul_le_mul_left (ht.trans ?_) hδ
  change 4*m*D ≤ eps m * (16*m^3*D)
  unfold eps
  exact le_of_eq (by field_simp; ring)

variable {V E : Type} [Fintype E] {G : Graph V E} {r : ℕ} [Nonempty (Flag G r)]

def Adjacent (G : Graph V E) (r : ℕ) [Nonempty (Flag G r)] : Prop :=
  ∀ (f : Flag G r → ℝ) (i j : Fin (r-1)), i.val+1 = j.val →
    0 ≤ 2 * pair (TiltLaw G r) (diff rate (plain obs) i f) (diff rate (plain obs) j f) +
      ∑ x, (TiltLaw G r).p x * (rightShare i x * (diff rate (plain obs) i f x)^2 +
        leftShare j x * (diff rate (plain obs) j f x)^2)

variable (hr : 2 ≤ r)
  (connected : ∀ (f : Flag G r → ℝ), (∀ i x y, obs i x = obs i y → f x = f y) →
    ∀ x y, f x = f y)
  (hadj : Adjacent G r)

include hr connected hadj

theorem direct_energy (f : Flag G r → ℝ) (hf : mean (prob G r) f = 0) :
    pair (prob G r) f f ≤ (16*(Fintype.card E:ℝ)^3) *
      ∑ i, ∑ x, (prob G r).p x * (act (site (prob G r) (obs i)) f x - f x)^2 := by
  have hm : 1 ≤ Fintype.card E := le_trans (by omega : 1 ≤ r)
    (r_le (Classical.arbitrary (Flag G r)))
  have hp : 0 < (Fintype.card E:ℝ) := by exact_mod_cast hm
  have w := plain_weighted (TiltLaw G r) obs rate rate_pos (fun i _ _ => rate_const i)
  exact compare_energy (prob G r) (TiltLaw G r) obs rate (plain obs) hp w rate_le
    (law_bounds hm) connected
    (fun h => assembled w rightShare leftShare _ rightShare_nonneg leftShare_nonneg
      rate_surplus h (hadj h) (fun i j hij => far_nonneg i j hij h)) f hf

theorem direct_gap :
    Gap (prob G r) (heat (prob G r) obs)
      (16*(Fintype.card E:ℝ)^3 * Fintype.card (Fin (r-1))) := by
  letI : Nonempty (Fin (r-1)) := ⟨⟨0,by omega⟩⟩
  intro f hf
  have h := direct_energy hr connected hadj f hf
  rw [heat_dirichlet] at h
  rw [mul_assoc]
  exact h

end AO.Direct
