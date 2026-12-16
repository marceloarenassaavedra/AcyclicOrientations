import AO.RuntimeOperator

/-! Uniform averaging on each fibre is the orthogonal projection for
any tilted law constant there. Commuting far sites have a nonnegative
cross term, the square of their two successive residuals. -/
noncomputable section
open scoped Classical
open Finset
namespace AO.Chain
variable {Ω I Q : Type*} [Fintype Ω] (μ : Law Ω)
  (obs : I → Ω → Q) (R : I → Ω → ℝ)

def fibreCount (i : I) (x : Ω) :=
  (univ.filter (fun y => obs i y = obs i x)).card

def plain (i : I) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun f x := (∑ y, if obs i y = obs i x then f y else 0) / (fibreCount obs i x : ℝ)
  map_add' := by
    intro f g
    ext x
    simp only [Pi.add_apply,← add_div,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro y _
    split <;> simp
  map_smul' := by
    intro c f
    ext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro y _
    split <;> simp

lemma plain_apply (i : I) (f : Ω → ℝ) (x : Ω) :
    plain obs i f x = (∑ y, if obs i y = obs i x then f y else 0) /
      ((univ.filter (fun y => obs i y = obs i x)).card : ℝ) := rfl

lemma plain_fibre (i : I) (f : Ω → ℝ) {x y : Ω} (he : obs i x = obs i y) :
    plain obs i f x = plain obs i f y := by
  simp only [plain_apply,he]

lemma plain_sum (i : I) (f g : Ω → ℝ)
    (hg : ∀ x y, obs i x = obs i y → g x = g y) :
    ∑ x, g x * plain obs i f x = ∑ x, g x * f x := by
  change ∑ x, g x * ((∑ y, if obs i y = obs i x then f y else 0) /
    (fibreCount obs i x : ℝ)) = _
  simp only [sum_div,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = ∑ x, if obs i x = obs i y then g y * f y / (fibreCount obs i y:ℝ) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases he : obs i x = obs i y
      · rw [if_pos he.symm,if_pos he,hg x y he]
        simp only [fibreCount,he,mul_div_assoc]
      · simp only [if_neg he,if_neg (Ne.symm he),zero_div,mul_zero]
    _ = _ := by
      have hp : 0 < (fibreCount obs i y:ℝ) := by
        exact_mod_cast (card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ :
          0 < fibreCount obs i y)
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_div_cancel₀ _ hp.ne'

lemma plain_weighted (hR : ∀ i x, 0 < R i x)
    (h : ∀ i x y, obs i x = obs i y → μ.p x * R i x = μ.p y * R i y) :
    Weighted μ obs R (plain obs) := by
  refine ⟨hR,fun i f _ _ he => plain_fibre obs i f he,?_⟩
  intro i f g hg
  let v (x : Ω) := μ.p x * R i x * g x
  have hv (x y) (he : obs i x = obs i y) : v x = v y := by
    unfold v
    rw [h i x y he,hg x y he]
  refine Eq.trans ?_ (sub_eq_zero.mpr (plain_sum obs i f v hv).symm)
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by unfold v; ring

variable {μ obs R} {P : I → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))}

theorem Weighted.nonadjacent {i j : I} (w : Weighted μ obs R P)
    (hij : ∀ x y, obs i x = obs i y → R j x = R j y)
    (hji : ∀ x y, obs j x = obs j y → R i x = R i y)
    (f : Ω → ℝ) (comm : P i (P j f) = P j (P i f)) :
    0 ≤ pair μ (diff R P i f) (diff R P j f) := by
  let A := f - P i f
  let B := f - P j f
  have h1 := w.orthogonal i f (fun x => R j x * P i B x)
    (fun x y h => by dsimp only; rw [hij x y h,w.fibre i B x y h])
  have h2 := w.orthogonal j A (fun x => R i x * P j A x)
    (fun x y h => by dsimp only; rw [hji x y h,w.fibre j A x y h])
  have hn : 0 ≤ ∑ x, μ.p x * R i x * R j x * (A x - P j A x)^2 :=
    sum_nonneg fun x _ => mul_nonneg
      (mul_pos (mul_pos (μ.pos x) (w.pos i x)) (w.pos j x)).le (sq_nonneg _)
  apply hn.trans
  rw [← sub_zero (pair μ _ _),← h1,← sub_zero (pair μ _ _ - _),← h2]
  unfold pair diff
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  simp only [A,B,map_sub,Pi.sub_apply,comm]
  ring

end AO.Chain
