import AO.DirectTilt
import AO.RuntimeUniform

/-! A discrete Bochner inequality. Split the diagonal term at each site
between its two neighbours, leaving strictly positive surplus. -/
open Finset AO.Orientation AO.Flats AO.Chain
open scoped Classical
noncomputable section
namespace AO.Direct

variable {k : ℕ}

private lemma budget_once (p : Fin k → Prop) [DecidablePred p] (h : ∀ i j, p i → p j → i = j)
    (x : ℝ) (hx : 0 ≤ x) : (∑ i, if p i then x else 0) ≤ x := by
  by_cases he : ∃ i, p i
  · obtain ⟨i,hi⟩ := he
    rw [sum_eq_single i,if_pos hi]
    · intro j _ hn
      exact if_neg (fun hj => hn (h j i hj hi))
    · simp
  · push_neg at he
    simpa only [if_neg (he _),sum_const_zero] using hx

lemma tridiagonal (M : Fin k → Fin k → ℝ) (A B : Fin k → ℝ)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) (sym : ∀ i j, M i j = M j i)
    (adjacent : ∀ i j : Fin k, i.val + 1 = j.val → 0 ≤ 2 * M i j + (A i + B j))
    (far : ∀ i j : Fin k, i.val + 1 < j.val → 0 ≤ M i j) :
    (∑ i, (M i i - A i - B i)) ≤ ∑ i, ∑ j, M i j := by
  let C (i j : Fin k) := (if i.val+1 = j.val then A i else 0) +
    (if j.val+1 = i.val then B i else 0)
  have budget (i : Fin k) : ∑ j, C i j ≤ A i + B i := by
    unfold C
    rw [sum_add_distrib]
    exact add_le_add
      (budget_once (k := k) (fun j => i.val+1 = j.val) (fun j k h g => Fin.ext (h.symm.trans g)) _ (ha i))
      (budget_once (k := k) (fun j => j.val+1 = i.val) (fun j k h g => Fin.ext (by omega)) _ (hb i))
  have pos (i j : Fin k) (h : i.val < j.val) :
      0 ≤ 2 * M i j + (C i j + C j i) := by
    by_cases e : i.val + 1 = j.val
    · simpa [C,e,show j.val+1 ≠ i.val by omega] using adjacent i j e
    · have := far i j (by omega)
      simp [C,e,show j.val+1 ≠ i.val by omega]
      linarith
  have o : ∑ i, ∑ j, (if i = j then 2 * M i i else 0) ≤
      ∑ i, ∑ j, (2 * M i j + (C i j + C j i)) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rcases lt_trichotomy i j with h|h|h
    · rw [if_neg h.ne]
      exact pos i j h
    · subst j; simp [C]
    · rw [if_neg (Ne.symm h.ne),sym i j,add_comm (C i j)]
      exact pos j i h
  have bsum := sum_le_sum (s := univ) (fun i _ => budget i)
  generalize C = C' at o bsum
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Fintype.sum_ite_eq] at o bsum
  rw [sum_comm (f := fun i j => C' j i)] at o
  simp only [sum_sub_distrib]
  linarith

variable {Ω Q : Type} [Fintype Ω] {μ : Law Ω} {o : Fin k → Ω → Q}
  {R : Fin k → Ω → ℝ} {P : Fin k → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))}

theorem assembled (w : Weighted μ o R P)
    (a b : Fin k → Ω → ℝ) (δ : ℝ)
    (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i x, 0 ≤ b i x)
    (hs : ∀ i x, (1 - a i x - b i x) * R i x = δ)
    (f : Ω → ℝ)
    (hadj : ∀ i j : Fin k, i.val + 1 = j.val →
      0 ≤ 2 * pair μ (diff R P i f) (diff R P j f) +
        ∑ x, μ.p x * (a i x * (diff R P i f x)^2 + b j x * (diff R P j f x)^2))
    (hfar : ∀ i j : Fin k, i.val+1 < j.val → 0 ≤ pair μ (diff R P i f) (diff R P j f)) :
    δ * pair μ f (operator R P f) ≤ pair μ (operator R P f) (operator R P f) := by
  let d i := diff R P i f
  let M i j := pair μ (d i) (d j)
  let A i := ∑ x, μ.p x * (a i x * (d i x)^2)
  let B i := ∑ x, μ.p x * (b i x * (d i x)^2)
  have h : ∀ i j : Fin k, i.val+1 = j.val → 0 ≤ 2 * M i j + (A i + B j) := by
    intro i j e
    simpa only [mul_add,sum_add_distrib] using hadj i j e
  have bound := tridiagonal M A B
    (fun i => sum_nonneg fun x _ => mul_nonneg (μ.pos x).le (mul_nonneg (ha i x) (sq_nonneg _)))
    (fun i => sum_nonneg fun x _ => mul_nonneg (μ.pos x).le (mul_nonneg (hb i x) (sq_nonneg _)))
    (fun _ _ => pair_symm _ _ _) h hfar
  refine le_trans ?_ (bound.trans ?_)
  · rw [w.energy,mul_sum]
    apply sum_le_sum
    intro i _
    dsimp only [M,A,B,pair,d,diff]
    rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun x _ => le_of_eq ?_
    rw [← hs i x]
    ring
  · rw [Weighted.pair_op]
    apply sum_le_sum
    intro i _
    rw [pair_symm,Weighted.pair_op]

end AO.Direct
