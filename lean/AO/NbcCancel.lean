import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-! Sign cancellation on a family of subsets stable under toggling one label. -/
noncomputable section
open scoped Classical
open Finset
namespace AO.Nbc

variable {E : Type}

theorem toggle {T : Finset E} {e : E} (he : e ∈ T) (P : Finset E → Prop)
    [DecidablePred P] (h : ∀ S, P (insert e S) ↔ P S) :
    (∑ S ∈ T.powerset.filter P, (-1 : ℝ)^S.card) = 0 := by
  rw [sum_filter]
  have hne := not_mem_erase e T
  conv => lhs; arg 1; arg 1; rw [← insert_erase he]
  rw [sum_powerset_insert hne, ← sum_add_distrib]
  apply sum_eq_zero
  intro S hS
  have heS : e ∉ S := fun he' => hne (mem_powerset.mp hS he')
  simp only [h S, card_insert_of_not_mem heS, pow_succ]
  split <;> simp

end AO.Nbc
