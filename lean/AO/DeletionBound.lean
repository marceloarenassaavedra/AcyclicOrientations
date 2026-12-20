import AO.Deletion

/-! A lower bound for every rank-preserving deletion. -/
noncomputable section
open scoped Classical
open Finset
namespace AO.Rank

variable {E : Type} (M : Rank E) {S : Finset E} {e : E}

/-- If the rank is unchanged by adding e, the count grows by at most the
rank. In the induction step the contracted term costs one less than the
rank. This pays for the deletion term even when the deleted element is a
coloop of S but ceases to be a coloop upon adjoining e. -/
theorem b_bound (he : e ∉ S) (h : M.rk (insert e S) = M.rk S) :
    M.b (insert e S) ≤ (M.rk S : ℝ) * M.b S := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    have hn : M.rk {e} = 0 := h.trans M.empty
    rw [M.b_loop (mem_insert_self _ _) hn, M.empty]
    simp
  | @insert f A hf ih =>
    have he' : e ∉ A := fun hx => he (mem_insert_of_mem hx)
    have hf' : f ∉ insert e A := by
      intro hf''
      rcases mem_insert.mp hf'' with rfl | hx
      · exact he (mem_insert_self _ _)
      · exact hf hx
    rw [insert_comm] at h ⊢
    by_cases hz : M.rk {f} = 0
    · rw [M.b_loop (mem_insert_self _ _) hz, M.b_loop (mem_insert_self _ _) hz, mul_zero]
    have hn : M.rk {f} = 1 := by
      have ha := M.le_card {f}
      rw [card_singleton] at ha
      omega
    have hc : (M.contract f).rk (insert e A) = (M.contract f).rk A := by
      simp [contract, h]
    have hi := ih (M.contract f) he' hc
    have hr : (M.rk (insert f A) : ℝ) = ((M.contract f).rk A : ℝ) + 1 := by
      have hl := M.mono (show ({f} : Finset E) ⊆ insert f A from
        singleton_subset_iff.mpr (mem_insert_self _ _))
      exact_mod_cast (show M.rk (insert f A) = (M.contract f).rk A + 1 by
        simp only [contract]
        omega)
    by_cases hT : M.rk (insert f A) = M.rk A
    · have hS := M.span (subset_insert e A) hT
      have heA : M.rk (insert e A) = M.rk A := hS.symm.trans (h.trans hT)
      rw [M.b_split hf' hn hS, M.b_split hf hn hT, mul_add]
      refine add_le_add (by rw [hT]; exact ih M he' heA) (hi.trans ?_)
      rw [hr, add_mul, one_mul]
      exact le_add_of_nonneg_right ((M.contract f).b_nonneg _)
    have hrA : M.rk (insert f A) = M.rk A + 1 := by
      have := M.ins f A
      have := M.step f A
      omega
    by_cases hS : M.rk (insert f (insert e A)) = M.rk (insert e A)
    · have heA : M.rk (insert e A) ≠ M.rk A := by omega
      rw [M.b_split hf' hn hS, M.b_coloop he' heA, M.b_coloop hf hT, hr,
        add_mul, one_mul, add_comm (M.b A)]
      rw [M.contract_coloop hT] at hi
      exact add_le_add hi le_rfl
    · have heA : M.rk (insert e A) = M.rk A := by
        have := M.ins e A
        have := M.ins f (insert e A)
        omega
      rw [M.b_coloop hf' hS, M.b_coloop hf hT]
      exact (ih M he' heA).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (M.ins f A)) (M.b_nonneg A))

end AO.Rank
