import AO.Chain
import Mathlib.Data.Fintype.Powerset

/-! Finite matroids given by the unit-increment and diminishing-returns
rank axioms. All restrictions keep the original element labels. -/
noncomputable section
open scoped Classical
open Finset
namespace AO

structure Rank (E : Type) where
  rk : Finset E → ℕ
  empty : rk ∅ = 0
  mono : Monotone rk
  step : ∀ (e : E) (A : Finset E), rk (insert e A) ≤ rk A + 1
  span : ∀ {A B : Finset E} {e : E}, A ⊆ B → rk (insert e A) = rk A → rk (insert e B) = rk B

namespace Rank
variable {E : Type} (M : Rank E)

theorem ins (e : E) (S : Finset E) : M.rk S ≤ M.rk (insert e S) := M.mono (subset_insert _ _)

theorem le_card (S : Finset E) : M.rk S ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [M.empty]
  | @insert e S he ih => rw [card_insert_of_not_mem he]; exact (M.step e S).trans (Nat.succ_le_succ ih)

def freeOfLoops (S : Finset E) := ∀ e ∈ S, M.rk {e} = 1

def b (S : Finset E) : ℝ :=
  (-1 : ℝ) ^ M.rk S * ∑ T ∈ S.powerset, if M.rk T = M.rk S then (-1 : ℝ) ^ T.card else 0

def contract (e : E) : Rank E where
  rk A := M.rk (insert e A) - M.rk {e}
  empty := by simp
  mono := fun _ _ h => Nat.sub_le_sub_right (M.mono (insert_subset_insert e h)) _
  step f A := by
    dsimp only
    rw [insert_comm]
    have := M.step f (insert e A)
    omega
  span := by
    intro A B f h ha
    dsimp only at ha ⊢
    rw [insert_comm] at ha ⊢
    have hle := M.mono (show ({e} : Finset E) ⊆ insert e A from singleton_subset_iff.mpr (mem_insert_self _ _))
    have := M.ins f (insert e A)
    rw [M.span (insert_subset_insert e h) (e := f) (by omega)]
end Rank

structure Minor (E : Type) where
  mat : Rank E
  top : Finset E

namespace Flats
variable {E : Type} (G : Minor E)
def close (A : Finset E) := A ∪ G.top.filter (fun e => G.mat.rk (insert e (A ∩ G.top)) = G.mat.rk (A ∩ G.top))
def Loopless := G.mat.freeOfLoops G.top
end Flats
end AO
