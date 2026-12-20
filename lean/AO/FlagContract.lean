import AO.Flats

/-! Lifting the flags of a contraction, on the original label type. -/
noncomputable section
open scoped Classical
open Finset
namespace AO.Flats

structure Contraction (E : Type) where
  M : Rank E
  S : Finset E
  e : E
  miss : e ∉ S

namespace Contraction
variable {E : Type} (c : Contraction E)

def H : Minor E := ⟨c.M,insert c.e c.S⟩
def K : Minor E := ⟨c.M.contract c.e,c.S⟩
def up (A : Finset E) := insert c.e A
def down (A : Finset E) := A.erase c.e

lemma up_down {T : Finset E} (ht : c.e ∈ T) : c.up (c.down T) = T :=
  insert_erase ht
lemma down_up {T : Finset E} (ht : T ⊆ c.S) : c.down (c.up T) = T :=
  erase_insert (fun he => c.miss (ht he))

lemma up_card {A : Finset E} (ha : A ⊆ c.S) : (c.up A).card = A.card + 1 :=
  card_insert_of_not_mem (fun h => c.miss (ha h))

lemma up_close {A : Finset E} (ha : A ⊆ c.S) :
    c.up (close c.K A) = close c.H (c.up A) := by
  have hs : c.up A ⊆ c.H.top := insert_subset_insert _ ha
  ext f
  by_cases h : f = c.e
  · subst f; exact iff_of_true (mem_insert_self _ _) (subset_close _ _ (mem_insert_self _ _))
  rw [mem_close _ hs,up,mem_insert,mem_close c.K ha]
  simp only [K,H,up,Rank.contract, mem_insert,h,false_or]
  rw [insert_comm c.e f]
  have hn := c.M.mono (show ({c.e} : Finset E) ⊆ insert c.e A from
    singleton_subset_iff.mpr (mem_insert_self _ _))
  have h' := c.M.ins f (insert c.e A)
  exact and_congr_right fun _ => by omega

end Contraction
end AO.Flats
