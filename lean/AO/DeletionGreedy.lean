import AO.Matroid

/-! The greedy construction recovers rank from independence. -/
noncomputable section
open scoped Classical
open Finset
namespace AO.Rank

variable {E : Type} (M : Rank E) {S : Finset E}

def indepOracle (A : Finset E) : Bool := decide (M.rk A = A.card)

/-- Traverse the input list from right to left. -/
def greedy (I : Finset E → Bool) : List E → Finset E
  | [] => ∅
  | x :: xs =>
    let B := greedy I xs
    if I (insert x B) then insert x B else B

theorem greedy_spec (L : List E) :
    let B := greedy M.indepOracle L
    B ⊆ L.toFinset ∧ M.rk B = M.rk L.toFinset ∧ B.card = M.rk L.toFinset := by
  induction L with
  | nil => simp [greedy, M.empty]
  | cons x xs ih =>
    let B := greedy M.indepOracle xs
    obtain ⟨hb, hr, hc⟩ := ih
    change B ⊆ xs.toFinset at hb
    change M.rk B = M.rk xs.toFinset at hr
    change B.card = M.rk xs.toFinset at hc
    rw [greedy, List.toFinset_cons]
    have hs : insert x B ⊆ insert x xs.toFinset := insert_subset_insert x hb
    have his : M.rk (insert x B) ≤ M.rk (insert x xs.toFinset) := M.mono hs
    have he : M.rk (insert x B) = M.rk (insert x xs.toFinset) := by
      by_cases h : M.rk (insert x B) = M.rk B
      · rw [M.span hb h, h, hr]
      have := M.ins x B
      have := M.step x xs.toFinset
      omega
    simp only [indepOracle, decide_eq_true_eq]
    split
    · next h =>
      exact ⟨hs, he, h.symm.trans he⟩
    · next h =>
      change M.rk (insert x B) ≠ (insert x B).card at h
      have hb' := hb.trans (subset_insert x _)
      have := M.le_card (insert x B)
      have := card_insert_le x B
      have := M.ins x B
      refine ⟨hb',?_,?_⟩
      · change M.rk B = _
        omega
      · change B.card = _
        omega

theorem exists_redundant (h : M.rk S < S.card) : ∃ e ∈ S, M.rk (S.erase e) = M.rk S := by
  have hgreedy := M.greedy_spec S.toList
  rw [toList_toFinset] at hgreedy
  obtain ⟨hb,hr,hc⟩ := hgreedy
  have hs : greedy M.indepOracle S.toList ⊂ S :=
    ⟨hb, fun he => not_le_of_gt h ((card_le_card he).trans_eq hc)⟩
  obtain ⟨e,he,hne⟩ := exists_of_ssubset hs
  refine ⟨e, he, le_antisymm (M.mono (erase_subset _ _)) ?_⟩
  rw [← hr]
  exact M.mono (subset_erase.mpr ⟨hb,hne⟩)

end AO.Rank
