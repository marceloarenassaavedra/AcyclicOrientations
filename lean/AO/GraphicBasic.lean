import AO.Flats
import AO.Analysis

/-! Fibre of a maximal flag above the face obtained by forgetting two levels. -/
namespace AO.Flats.Graphic
noncomputable section
open Classical Finset AO.Orientation AO.Analysis
variable {V E : Type} [Fintype E] {G : Graph V E} {n : ℕ}
  (z : Flag G n) (i j : Fin (n-1))

def low := z.val (left i).castSucc
def mid := z.val (left i).succ
def high := z.val (right i).succ

abbrev pair := {w : Flag G n // ∀ k : Fin (n+1),
  k.val ≠ i.val+1 → k.val ≠ j.val+1 → w.val k = z.val k}

def center : pair z i j := ⟨z,fun _ _ _ => rfl⟩

instance pairNonempty : Nonempty (pair z i j) := ⟨center z i j⟩

def Step (G : Graph V E) (A B : Finset E) :=
  ∃ e, e ∉ A ∧ B = close G (insert e A)

def Two (G : Graph V E) (A B : Finset E) :=
  ∃ X, Step G A X ∧ Step G X B

abbrev X := {x : Finset E // Step G (low z i) x ∧ x ⊆ high z j}
abbrev Y := {y : Finset E // Two G (low z i) y ∧ y ⊆ high z j}

def a (x : X z i j) : ℝ := (x.val \ low z i).card
def b (y : Y z i j) : ℝ := (y.val \ low z i).card
def c : ℝ := (high z j \ low z i).card

lemma low_mid : Step G (low z i) (mid z i) := z.property.2.2 (left i)
lemma mid_high : Step G (mid z i) (high z i) := z.property.2.2 (right i)

lemma mid_low (hi : j.val = i.val + 1) : mid z i = low z j :=
  congrArg z.val (Fin.ext hi.symm)

lemma high_mid (hi : j.val = i.val + 1) : high z i = mid z j :=
  congrArg z.val (Fin.ext (congrArg Nat.succ hi.symm))

lemma obs_iff (w y : Flag G n) : obs i w = obs i y ↔
    ∀ k : Fin (n+1), k.val ≠ i.val+1 → w.val k = y.val k := by
  refine ⟨fun h k hk => obs_eq h k hk,?_⟩
  intro h
  funext k
  by_cases hk : k.val = i.val+1
  · simp [obs,hk]
  · simp [obs,hk,h k hk]

lemma obs_first (hij : i ≠ j) (w w' : pair z i j) :
    obs i w.val = obs i w'.val ↔ mid w.val j = mid w'.val j := by
  rw [obs_iff]
  refine ⟨fun h => h _ (by simp [left]; exact fun e => hij (Fin.ext e.symm)),?_⟩
  intro h k hk
  by_cases h' : k.val = j.val+1
  · rw [show k = (left j).succ from Fin.ext h']
    exact h
  · exact (w.property k hk h').trans (w'.property k hk h').symm

lemma obs_second (hij : i ≠ j) (w w' : pair z i j) :
    obs j w.val = obs j w'.val ↔ mid w.val i = mid w'.val i := by
  rw [obs_iff]
  refine ⟨fun h => h _ (by simp [left]; exact fun e => hij (Fin.ext e)),?_⟩
  intro h k hk
  by_cases h' : k.val = i.val+1
  · rw [show k = (left i).succ from Fin.ext h']
    exact h
  · exact (w.property k h' hk).trans (w'.property k h' hk).symm

end
end AO.Flats.Graphic
