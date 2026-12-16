import AO.ExecPrep
import AO.ExecWalkScan
import AO.Ordered

/-! Pure integer evaluation of observations on arrays. -/
open Finset AO.Orientation AO.Algorithm AO.Algorithm.Arithmetic
namespace AO.Exec

variable {V : Type} [Fintype V] [DecidableEq V] {p n M : ℕ} (G : Graph V (Fin p))

abbrev LayersAt (V : Type) {p : ℕ} (n : ℕ) (i : Fin p) :=
  Runtime.Arr (Option (Fin (p-(i.val+1))) ⊕ V) (n+1)

def score (i : Fin p) (x : LayersAt V n i) : ℕ :=
  if x (0 : Fin (n+1)).succ = {Sum.inl none} then
    Profiles.corrTickets (Fintype.card V + p) (profile x).dropLast else 0

theorem score_eq (i : Fin p) (x : State G n i) :
    score i x.val = valueNum G i x := by
  unfold score valueNum
  rw [profile_eq x]
  have aux (P : Prop) (d d' : Decidable P) (a b : ℕ) :
      @ite _ P d a b = @ite _ P d' a b := by rw [Subsingleton.elim d d']
  exact aux _ _ _ _ _

def evaluate (x : (i : Fin p) → Fin M → LayersAt V n i) : ℕ × ℕ :=
  (resultNum G M, ∏ i, clipped (∑ j, score i (x i j)) (meanDen G M))

theorem evaluate_eq (x : (i : Fin p) → Fin M → State G n i) :
    evaluate G (fun i j => (x i j).val) = (resultNum G M, resultDen G x) := by
  simp only [evaluate, score_eq G]
  rfl

end AO.Exec
