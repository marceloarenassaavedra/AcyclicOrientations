import AO.ExecWalkStep

/-! The supplied bit blocks are consumed in reverse index order, exactly
as in Runtime.walk. A fresh array at each step keeps the current state
from retaining a chain of earlier lookup functions. -/
open AO.Orientation AO.Runtime
namespace AO.Exec

variable {V E : Type} {r : ℕ}

def materialize (x : Arr E r) : Arr E r :=
  let a := Array.ofFn x
  fun i => a[i.val]'(by simp [a])

theorem materialize_eq (x : Arr E r) : materialize x = x := by
  funext i
  simp [materialize]

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def walk (G : Graph V E) (o : Order V E) (b : ℕ) (start : Arr E r)
    (t : ℕ) (u : Fin t → Fin b → Bool) : Arr E r :=
  Fin.foldr t (fun j x => materialize (step G o x (Chain.bitWord b (u j)))) start

theorem walk_eq {G : Graph V E} (o : Order V E) (hg : Loopless G)
    (b : ℕ) (start : Flats.Flag G r) (t : ℕ) (u : Fin t → Fin b → Bool) :
    walk G o b start.val t u = (Runtime.walk o hg b start t u).val := by
  induction t with
  | zero => rw [walk,Fin.foldr_zero,Runtime.walk]
  | succ t ih =>
    rw [walk,Fin.foldr_succ,materialize_eq,Runtime.walk]
    change step G o (walk G o b start.val t (Fin.tail u)) _ = _
    rw [ih,step_eq o _ hg]

end AO.Exec
