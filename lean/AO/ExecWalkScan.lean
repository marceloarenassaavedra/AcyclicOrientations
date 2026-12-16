import AO.RuntimeDraw

/-! Executable sparse support on arrays of flats. All equality decisions
use the supplied algorithms for the finite vertex and edge types.
The correctness statement fixes the exact enumeration order as well. -/
open Finset AO.Orientation AO.Flats AO.Runtime
namespace AO.Exec

variable {V E : Type} [Fintype V] [Fintype E] [dV : DecidableEq V] [dE : DecidableEq E] {r : ℕ}

def attempt (G : Graph V E) (o : Order V E) (x : Arr E r) (i : Fin (r-1)) (e f : E) :
    List (Arr E r) :=
  let A := x (left i).castSucc
  let B := (Floyd.computeWith G (insert e A) o.vertices).1
  let C := (Floyd.computeWith G (insert f B) o.vertices).1
  if e ∉ A ∧ f ∉ B ∧ x (right i).succ = C then
    [fun j => if j.val = i.val+1 then B else x j]
  else []

def rowList (G : Graph V E) (o : Order V E) (x : Arr E r) (i : Fin (r-1)) :=
  o.edges.flatMap fun e => o.edges.flatMap fun f => attempt G o x i e f

def support (G : Graph V E) (o : Order V E) (x : Arr E r) :=
  (List.ofFn (rowList G o x)).flatten.dedup

def profile (x : Arr E r) :=
  (List.ofFn (fun i : Fin r => (x i.succ \ x i.castSucc).card)).reverse

def obs (i : Fin (r-1)) (x : Arr E r) (j : Fin (r+1)) : Finset E :=
  if j.val = i.val + 1 then ∅ else x j

variable {G : Graph V E} (o : Order V E) (x : Flag G r)

theorem attempt_eq (i : Fin (r-1)) (e f : E) :
    attempt G o x.val i e f = Runtime.attempt o x i e f := by
  have hv : dV = Classical.typeDecidableEq V := Subsingleton.elim _ _
  have he : dE = Classical.typeDecidableEq E := Subsingleton.elim _ _
  rw [hv,he]
  rfl

theorem rowList_eq (i : Fin (r-1)) : rowList G o x.val i = Runtime.rowList o x i := by
  unfold rowList Runtime.rowList
  simp_rw [attempt_eq]

theorem support_eq : support G o x.val = Runtime.support o x := by
  have eq : rowList G o x.val = Runtime.rowList o x := funext (rowList_eq o x)
  rw [support,eq,Runtime.support,Runtime.raw]
  have he : dE = Classical.typeDecidableEq E := Subsingleton.elim _ _
  rw [he]

omit [Fintype V] [DecidableEq V] in
theorem profile_eq : profile x.val = Flats.profile x := by
  have he : dE = Classical.typeDecidableEq E := Subsingleton.elim _ _
  rw [he]
  rfl

omit [Fintype V] [dV : DecidableEq V] [dE : DecidableEq E] in
theorem obs_eq (i : Fin (r-1)) : obs i x.val = Flats.obs i x := rfl

end AO.Exec
