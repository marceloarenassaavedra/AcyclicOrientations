import AO.RuntimePrep
import AO.Star

/-! Executable preprocessing for ordered instances. Proofs erase, and
the functions here use only user-provided equality and finite lists. -/
open Finset AO.Orientation AO.Flats
namespace AO.Exec
variable {V E : Type}

def keep [DecidableEq V] (G : Graph V E) : List E → List E
  | [] => []
  | e :: l =>
    let r := keep G l
    if ends G e ∈ r.map (ends G) then r else e :: r

lemma keep_eq [DecidableEq V] (G : Graph V E) (l : List E) :
    keep G l = Runtime.keep G l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [keep,Runtime.keep,ih]
    have aux (p : Prop) (d d' : Decidable p) (x y : List E) :
        @ite _ p d x y = @ite _ p d' x y := by rw [Subsingleton.elim d d']
    exact aux _ _ _ _ _

variable [Fintype V] [Fintype E] (o : Runtime.Order V E) (G : Graph V E)

def stageOrder {p : ℕ} (i : Fin p) :
    Runtime.Order (Option V) (Option (Fin (p-(i.val+1))) ⊕ V) :=
  Runtime.stageOrder o i

lemma stageOrder_eq {p : ℕ} (i : Fin p) : stageOrder o i = Runtime.stageOrder o i := rfl

variable {n : ℕ} (a : V ≃ Fin n)

def levels : Runtime.Arr (E ⊕ V) n := fun i => univ.filter fun e =>
  (match e with
  | .inl j => decide ((a (G.tail j)).val < i.val ∧ (a (G.head j)).val < i.val)
  | .inr v => decide ((a v).val < i.val)) = true

theorem levels_eq (h : Loopless G) : levels G a = (Star.flag G a h).val := by
  change levels G a = Star.levels G a
  funext i
  ext e
  cases e with
  | inl j =>
    rw [Star.mem]
    change _ ↔ Star.seen a i (some (G.tail j)) ∧ Star.seen a i (some (G.head j))
    simp [levels,Star.node]
  | inr v =>
    rw [Star.star_edge]
    simp [levels]

variable [DecidableEq V]

def loopless := o.edges.all fun e => decide (G.tail e ≠ G.head e)

theorem loopless_iff : loopless o G = true ↔ Loopless G := by
  simp [loopless,Loopless,o.ec]

def q := (keep G o.edges).length

def input : Graph V (Fin (q o G)) :=
  ⟨G.tail ∘ (keep G o.edges).get,G.head ∘ (keep G o.edges).get⟩

lemma q_eq : q o G = Runtime.q o G := congrArg List.length (keep_eq G o.edges)

theorem input_eq : HEq (input o G) (Runtime.input o G) := by
  let F (l : List E) : Graph V (Fin l.length) := ⟨G.tail ∘ l.get,G.head ∘ l.get⟩
  have h : ∀ l m : List E, l = m → HEq (F l) (F m) := by
    intro l m e
    subst m
    rfl
  exact h _ _ (keep_eq G o.edges)

def vertexEquiv : V ≃ Fin (Fintype.card V) where
  toFun v := ⟨o.vertices.indexOf v, (List.indexOf_lt_length.mpr (o.vc v)).trans_le o.vl.le⟩
  invFun j := o.vertices.get (Fin.cast o.vl.symm j)
  left_inv v := List.indexOf_get (List.indexOf_lt_length.mpr (o.vc v))
  right_inv j := Fin.ext (List.get_indexOf (Runtime.nodup_vertices o) (Fin.cast o.vl.symm j))

theorem vertexEquiv_eq : vertexEquiv o = Runtime.vertexEquiv o := by
  have h : (vertexEquiv o).symm = (Runtime.vertexEquiv o).symm := Equiv.ext (fun _ => rfl)
  exact congrArg Equiv.symm h

theorem input_congr {α : Sort*} (f : ∀ {p : ℕ}, Graph V (Fin p) → α) :
    f (input o G) = f (Runtime.input o G) := by
  have h {p n : ℕ} (X : Graph V (Fin p)) (Y : Graph V (Fin n)) (e : p = n)
      (hxy : HEq X Y) : f X = f Y := by
    subst n
    rw [eq_of_heq hxy]
  exact h _ _ (q_eq o G) (input_eq o G)

lemma q_le : q o G ≤ Fintype.card E := (q_eq o G).le.trans (Runtime.q_le o G)

theorem input_count : count (input o G) = count G :=
  (input_congr o G (fun H => count H)).trans (Runtime.input_count o G)

theorem input_simple (h : Loopless G) : Simple (input o G) :=
  (input_congr o G (fun H => Simple H)).mpr (Runtime.input_simple o G h)

def decLoopless : Decidable (Loopless G) :=
  decidable_of_iff (loopless o G = true) (loopless_iff o G)

end AO.Exec
