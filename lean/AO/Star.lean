import AO.FlagContract
import AO.Cut

/-! A concrete starting flag: add the edges to the cone point, in any
enumeration of the vertices. Its levels have elementary membership tests. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation Relation
namespace AO.Flats.Star
variable {V E : Type} [Fintype E] {n : ℕ} (G : Graph V E) (a : V ≃ Fin n)

def seen (i : Fin (n+1)) (x : Option V) := ∀ v, x = some v → (a v).val < i.val

def levels [Fintype V] (i : Fin (n+1)) : Finset (E ⊕ V) :=
  univ.filter fun e => seen a i ((cone G).tail e) ∧ seen a i ((cone G).head e)

lemma apex (i : Fin (n+1)) : seen a i none := by simp [seen]
lemma node (i : Fin (n+1)) (v : V) : seen a i (some v) ↔ (a v).val < i.val := by
  simp [seen]

variable [Fintype V]

lemma mem (i : Fin (n+1)) (e : E ⊕ V) :
    e ∈ levels G a i ↔ seen a i ((cone G).tail e) ∧ seen a i ((cone G).head e) := by
  simp [levels]

lemma star_edge (i : Fin (n+1)) (v : V) :
    Sum.inr v ∈ levels G a i ↔ (a v).val < i.val := by
  rw [mem]
  exact (and_iff_right (apex a i)).trans (node a i v)

lemma closed (hg : Loopless G) (i : Fin (n+1)) :
    close (cone G) (levels G a i) = levels G a i := by
  have aux {x y} (h : ReflTransGen (Link (cone G) (levels G a i)) x y) :
      x = y ∨ seen a i x ∧ seen a i y := by
    induction h with
    | refl => exact .inl rfl
    | tail _ h ih =>
      have step {u v} (h' : Link (cone G) (levels G a i) u v) : seen a i u ∧ seen a i v := by
        obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h'
        · exact (mem G a _ _).mp he
        · exact ((mem G a _ _).mp he).symm
      rcases ih with rfl|hxy
      · exact .inr (step h)
      · exact .inr ⟨hxy.1,(step h).2⟩
  refine Finset.Subset.antisymm ?_ (subset_close _ _)
  intro e he
  exact (mem G a _ _).mpr ((aux ((mem_close _ _ _).mp he)).resolve_left (loopless_cone G hg e))

local instance (priority := high) instSumDec (E V : Type) : DecidableEq (E ⊕ V) :=
  fun a b => Classical.propDecidable (a = b)

def next (i : Fin n) : E ⊕ V := Sum.inr (a.symm i)

lemma advance (hg : Loopless G) (i : Fin n) :
    levels G a i.succ = close (cone G) (insert (next a i) (levels G a i.castSucc)) := by
  let t := insert (next (E := E) a i) (levels G a i.castSucc)
  have walk (x : Option V) (h : seen a i.succ x) :
      ReflTransGen (Link (cone G) t) none x := by
    cases x with
    | none => exact .refl
    | some v =>
      rw [node] at h
      have hv : Sum.inr v ∈ t := by
        by_cases he : a v = i
        · have eq : v = a.symm i := (a.eq_symm_apply).mpr he
          rw [eq]
          exact mem_insert_self _ _
        · exact mem_insert_of_mem ((star_edge G a _ v).mpr
            (by have hh : (a v).val ≠ i.val := fun e => he (Fin.ext e); simp at *; omega))
      exact .single ⟨_,hv,.inl ⟨rfl,rfl⟩⟩
  refine Finset.Subset.antisymm ?_ ?_
  · intro e he
    obtain ⟨hx,hy⟩ := (mem G a i.succ e).mp he
    have hs : Symmetric (Link (cone G) t) := by
      rintro x y ⟨b,hb,h⟩
      exact ⟨b,hb,h.symm⟩
    exact (mem_close _ _ _).mpr ((ReflTransGen.symmetric hs (walk _ hx)).trans (walk _ hy))
  · have hs : t ⊆ levels G a i.succ := by
      intro e he
      rcases mem_insert.mp he with rfl|h
      · rw [next,star_edge]
        simp
      have hm {x} (h : seen a i.castSucc x) : seen a i.succ x :=
        fun v hv => Nat.lt_succ_of_lt (h v hv)
      exact (mem G a _ _).mpr (And.imp hm hm ((mem G a _ _).mp h))
    exact (close_mono _ hs).trans (closed G a hg _).le

def flag (hg : Loopless G) : Flag (cone G) n := by
  refine ⟨levels G a,?_,?_,?_⟩
  · ext e
    cases e with
    | inl e =>
      rw [mem]
      change (seen a 0 (some (G.tail e)) ∧ _) ↔ _
      simp [node]
    | inr v => simp [star_edge]
  · ext e
    have h (x) : seen a (Fin.last n) x := fun v _ => (a v).isLt
    rw [mem]
    exact iff_of_true ⟨h _,h _⟩ (mem_univ _)
  · intro i
    exact ⟨next a i,by simp [next,star_edge],advance G a hg i⟩

end AO.Flats.Star
