import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation

/-!
# Acyclic orientations

An undirected graph is given by a finite set of edge labels and two incidence maps.
This encoding allows parallel edges. We never count two topological orderings of
the same orientation as distinct. The objects counted are functions from edge
labels to one of the two directions. A directed cycle means a nonempty path from
a vertex to itself.
-/

noncomputable section
open Classical
namespace AO.Orientation

structure Graph (V E : Type*) where
  tail : E → V
  head : E → V

variable {V E : Type*} (G : Graph V E)

def src (s : E → Bool) (e : E) : V := if s e then G.tail e else G.head e
def dst (s : E → Bool) (e : E) : V := if s e then G.head e else G.tail e

def Arc (s : E → Bool) (u v : V) : Prop :=
  ∃ e, src G s e = u ∧ dst G s e = v

def Acyclic (s : E → Bool) : Prop :=
  ∀ v, ¬ Relation.TransGen (Arc G s) v v

def Increasing (s : E → Bool) (f : V → ℤ) : Prop :=
  ∀ e, f (src G s e) < f (dst G s e)

def Ranked (s : E → Bool) : Prop := ∃ f, Increasing G s f

theorem increasing_path {s : E → Bool} {f : V → ℤ} (hf : Increasing G s f)
    {u v : V} (h : Relation.TransGen (Arc G s) u v) : f u < f v := by
  induction h with
  | single h =>
    obtain ⟨e,rfl,rfl⟩ := h
    exact hf e
  | tail _ h ih =>
    obtain ⟨e,rfl,rfl⟩ := h
    exact lt_trans ih (hf e)

theorem ranked_iff_acyclic [Fintype V] (s : E → Bool) : Ranked G s ↔ Acyclic G s := by
  constructor
  · rintro ⟨f,hf⟩ v h
    exact lt_irrefl _ (increasing_path G hf h)
  · intro h
    let S (v : V) := Finset.univ.filter fun u => Relation.TransGen (Arc G s) u v
    have mem (u v : V) : u ∈ S v ↔ Relation.TransGen (Arc G s) u v := by simp [S]
    refine ⟨fun v => ((S v).card : ℤ), ?_⟩
    intro e
    have he : Arc G s (src G s e) (dst G s e) := ⟨e,rfl,rfl⟩
    have hsub : S (src G s e) ⊂ S (dst G s e) := by
      constructor
      · intro u hu
        exact (mem _ _).mpr (.tail ((mem _ _).mp hu) he)
      · intro hle
        exact h _ ((mem _ _).mp (hle ((mem _ _).mpr (.single he))))
    exact Int.ofNat_lt.mpr (Finset.card_lt_card hsub)

def count [Fintype E] : ℕ := ∑ s : E → Bool, if Ranked G s then 1 else 0

theorem count_eq_acyclic [Fintype E] [Fintype V] :
    count G = ∑ s : E → Bool, if Acyclic G s then 1 else 0 := by
  simp only [count, ranked_iff_acyclic]

end AO.Orientation
