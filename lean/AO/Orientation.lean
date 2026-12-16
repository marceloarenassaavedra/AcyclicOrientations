import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# Acyclic orientations, deletion and contraction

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

def Loopless : Prop := ∀ e, G.tail e ≠ G.head e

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

theorem count_pos [Fintype E] [Fintype V] (h : Loopless G) : 0 < count G := by
  let f (v : V) := (((Fintype.equivFin V) v).val : ℤ)
  have inj : Function.Injective f := by
    intro u v huv
    apply (Fintype.equivFin V).injective
    exact Fin.ext (Int.ofNat_inj.mp huv)
  let s (e : E) := decide (f (G.tail e) < f (G.head e))
  have hs : Ranked G s := by
    refine ⟨f, ?_⟩
    intro e
    have hn : f (G.tail e) ≠ f (G.head e) := fun he => h e (inj he)
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · simp [src,dst,s,hlt]
    · simpa [src,dst,s,not_lt.mpr hgt.le] using hgt
  have hi := Finset.single_le_sum (f := fun t => if Ranked G t then 1 else (0:ℕ))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  simp only [if_pos hs] at hi
  exact hi

theorem count_zero_of_loop [Fintype E] (e : E) (h : G.tail e = G.head e) :
    count G = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  rw [if_neg]
  rintro ⟨f,hf⟩
  simpa [src,dst,h] using hf e

def insertEdge (u v : V) : Graph V (Option E) :=
  ⟨fun e => e.elim u G.tail, fun e => e.elim v G.head⟩

/-- Identify u with v while leaving an unused isolated vertex at u.
Isolated vertices have no edge signs, so no extra multiplicity appears. -/
def merge (u v x : V) := if x = u then v else x

def contract (u v : V) : Graph V E :=
  ⟨merge u v ∘ G.tail, merge u v ∘ G.head⟩

def extend (s : E → Bool) (b : Bool) : Option E → Bool := fun e => e.elim b s

def signEquiv : ((E → Bool) × Bool) ≃ (Option E → Bool) where
  toFun t := extend t.1 t.2
  invFun t := (fun e => t (some e), t none)
  left_inv _ := rfl
  right_inv t := by funext e; cases e <;> rfl

theorem increasing_insert (u v : V) (s : E → Bool) (b : Bool) (f : V → ℤ) :
    Increasing (insertEdge G u v) (extend s b) f ↔
    Increasing G s f ∧ (if b then f u < f v else f v < f u) := by
  constructor
  · intro h
    refine ⟨fun e => h (some e), ?_⟩
    cases b <;> exact h none
  · rintro ⟨h,he⟩ (_ | e)
    · cases b <;> exact he
    · exact h e

theorem ranked_contract (u v : V) (s : E → Bool) :
    Ranked (contract G u v) s ↔ ∃ f, Increasing G s f ∧ f u = f v := by
  have key (f : V → ℤ) :
      Increasing (contract G u v) s f ↔ Increasing G s (f ∘ merge u v) := by
    unfold Increasing
    apply forall_congr'
    intro e
    simp only [src,dst,contract,Function.comp_apply]
    cases s e <;> rfl
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f ∘ merge u v,(key f).mp hf,?_⟩
    by_cases hv : v = u <;> simp [merge,hv]
  · rintro ⟨f,hf,he⟩
    have eq : f ∘ merge u v = f := by
      funext x
      by_cases h : x = u <;> simp [merge,h,he]
    exact ⟨f,(key f).mpr (eq.symm ▸ hf)⟩

theorem ranked_both_iff_contract {u v : V} (hne : u ≠ v) (s : E → Bool) :
    (Ranked (insertEdge G u v) (extend s true) ∧
      Ranked (insertEdge G u v) (extend s false)) ↔ Ranked (contract G u v) s := by
  rw [ranked_contract]
  simp only [Ranked, increasing_insert, if_true, Bool.false_eq_true, if_false]
  constructor
  · rintro ⟨⟨f,hf,hf'⟩,⟨g,hg,hg'⟩⟩
    refine ⟨fun x => (g u - g v) * f x + (f v - f u) * g x, ?_, by ring⟩
    intro e
    exact add_lt_add (mul_lt_mul_of_pos_left (hf e) (sub_pos.mpr hg'))
      (mul_lt_mul_of_pos_left (hg e) (sub_pos.mpr hf'))
  · rintro ⟨f,hf,he⟩
    let t (x y : V) := 2 * f y + if y = x then 1 else 0
    have ht (x : V) : Increasing G s (t x) := by
      intro e
      have he' := hf e
      unfold t
      split_ifs <;> omega
    refine ⟨⟨t v,ht v,?_⟩,⟨t u,ht u,?_⟩⟩
    · simp [t,hne,he]
    · simp [t,hne.symm,he]

theorem ranked_either_iff {u v : V} (hne : u ≠ v) (s : E → Bool) :
    (Ranked (insertEdge G u v) (extend s true) ∨
      Ranked (insertEdge G u v) (extend s false)) ↔ Ranked G s := by
  constructor
  · rintro (⟨f,hf⟩ | ⟨f,hf⟩) <;> exact ⟨f,fun e => hf (some e)⟩
  · rintro ⟨f,hf⟩
    rcases lt_trichotomy (f u) (f v) with h | h | h
    · exact Or.inl ⟨f,(increasing_insert G u v s true f).mpr ⟨hf,h⟩⟩
    · have hc := (ranked_contract G u v s).mpr ⟨f,hf,h⟩
      exact Or.inl ((ranked_both_iff_contract G hne s).mpr hc).1
    · exact Or.inr ⟨f,(increasing_insert G u v s false f).mpr ⟨hf,h⟩⟩

theorem deletion_contraction [Fintype E] {u v : V} (hne : u ≠ v) :
    count (insertEdge G u v) = count G + count (contract G u v) := by
  letI : DecidableEq (Option E) := Classical.typeDecidableEq _
  unfold count
  refine (Equiv.sum_comp (signEquiv (E := E))
    (fun t => if Ranked (insertEdge G u v) t then 1 else (0:ℕ))).symm.trans ?_
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_bool]
  change (if Ranked (insertEdge G u v) (extend s true) then 1 else 0) +
    (if Ranked (insertEdge G u v) (extend s false) then 1 else 0) = _
  rw [← ranked_either_iff G hne s, ← ranked_both_iff_contract G hne s]
  by_cases ht : Ranked (insertEdge G u v) (extend s true) <;>
    by_cases hf : Ranked (insertEdge G u v) (extend s false) <;> simp [ht,hf]

theorem count_contract_le [Fintype E] (u v : V) :
    count (contract G u v) ≤ count G := by
  apply Finset.sum_le_sum
  intro s _
  by_cases h : Ranked (contract G u v) s
  · obtain ⟨f,hf,_⟩ := (ranked_contract G u v s).mp h
    simp [h,show Ranked G s from ⟨f,hf⟩]
  · simp [h]

theorem deletion_ratio [Fintype E] [Fintype V] (hG : Loopless G)
    {u v : V} (hne : u ≠ v) :
    1 / 2 ≤ (count G : ℝ) / count (insertEdge G u v) ∧
    (count G : ℝ) / count (insertEdge G u v) ≤ 1 := by
  rw [deletion_contraction G hne]
  have hpos : (0 : ℝ) < count G := by exact_mod_cast count_pos G hG
  have hle : (count (contract G u v) : ℝ) ≤ count G := by
    exact_mod_cast count_contract_le G u v
  rw [Nat.cast_add]
  have hs : 0 < (count G : ℝ) + count (contract G u v) := by positivity
  rw [le_div_iff₀ hs, div_le_iff₀ hs]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (count (contract G u v))]

end AO.Orientation
