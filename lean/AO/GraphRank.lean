import AO.Deletion
import AO.Orientation
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Sum

/-! The rank of the cone over a graph. Original edges impose equality
of two Boolean vertex labels. A spoke imposes equality to the fixed
label false at the apex. A set A of contracted original edges supplies
equalities that hold throughout the construction. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation
namespace AO.Cone

variable {V E : Type} (G : Graph V E) (A : Finset E)
local instance (priority := high) : DecidableEq (E ⊕ V) := Classical.typeDecidableEq _

def Same {α : Type} (f : V → α) := ∀ e ∈ A, f (G.tail e) = f (G.head e)

def EqAt (f : V → Bool) : E ⊕ V → Prop
  | .inl e => f (G.tail e) = f (G.head e)
  | .inr v => f v = false

def Sol (X : Finset (E ⊕ V)) (f : V → Bool) :=
  Same G A f ∧ ∀ i ∈ X, EqAt G f i

variable [Fintype V]
def sols (X : Finset (E ⊕ V)) := univ.filter (Sol G A X)

lemma mem_sols (X : Finset (E ⊕ V)) (f : V → Bool) :
    f ∈ sols G A X ↔ Sol G A X f := by simp [sols]

def lg (X : Finset (E ⊕ V)) := Nat.log 2 (sols G A X).card

variable {X Y : Finset (E ⊕ V)} {i : E ⊕ V}

lemma lg_anti (h : X ⊆ Y) : lg G A Y ≤ lg G A X := by
  apply Nat.log_mono_right
  apply card_le_card
  intro f hf
  rw [mem_sols] at hf ⊢
  exact ⟨hf.1, fun j hj => hf.2 j (h hj)⟩

omit [Fintype V] in
private lemma eqAt_flip (f g : V → Bool) (hi : ¬ EqAt G g i) :
    EqAt G (fun v => f v ^^ g v) i ↔ ¬ EqAt G f i := by
  cases i with
  | inl e =>
    simp only [EqAt] at hi ⊢
    revert hi
    generalize g (G.tail e) = a
    generalize g (G.head e) = b
    generalize f (G.tail e) = c
    generalize f (G.head e) = d
    decide +revert
  | inr v =>
    simp only [EqAt] at hi ⊢
    revert hi
    generalize g v = a
    generalize f v = b
    decide +revert

private lemma lg_step :
    (if ∀ f, Sol G A X f → EqAt G f i then lg G A X else lg G A X - 1)
      = lg G A (insert i X) ∧
    (lg G A (insert i X) = lg G A X ↔ ∀ f, Sol G A X f → EqAt G f i) := by
  have hfilter : sols G A (insert i X) = (sols G A X).filter (fun f => EqAt G f i) := by
    ext f
    simp only [mem_filter, mem_sols, Sol, forall_mem_insert]
    tauto
  by_cases h : ∀ f, Sol G A X f → EqAt G f i
  · have he : sols G A (insert i X) = sols G A X :=
      hfilter.trans (filter_true_of_mem (fun f hf => h f ((mem_sols _ _ _ _).mp hf)))
    rw [if_pos h]
    have hlg : lg G A (insert i X) = lg G A X := by rw [lg,lg,he]
    exact ⟨hlg.symm,iff_of_true hlg h⟩
  rw [if_neg h]
  push_neg at h
  obtain ⟨g,hg,hgi⟩ := h
  let flip (f : V → Bool) := fun v => f v ^^ g v
  have invol (f : V → Bool) : flip (flip f) = f := by
    funext v
    simp [flip,Bool.xor_assoc]
  have stay (f : V → Bool) (hf : f ∈ sols G A X) : flip f ∈ sols G A X := by
    rw [mem_sols] at hf ⊢
    constructor
    · intro e he
      simp only [flip, hf.1 e he, hg.1 e he]
    intro j hj
    have hx := hf.2 j hj
    have hy := hg.2 j hj
    cases j <;> simp only [EqAt, flip] at hx hy ⊢ <;> simp [hx,hy]
  have swap (f : V → Bool) : EqAt G (flip f) i ↔ ¬ EqAt G f i := eqAt_flip G f g hgi
  have he : ((sols G A X).filter fun f => ¬ EqAt G f i).card =
      ((sols G A X).filter fun f => EqAt G f i).card := by
    apply card_bij' (fun f _ => flip f) (fun f _ => flip f)
    · intro f hf
      obtain ⟨ha,hb⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨stay f ha,(swap f).mpr hb⟩
    · intro f hf
      obtain ⟨ha,hb⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨stay f ha, fun hh => (swap f).mp hh hb⟩
    · exact fun f _ => invol f
    · exact fun f _ => invol f
  have hsum := sum_filter_add_sum_filter_not (sols G A X) (fun f => EqAt G f i) (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, he, ← hfilter, ← mul_two] at hsum
  have hn : (sols G A (insert i X)).card ≠ 0 := by
    apply ne_of_gt
    apply card_pos.mpr
    refine ⟨fun _ => false, (mem_sols _ _ _ _).mpr ⟨fun _ _ => rfl, ?_⟩⟩
    rintro (_|_) _ <;> rfl
  have hl : lg G A X = lg G A (insert i X) + 1 := by
    unfold lg
    rw [← hsum, Nat.log_mul_base Nat.one_lt_two hn]
  rw [hl]
  exact ⟨rfl, ⟨fun heq => by omega, fun h => (hgi (h g hg)).elim⟩⟩

private lemma codim_iff :
    lg G A ∅ - lg G A (insert i X) = lg G A ∅ - lg G A X ↔
    ∀ f, Sol G A X f → EqAt G f i := by
  rw [← (lg_step G A).2]
  have := lg_anti G A (empty_subset X)
  have := lg_anti G A (empty_subset (insert i X))
  omega

private lemma lg_jump (i : E ⊕ V) (X : Finset (E ⊕ V)) :
    lg G A ∅ - lg G A (insert i X) ≤ lg G A ∅ - lg G A X + 1 := by
  have hs := (lg_step G A (X := X) (i := i)).1
  generalize lg G A ∅ = a at *
  generalize lg G A X = b at *
  generalize lg G A (insert i X) = c at *
  split at hs <;> omega

private lemma lg_span {X Y : Finset (E ⊕ V)} {i : E ⊕ V} (h : X ⊆ Y)
    (hx : lg G A ∅ - lg G A (insert i X) = lg G A ∅ - lg G A X) :
    lg G A ∅ - lg G A (insert i Y) = lg G A ∅ - lg G A Y :=
  (codim_iff G A).mpr (fun f hf =>
    (codim_iff G A (i := i) (X := X)).mp hx f ⟨hf.1, fun j hj => hf.2 j (h hj)⟩)

def mat : Rank (E ⊕ V) where
  rk X := lg G A ∅ - lg G A X
  empty := Nat.sub_self _
  mono := fun _ _ h => Nat.sub_le_sub_left (lg_anti G A h) _
  step := lg_jump G A
  span := lg_span G A

lemma span_iff :
    (mat G A).rk (insert i X) = (mat G A).rk X ↔ ∀ f, Sol G A X f → EqAt G f i :=
  codim_iff G A

lemma singleton_zero :
    (mat G A).rk {i} = 0 ↔ ∀ f : V → Bool, Same G A f → EqAt G f i := by
  have h := span_iff G A (i := i) (X := ∅)
  simpa [Sol, (mat G A).empty] using h

lemma contract_eq (e : E) (X : Finset (E ⊕ V)) :
    ((mat G A).contract (.inl e)).rk X = (mat G (insert e A)).rk X := by
  have hl (Y : Finset (E ⊕ V)) : lg G A (insert (.inl e) Y) = lg G (insert e A) Y := by
    unfold lg
    congr 2
    ext f
    simp only [mem_sols, Sol, Same, forall_mem_insert, EqAt]
    tauto
  have hle := lg_anti G A (empty_subset (insert (.inl e) X))
  have hs : lg G A {.inl e} = lg G (insert e A) ∅ := hl ∅
  have hbound := lg_anti G A (empty_subset ({.inl e} : Finset (E ⊕ V)))
  rw [hs] at hbound
  simp only [mat, Rank.contract, hl, hs] at hle ⊢
  omega

end AO.Cone
