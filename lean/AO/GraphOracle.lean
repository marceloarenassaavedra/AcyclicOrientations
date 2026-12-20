import AO.GraphRank
import AO.DeletionGreedy
import Mathlib.Data.Fintype.Option

/-! Reachability in the cone graph. The Floyd–Warshall recurrence adds
one pivot at a time to the set of allowed intermediate vertices. -/
namespace AO.Cone.Floyd
open Finset Relation AO.Orientation

variable {V E : Type}

def Link (G : Graph V E) (A : Finset E) (x y : V) : Prop :=
  ∃ e ∈ A, (G.tail e = x ∧ G.head e = y) ∨ (G.tail e = y ∧ G.head e = x)

abbrev Table (V : Type) := Finset (V × V)

section Sweep
variable [Fintype V] [DecidableEq V]

/-- Initial relation containing the diagonal and both directions of each edge. -/
def seed (G : Graph V E) (A : Finset E) : Table V :=
  univ.image (fun v => (v,v)) ∪
  (A.image (fun e => (G.tail e,G.head e)) ∪ A.image (fun e => (G.head e,G.tail e)))

theorem mem_seed (G : Graph V E) (A : Finset E) (x y : V) :
    (x,y) ∈ seed G A ↔ x = y ∨ Link G A x y := by
  simp only [seed,mem_union,mem_image,Prod.mk.injEq,mem_univ,true_and,Link]
  constructor
  · rintro (⟨v,rfl,rfl⟩ | ⟨e,he,a,b⟩ | ⟨e,he,a,b⟩)
    · exact .inl rfl
    · exact .inr ⟨e,he,.inl ⟨a,b⟩⟩
    · exact .inr ⟨e,he,.inr ⟨b,a⟩⟩
  · rintro (rfl | ⟨e,he,⟨a,b⟩|⟨a,b⟩⟩)
    · exact .inl ⟨_,rfl,rfl⟩
    · exact .inr (.inl ⟨e,he,a,b⟩)
    · exact .inr (.inr ⟨e,he,b,a⟩)

def pivot (p : V) (R : Table V) : Table V :=
  univ.filter fun q => q ∈ R ∨ (q.1,p) ∈ R ∧ (p,q.2) ∈ R

theorem mem_pivot (p : V) (R : Table V) (x y : V) :
    (x,y) ∈ pivot p R ↔ (x,y) ∈ R ∨ (x,p) ∈ R ∧ (p,y) ∈ R := by
  simp [pivot]

/-- Through a processed vertex, two true entries can always be composed. -/
def Through (R : Table V) (v : V) : Prop :=
  ∀ x y, (x,v) ∈ R → (v,y) ∈ R → (x,y) ∈ R

theorem through_pivot (p : V) (R : Table V) : Through (pivot p R) p := by
  intro x y hx hy
  rw [mem_pivot] at hx hy ⊢
  exact .inr ⟨hx.elim id And.left, hy.elim id And.right⟩

theorem through_preserved (p : V) (R : Table V) {v : V} (h : Through R v) :
    Through (pivot p R) v := by
  intro x y hx hy
  rw [mem_pivot] at hx hy ⊢
  rcases hx with a|⟨a,b⟩ <;> rcases hy with c|⟨c,d⟩
  · exact .inl (h _ _ a c)
  · exact .inr ⟨h _ _ a c,d⟩
  · exact .inr ⟨a,h _ _ b c⟩
  · exact .inr ⟨a,d⟩

def sweep (G : Graph V E) (A : Finset E) : List V → Table V
  | [] => seed G A
  | p :: ps => pivot p (sweep G A ps)

variable (G : Graph V E) (A : Finset E)

theorem sweep_through (ps : List V) {v : V} (hv : v ∈ ps) :
    Through (sweep G A ps) v := by
  induction ps with
  | nil => simp at hv
  | cons p ps ih =>
    rcases List.mem_cons.mp hv with rfl|h
    · exact through_pivot _ _
    · exact through_preserved _ _ (ih h)

theorem seed_subset (ps : List V) : seed G A ⊆ (sweep G A ps) := by
  induction ps with
  | nil => exact Subset.refl _
  | cons p ps ih =>
    rintro ⟨x,y⟩ h
    exact (mem_pivot p _ x y).mpr (.inl (ih h))

theorem sound (ps : List V) {x y : V} (h : (x,y) ∈ (sweep G A ps)) :
    ReflTransGen (Link G A) x y := by
  induction ps generalizing x y with
  | nil =>
    rcases (mem_seed G A x y).mp h with rfl|h
    · exact .refl
    · exact .single h
  | cons p ps ih =>
    rcases (mem_pivot p (sweep G A ps) x y).mp h with h|⟨a,b⟩
    · exact ih h
    · exact (ih a).trans (ih b)

theorem complete (ps : List V) (covers : ∀ x, x ∈ ps) {x y : V}
    (h : ReflTransGen (Link G A) x y) : (x,y) ∈ (sweep G A ps) := by
  induction h with
  | refl => exact seed_subset G A ps ((mem_seed _ _ _ _).mpr (.inl rfl))
  | tail _ h ih =>
    exact sweep_through G A ps (covers _) _ _ ih
      (seed_subset G A ps ((mem_seed _ _ _ _).mpr (.inr h)))

end Sweep
end AO.Cone.Floyd

noncomputable section
open scoped Classical
open Finset Relation AO.Orientation
namespace AO.Cone
open Floyd
variable {V E : Type} (G : Graph V E)
local instance (priority := high) decOracleSum : DecidableEq (E ⊕ V) := Classical.typeDecidableEq _

def cone : Graph (Option V) (E ⊕ V) :=
  ⟨Sum.elim (some ∘ G.tail) (fun _ => none), Sum.elim (some ∘ G.head) some⟩

private lemma eqAt_iff (i : E ⊕ V) (f : V → Bool) :
    EqAt G f i ↔ ((cone G).tail i).elim false f = ((cone G).head i).elim false f := by
  cases i
  · rfl
  · exact eq_comm

private lemma forced_iff (X : Finset (E ⊕ V)) (i : E ⊕ V) :
    (∀ f, Sol G ∅ X f → EqAt G f i) ↔
    ReflTransGen (Link (cone G) X) ((cone G).tail i) ((cone G).head i) := by
  let H := cone G
  constructor
  · intro h
    let r := ReflTransGen (Link H X)
    let p (v : Option V) := r (H.tail i) v
    let b (v : Option V) := decide (p v) ^^ decide (p none)
    let f (v : V) := b (some v)
    have hb (v : Option V) : v.elim false f = b v := by
      cases v
      · simp [b]
      · rfl
    have hs : Sol G ∅ X f := by
      refine ⟨by simp [Same],?_⟩
      intro e he
      rw [eqAt_iff,hb,hb]
      have hp : p (H.tail e) ↔ p (H.head e) :=
        ⟨fun hu => ReflTransGen.tail hu ⟨e,he,.inl ⟨rfl,rfl⟩⟩,
         fun hu => ReflTransGen.tail hu ⟨e,he,.inr ⟨rfl,rfl⟩⟩⟩
      change b (H.tail e) = b (H.head e)
      simp only [b,hp]
    have hi := (eqAt_iff G i f).mp (h f hs)
    rw [hb,hb] at hi
    change b (H.tail i) = b (H.head i) at hi
    change p (H.head i)
    have hp : p (H.tail i) := .refl
    by_contra hn
    simp [b,hp,hn] at hi
  · intro hr f hf
    rw [eqAt_iff]
    suffices ∀ x y, ReflTransGen (Link (cone G) X) x y → x.elim false f = y.elim false f from
      this _ _ hr
    intro x y h
    induction h with
    | refl => rfl
    | tail _ hl ih =>
      obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hl
      · exact ih.trans ((eqAt_iff G e f).mp (hf.2 e he))
      · exact ih.trans ((eqAt_iff G e f).mp (hf.2 e he)).symm

variable [Fintype V]

def pivots (V : Type) [Fintype V] := (univ : Finset (Option V)).toList

/-- Run one reachability calculation per queried label, excluding that label. -/
abbrev test (X : Finset (E ⊕ V)) (e : E ⊕ V) :=
  ((cone G).tail e, (cone G).head e) ∈ sweep (cone G) (X.erase e) (pivots V)

def oracle (X : Finset (E ⊕ V)) : Bool := decide (∀ e ∈ X, ¬ test G X e)

lemma test_iff (X : Finset (E ⊕ V)) {e : E ⊕ V} (he : e ∈ X) :
    test G X e ↔ (mat G ∅).rk X = (mat G ∅).rk (X.erase e) := by
  have h := span_iff G ∅ (i := e) (X := X.erase e)
  rw [insert_erase he, forced_iff] at h
  rw [h]
  exact ⟨sound _ _ _, complete _ _ _ (by simp [pivots])⟩

theorem oracle_eq : oracle G = (mat G ∅).indepOracle := by
  funext X
  unfold oracle Rank.indepOracle
  apply decide_eq_decide.mpr
  constructor
  · intro h
    apply le_antisymm ((mat G ∅).le_card X)
    by_contra! hlt
    obtain ⟨e,he,hre⟩ := (mat G ∅).exists_redundant hlt
    exact h e he ((test_iff G X he).mpr hre.symm)
  · intro h e he ht
    have hl := (mat G ∅).le_card (X.erase e)
    rw [← (test_iff G X he).mp ht,h] at hl
    exact not_le_of_gt (card_erase_lt_of_mem he) hl

end AO.Cone
