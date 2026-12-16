import AO.Flats
import Mathlib.Data.Finset.Sort

/-!
# Finite computation of the graphical closure

The Floyd–Warshall recurrence materializes one relation on vertex pairs for
each pivot. A pair is stored when its Boolean entry is true. The counter
charges one entry per ordered pair and pivot, regardless of its truth value.
This is a bound on table entries, independent of the cost of a lookup in
the chosen representation. Initialization and the final edge filter are
separate from the pivot counter.
-/
namespace AO.Flats.Floyd
open Finset Relation AO.Orientation

variable {V E : Type}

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

/-- The second coordinate records the number of pivot table entries. -/
def sweep (G : Graph V E) (A : Finset E) : List V → Table V × ℕ
  | [] => (seed G A,0)
  | p::ps =>
    let state := sweep G A ps
    (pivot p state.1, state.2 + (univ : Finset (V × V)).card)

variable (G : Graph V E) (A : Finset E)

theorem sweep_budget (ps : List V) :
    (sweep G A ps).2 = ps.length * Fintype.card V ^ 2 := by
  induction ps with
  | nil => simp [sweep]
  | cons p ps ih => simp [sweep,ih,Fintype.card_prod,pow_two,add_mul]

theorem sweep_through (ps : List V) {v : V} (hv : v ∈ ps) :
    Through (sweep G A ps).1 v := by
  induction ps with
  | nil => simp at hv
  | cons p ps ih =>
    rcases List.mem_cons.mp hv with rfl|h
    · exact through_pivot _ _
    · exact through_preserved _ _ (ih h)

theorem seed_subset (ps : List V) : seed G A ⊆ (sweep G A ps).1 := by
  induction ps with
  | nil => exact Subset.refl _
  | cons p ps ih =>
    rintro ⟨x,y⟩ h
    exact (mem_pivot p _ x y).mpr (.inl (ih h))

theorem sound (ps : List V) {x y : V} (h : (x,y) ∈ (sweep G A ps).1) :
    ReflTransGen (Link G A) x y := by
  induction ps generalizing x y with
  | nil =>
    rcases (mem_seed G A x y).mp h with rfl|h
    · exact .refl
    · exact .single h
  | cons p ps ih =>
    rcases (mem_pivot p (sweep G A ps).1 x y).mp h with h|⟨a,b⟩
    · exact ih h
    · exact (ih a).trans (ih b)

theorem complete (ps : List V) (covers : ∀ x, x ∈ ps) {x y : V}
    (h : ReflTransGen (Link G A) x y) : (x,y) ∈ (sweep G A ps).1 := by
  induction h with
  | refl => exact seed_subset G A ps ((mem_seed _ _ _ _).mpr (.inl rfl))
  | tail _ h ih =>
    exact sweep_through G A ps (covers _) _ _ ih
      (seed_subset G A ps ((mem_seed _ _ _ _).mpr (.inr h)))

def computeWith [Fintype E] (ps : List V) : Finset E × ℕ :=
  let state := sweep G A ps
  (univ.filter (fun e => (G.tail e,G.head e) ∈ state.1), state.2)

theorem computeWith_spec [Fintype E] (ps : List V) (covers : ∀ x, x ∈ ps) :
    computeWith G A ps = (close G A, ps.length * Fintype.card V ^ 2) := by
  refine Prod.ext ?_ (sweep_budget G A ps)
  ext e
  simp only [computeWith,mem_filter,mem_univ,true_and,mem_close]
  exact ⟨sound G A ps,complete G A ps covers⟩
end Sweep

variable [Fintype V] [LinearOrder V] [Fintype E] (G : Graph V E) (A : Finset E)

def compute := computeWith G A (univ.sort (· ≤ ·))

/-- The closure in the flag definition, computed using exactly |V|³
logical entries across the pivot tables. -/
theorem compute_spec : compute G A = (close G A,Fintype.card V ^ 3) := by
  rw [compute,computeWith_spec G A _ (by simp),length_sort,card_univ]
  rw [pow_succ _ 2,mul_comm]

end AO.Flats.Floyd
