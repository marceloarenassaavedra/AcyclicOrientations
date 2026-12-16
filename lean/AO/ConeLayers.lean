import AO.LayerEnum
import AO.Stage

/-! The cone and the contracted cone meet the connectedness and edge
coverage hypotheses of the graphical enumeration. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation Relation
namespace AO.Flats
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {u v : V}

omit [Fintype V] in
lemma edges_all : edges G Set.univ = univ := by
  ext e
  simp [Inside]

lemma conn_cone : Conn (cone G) Set.univ := by
  have h (x : Option V) : Reach (cone G) (edges (cone G) Set.univ) none x := by
    cases x with
    | none => exact .refl
    | some a =>
      rw [edges_all]
      exact .single ⟨Sum.inr a,mem_univ _,.inl ⟨rfl,rfl⟩⟩
  intro x _ y _
  exact (reach_symm _ (h x)).trans (h y)

lemma edges_contract (hne : u ≠ v) :
    edges (contract (cone G) (some u) (some v)) (Set.univ \ {some u}) = univ := by
  have hm (x : Option V) : merge (some u) (some v) x ∈ (Set.univ \ {some u}) := by
    by_cases h : x = some u <;> simp [merge,h,hne.symm]
  ext e
  rw [mem_edges]
  exact iff_of_true ⟨hm _,hm _⟩ (mem_univ _)

lemma conn_contract (hne : u ≠ v) :
    Conn (contract (cone G) (some u) (some v)) (Set.univ \ {some u}) := by
  let K := contract (cone G) (some u) (some v)
  have h (x : Option V) (hx : x ∈ (Set.univ \ {some u})) :
      Reach K (edges K (Set.univ \ {some u})) none x := by
    cases x with
    | none => exact .refl
    | some a =>
      have ha : some a ≠ some u := hx.2
      unfold K
      rw [edges_contract G hne]
      refine .single ⟨Sum.inr a,mem_univ _,.inl ⟨?_,?_⟩⟩
      · exact merge_none _ _
      · change merge (some u) (some v) (some a) = some a
        simp [merge,ha]
  intro x hx y hy
  exact (reach_symm _ (h x hx)).trans (h y hy)

lemma ncard_contract (x : V) :
    (Set.univ \ {some x} : Set (Option V)).ncard = Fintype.card V := by
  have hn := Set.ncard_diff_add_ncard_of_subset (Set.subset_univ {some x})
  simpa [Set.ncard_univ,Nat.card_eq_fintype_card] using hn

end AO.Flats
