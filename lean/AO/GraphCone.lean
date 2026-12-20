import AO.GraphOrient

/-! The count of NBC bases in the cone equals the number of acyclic
orientations, including for graphs with loops and parallel edges. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation
namespace AO.Cone

variable {V E : Type} (G : Graph V E) (A : Finset E) [Fintype V]
local instance (priority := high) : DecidableEq (E ⊕ V) := Classical.typeDecidableEq _

private lemma single_one {i : E ⊕ V} (h : (mat G A).rk {i} ≠ 0) :
    (mat G A).rk {i} = 1 := by
  have ha := (mat G A).le_card {i}
  rw [card_singleton] at ha
  omega

lemma spoke_rank (x : V) : (mat G A).rk {.inr x} = 1 := by
  apply single_one
  intro h
  rw [singleton_zero] at h
  have := h (fun _ => true) (fun _ _ => rfl)
  contradiction

/-- Adding a spoke either hits an existing component or creates a new one. -/
lemma spokes (W : Finset V) : (mat G A).b ((∅ : Finset E).disjSum W) = 1 := by
  induction W using Finset.induction_on with
  | empty =>
    rw [disjSum_eq_empty.mpr ⟨rfl,rfl⟩, Rank.b_empty]
  | @insert x W hx ih =>
    let T := (∅ : Finset E).disjSum W
    have hT : (∅ : Finset E).disjSum (insert x W) = insert (.inr x) T := by
      ext i
      cases i <;> simp [T]
    have hn : Sum.inr x ∉ T := by simp [T,hx]
    rw [hT]
    let C (v : V) := ∀ g : V → Bool, Same G A g → g x = g v
    by_cases h : ∃ v ∈ W, C v
    · obtain ⟨v,hv,hc⟩ := h
      have hp : (mat G A).rk (insert (.inr x) {.inr v}) = (mat G A).rk {.inr v} := by
        rw [span_iff]
        intro g hg
        exact (hc g hg.1).trans (hg.2 _ (mem_singleton_self _))
      rw [Rank.b_parallel _ hn (spoke_rank G A x) (inr_mem_disjSum.mpr hv)
        (spoke_rank G A v) (hp.trans (spoke_rank G A v))]
      exact ih
    · let f (v : V) := decide (C v)
      have hs : Same G A f := by
        intro e he
        simp only [f, C]
        congr 1
        apply propext
        exact ⟨fun h g hg => (h g hg).trans (hg e he),
          fun h g hg => (h g hg).trans (hg e he).symm⟩
      have hsol : Sol G A T f := by
        refine ⟨hs,?_⟩
        rintro (e|v) hi
        · simp [T] at hi
        · exact decide_eq_false (fun hv => h ⟨v,inr_mem_disjSum.mp hi,hv⟩)
      have hsx : (mat G A).rk (insert (.inr x) T) ≠ (mat G A).rk T := by
        intro he
        rw [span_iff] at he
        have hf : f x = false := he f hsol
        simp [f,C] at hf
      rw [Rank.b_coloop _ hn hsx]
      exact ih

variable [Fintype E]

private lemma ways_loop {e : E} {S : Finset E} (h : (mat G A).rk {.inl e} = 0)
    (he : e ∈ S) : ways G A S = 0 := by
  rw [singleton_zero] at h
  apply sum_eq_zero
  intro t _
  apply if_neg
  rintro ⟨_,f,hf,hi⟩
  let g (v : V) := decide (f v = f (G.tail e))
  have hg : Same G A g := by
    intro j hj
    simp only [g, hf j hj]
  have hfe : f (G.head e) = f (G.tail e) := by
    have hh : g (G.tail e) = g (G.head e) := h g hg
    simpa [g] using hh.symm
  cases ht : t e <;> simpa [src,dst,hfe,ht] using hi e he

theorem cone_ways (S : Finset E) :
    (mat G A).b (S.disjSum univ) = ways G A S := by
  induction S using Finset.induction_on generalizing A with
  | empty => rw [spokes, ways_empty, Nat.cast_one]
  | @insert e S he ih =>
    have hx : (insert e S).disjSum (univ : Finset V) = insert (.inl e) (S.disjSum univ) := by
      ext i
      cases i <;> simp
    rw [hx]
    by_cases h : (mat G A).rk {.inl e} = 0
    · rw [Rank.b_loop _ (mem_insert_self _ _) h, ways_loop G A h (mem_insert_self _ _), Nat.cast_zero]
    have hn := single_one G A h
    rw [singleton_zero] at h
    push_neg at h
    obtain ⟨g,hg,hne⟩ := h
    have hsp : (mat G A).rk (insert (.inl e) (S.disjSum univ)) =
        (mat G A).rk (S.disjSum univ) := by
      rw [span_iff]
      intro f hf
      have hall (x : V) : f x = false := hf.2 (.inr x) (inr_mem_disjSum.mpr (mem_univ _))
      exact (hall _).trans (hall _).symm
    have hr : ((mat G A).contract (.inl e)).b (S.disjSum univ) =
        (mat G (insert e A)).b (S.disjSum univ) :=
      Rank.b_congr _ (fun X _ => contract_eq G A e X)
    rw [Rank.b_split _ (by simpa using he) hn hsp, hr, ih, ih,
      delete_contract G A he hg hne, Nat.cast_add]

theorem cone_count :
    (mat G ∅).b univ = ((∑ t : E → Bool, if Acyclic G t then 1 else 0 : ℕ) : ℝ) := by
  rw [← count_eq_acyclic, ← ways_count, ← cone_ways, univ_disjSum_univ]

end AO.Cone
