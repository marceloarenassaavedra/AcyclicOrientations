import AO.Delete
import Mathlib.Data.Sym.Sym2

/-!
# Parallel-edge preprocessing and degenerate inputs

A loop forces the count to zero. For each unordered pair of distinct endpoints
we keep one edge, independently of its reference direction. Restriction to
the retained labels is a bijection on acyclic orientations. Isolated vertices
remain in the vertex set and require no special treatment.
-/
noncomputable section
open Classical Finset
namespace AO.Orientation
variable {V E : Type} (G : Graph V E)

def ends (e : E) := s(G.tail e, G.head e)

theorem ranked_read {s : E → Bool} {f : V → ℤ} (h : Increasing G s f) (e : E) :
    s e = decide (f (G.tail e) < f (G.head e)) := by
  have he := h e
  cases k : s e <;> simp [src,dst,k] at he
  · simp [he.le]
  · simp [he]

theorem rank_ne {s : E → Bool} {f : V → ℤ} (h : Increasing G s f) (e : E) :
    f (G.tail e) ≠ f (G.head e) := by
  have he := h e
  cases k : s e <;> simp [src,dst,k] at he
  · exact he.ne'
  · exact he.ne

theorem parallel_sign {s : E → Bool} (h : Ranked G s) {e j : E} (he : ends G e = ends G j) :
    s e = if G.tail e = G.tail j then s j else !s j := by
  obtain ⟨f,hf⟩ := h
  have hn := rank_ne G hf j
  rw [ranked_read G hf e,ranked_read G hf j]
  rcases Sym2.eq_iff.mp he with ⟨a,b⟩|⟨a,b⟩
  · simp only [a,b,if_true]
  · have ne : G.head j ≠ G.tail j := fun h => hn (congrArg f h.symm)
    rcases lt_or_gt_of_ne hn with h|h <;> simp [a,b,ne,h,not_lt_of_gt h,h.le]

theorem simple_bound [Fintype V] [Fintype E] (h : Simple G) :
    Fintype.card E ≤ Fintype.card V ^ 2 := by
  have hi : Function.Injective (fun e => (G.tail e,G.head e)) :=
    fun i j eq => h.2 i j (.inl (Prod.mk.inj eq))
  simpa only [Fintype.card_prod,pow_two] using Fintype.card_le_of_injective _ hi

variable [Fintype E]

def labels : Finset (Sym2 V) := univ.image (ends G)

theorem mem_labels (e : E) : ends G e ∈ labels G := mem_image_of_mem _ (mem_univ _)

def representative (i : ↥(labels G)) : E := (mem_image.mp i.property).choose

theorem rep_spec (i : ↥(labels G)) : ends G (representative G i) = i.val :=
  (mem_image.mp i.property).choose_spec.2

def reduced : Graph V ↥(labels G) := ⟨G.tail ∘ representative G, G.head ∘ representative G⟩

theorem reduced_simple (h : Loopless G) : Simple (reduced G) := by
  refine ⟨fun i => h (representative G i),?_⟩
  intro i j he
  apply Subtype.ext
  rw [←rep_spec G i,←rep_spec G j]
  exact Sym2.eq_iff.mpr he

abbrev RankedObj {D : Type} (H : Graph V D) := {s : D → Bool // Ranked H s}

def reduce_sign (s : RankedObj G) : RankedObj (reduced G) :=
  ⟨s.val ∘ representative G, by
    obtain ⟨f,h⟩ := s.property
    exact ⟨f,fun i => h (representative G i)⟩⟩

theorem reduce_inj : Function.Injective (reduce_sign G) := by
  intro s t he
  apply Subtype.ext
  funext e
  let i : ↥(labels G) := ⟨ends G e,mem_labels G e⟩
  have hr : s.val (representative G i) = t.val (representative G i) :=
    congrFun (congrArg Subtype.val he) i
  have hp : ends G e = ends G (representative G i) := (rep_spec G i).symm
  rw [parallel_sign G s.property hp,parallel_sign G t.property hp,hr]

theorem reduce_surj : Function.Surjective (reduce_sign G) := by
  intro s
  obtain ⟨f,hf⟩ := s.property
  let t (e : E) := decide (f (G.tail e) < f (G.head e))
  have ht : Increasing G t f := by
    intro e
    let i : ↥(labels G) := ⟨ends G e,mem_labels G e⟩
    have hne : f (G.tail e) ≠ f (G.head e) := by
      have h : f (G.tail (representative G i)) ≠ f (G.head (representative G i)) :=
        rank_ne _ hf i
      rcases Sym2.eq_iff.mp (rep_spec G i) with ⟨a,b⟩|⟨a,b⟩
      · rwa [a,b] at h
      · rw [a,b] at h
        exact h.symm
    rcases lt_or_gt_of_ne hne with h|h <;> simp [src,dst,t,h,not_lt_of_gt h,h.le]
  refine ⟨⟨t,f,ht⟩,Subtype.ext ?_⟩
  funext i
  exact (ranked_read _ hf i).symm

theorem ranked_card : Fintype.card (RankedObj G) = count G := by
  exact (Fintype.card_subtype (Ranked G)).trans (card_filter _ _)

theorem count_reduced : count (reduced G) = count G := by
  letI : DecidableEq ↥(labels G) := Classical.typeDecidableEq _
  let f : RankedObj G ≃ RankedObj (reduced G) :=
    Equiv.ofBijective (reduce_sign G) ⟨reduce_inj G,reduce_surj G⟩
  have h : Fintype.card (RankedObj G) = Fintype.card (RankedObj (reduced G)) :=
    Fintype.card_congr f
  exact (ranked_card (reduced G)).symm.trans (h.symm.trans (ranked_card G))

theorem preprocess (h : Loopless G) :
    ∃ q ≤ Fintype.card E, ∃ H : Graph V (Fin q), Simple H ∧ count H = count G := by
  let q := Fintype.card ↥(labels G)
  have hq : q ≤ Fintype.card E := by
    simpa [q,labels] using (card_image_le (f := ends G) (s := univ))
  let j := (Fintype.equivFin ↥(labels G)).symm
  exact ⟨q,hq,reindex (reduced G) j,simple_reindex _ _ (reduced_simple G h),
    (count_reindex _ j).trans (count_reduced G)⟩

theorem count_of_not_loopless (h : ¬Loopless G) : count G = 0 := by
  unfold Loopless at h
  push_neg at h
  obtain ⟨e,h⟩ := h
  exact count_zero_of_loop G e h

theorem count_of_subsingleton [Subsingleton V] (h : Loopless G) : count G = 1 := by
  letI : IsEmpty E := ⟨fun e => h e (Subsingleton.elim _ _)⟩
  exact count_no_edges G

end AO.Orientation
