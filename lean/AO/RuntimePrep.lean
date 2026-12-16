import AO.Simplify
import AO.RuntimeScan

/-! Label preprocessing with fixed lists. The last edge with a given
unordered pair of endpoints survives. Vertex indices are list offsets. -/
open scoped Classical
open Finset AO.Orientation
noncomputable section
namespace AO.Runtime
variable {V E : Type}

def keep (G : Graph V E) : List E → List E
  | [] => []
  | e :: l =>
    let r := keep G l
    if ends G e ∈ r.map (ends G) then r else e :: r

lemma keep_spec (G : Graph V E) (l : List E) :
    (keep G l).length ≤ l.length ∧ ((keep G l).map (ends G)).Nodup ∧
    ∀ e ∈ l, ∃ j ∈ keep G l, ends G j = ends G e := by
  induction l with
  | nil => simp [keep]
  | cons e l ih =>
    obtain ⟨hl,hn,hc⟩ := ih
    rw [keep]
    split
    · next h =>
      refine ⟨hl.trans (Nat.le_succ _),hn,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact List.mem_map.mp h
      · exact hc a ha
    · next h =>
      refine ⟨Nat.succ_le_succ hl,by simp [List.nodup_cons,h,hn],?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨a,by simp,rfl⟩
      obtain ⟨j,hj,he⟩ := hc a ha
      exact ⟨j,List.mem_cons_of_mem _ hj,he⟩

variable [Fintype V] [Fintype E] (o : Order V E) (G : Graph V E)

def q := (keep G o.edges).length
def label (i : Fin (q o G)) := (keep G o.edges).get i

def input : Graph V (Fin (q o G)) := ⟨G.tail ∘ label o G,G.head ∘ label o G⟩

lemma q_le : q o G ≤ Fintype.card E := (keep_spec G o.edges).1.trans o.el.le

lemma label_cover (e : E) : ∃ i, ends G (label o G i) = ends G e := by
  obtain ⟨a,ha,h⟩ := (keep_spec G o.edges).2.2 e (o.ec e)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  exact ⟨i,h⟩

theorem input_simple (h : Loopless G) : Simple (input o G) := by
  refine ⟨fun i => h (label o G i),?_⟩
  intro i j h
  have he : ends G (label o G i) = ends G (label o G j) := Sym2.eq_iff.mpr h
  let k : Fin (q o G) → Fin ((keep G o.edges).map (ends G)).length :=
    Fin.cast (List.length_map _ _).symm
  have h' : ((keep G o.edges).map (ends G)).get (k i) =
      ((keep G o.edges).map (ends G)).get (k j) := by
    simp only [List.get_eq_getElem,List.getElem_map]
    exact he
  have hi : k i = k j := (keep_spec G o.edges).2.1.get_inj_iff.mp h'
  have hv := congrArg Fin.val hi
  exact Fin.ext hv

def restrict (s : RankedObj G) : RankedObj (input o G) :=
  ⟨s.val ∘ label o G, by
    obtain ⟨f,h⟩ := s.property
    exact ⟨f,fun i => h (label o G i)⟩⟩

lemma restrict_bijective : Function.Bijective (restrict o G) := by
  constructor
  · intro s t he
    apply Subtype.ext
    funext e
    obtain ⟨i,hi⟩ := label_cover o G e
    have hz : s.val (label o G i) = t.val (label o G i) :=
      congrFun (congrArg Subtype.val he) i
    rw [parallel_sign G s.property hi.symm,parallel_sign G t.property hi.symm,hz]
  · intro s
    obtain ⟨f,hf⟩ := s.property
    let t (e : E) := decide (f (G.tail e) < f (G.head e))
    have ht : Increasing G t f := by
      intro e
      obtain ⟨i,hi⟩ := label_cover o G e
      have hne : f (G.tail e) ≠ f (G.head e) := by
        have h : f (G.tail (label o G i)) ≠ f (G.head (label o G i)) :=
          rank_ne _ hf i
        rcases Sym2.eq_iff.mp hi with ⟨a,b⟩|⟨a,b⟩
        · rwa [a,b] at h
        · rw [a,b] at h
          exact h.symm
      rcases lt_or_gt_of_ne hne with h|h <;> simp [src,dst,t,h,not_lt_of_gt h,h.le]
    refine ⟨⟨t,f,ht⟩,Subtype.ext ?_⟩
    funext i
    exact (ranked_read _ hf i).symm

theorem input_count : count (input o G) = count G := by
  letI : DecidableEq (Fin (q o G)) := Classical.typeDecidableEq _
  have h : Fintype.card (RankedObj G) = Fintype.card (RankedObj (input o G)) :=
    Fintype.card_congr (Equiv.ofBijective _ (restrict_bijective o G))
  exact (ranked_card (input o G)).symm.trans (h.symm.trans (ranked_card G))

lemma nodup_vertices : o.vertices.Nodup := by
  have h : o.vertices.dedup.toFinset = univ := by
    ext v
    simp [o.vc]
  apply List.dedup_eq_self.mp
  apply (List.dedup_sublist o.vertices).eq_of_length
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),h,card_univ,o.vl]

def vertexEquiv : V ≃ Fin (Fintype.card V) where
  toFun v := ⟨o.vertices.indexOf v, (List.indexOf_lt_length.mpr (o.vc v)).trans_le o.vl.le⟩
  invFun j := o.vertices.get (Fin.cast o.vl.symm j)
  left_inv v := List.indexOf_get (List.indexOf_lt_length.mpr (o.vc v))
  right_inv j := Fin.ext (List.get_indexOf (nodup_vertices o) (Fin.cast o.vl.symm j))

def stageOrder {p : ℕ} (i : Fin p) : Order (Option V) (Option (Fin (p-(i.val+1))) ⊕ V) where
  vertices := none :: o.vertices.map some
  edges := Sum.inl none :: ((List.finRange (p-(i.val+1))).map (fun j => Sum.inl (some j)) ++
    o.vertices.map Sum.inr)
  vc := by rintro (_|v) <;> simp [o.vc]
  ec := by rintro ((_ | a) | v) <;> simp [o.vc]
  vl := by simp [o.vl]
  el := by simp [o.vl]; omega

end AO.Runtime
