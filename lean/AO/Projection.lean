import AO.ContractCone

/-!
# Counting edges under contraction and bounding the number of orientations
-/

noncomputable section
open Classical
namespace AO.Orientation
variable {V E : Type*} (G : Graph V E) {u v : V}

theorem edgeCount_singleton [Fintype E] (h : Loopless G) (x : V) :
    edgeCount G {x} = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun w => h w.val ?_⟩
  exact (Set.mem_singleton_iff.mp w.property.1).trans
    (Set.mem_singleton_iff.mp w.property.2).symm

theorem loopless_ccone (h : Loopless (contract G u v)) :
    Loopless (contract (cone G) (some u) (some v)) := by
  rintro (e|z)
  · change merge (some u) (some v) (some (G.tail e)) ≠
        merge (some u) (some v) (some (G.head e))
    rw [merge_some,merge_some]
    exact fun he => h e (Option.some.inj he)
  · change merge (some u) (some v) none ≠ merge (some u) (some v) (some z)
    rw [merge_none,merge_some]
    exact nofun

theorem cone_projection [Fintype V] [Fintype E] (hne : u ≠ v)
    (S : Set (Option V)) (_hs : some u ∉ S) :
    edgeCount (cone (insertEdge G u v)) (merge (some u) (some v) ⁻¹' S) =
    edgeCount (contract (cone G) (some u) (some v)) S + (if some v ∈ S then 1 else 0) := by
  have huv : merge (some u) (some v) (some u) = some v := by simp [merge]
  have hvv : merge (some u) (some v) (some v) = some v := by simp [merge,hne.symm]
  simp only [edgeCount,Fintype.card_subtype,Finset.card_filter,
    Fintype.sum_sum_type,Fintype.sum_option]
  rw [add_assoc,add_comm]
  congr 1
  · apply if_congr _ rfl rfl
    change (merge (some u) (some v) (some u) ∈ S ∧
        merge (some u) (some v) (some v) ∈ S) ↔ _
    simp only [huv,hvv,and_self]

theorem cone_pair [Fintype V] [Fintype E] (hne : u ≠ v) (hc : Loopless (contract G u v)) :
    edgeCount (cone (insertEdge G u v)) {some u,some v} = 1 := by
  have h : merge (some u) (some v) ⁻¹' ({some v} : Set (Option V)) = {some u,some v} := by
    ext z
    by_cases hz : z = some u <;> simp [merge,hz]
  rw [← h,cone_projection G hne _ (by simp [hne]),
      edgeCount_singleton _ (loopless_ccone G hc)]
  simp

/-- Rank each vertex by the number of strict predecessors. -/
theorem rank_fin [Fintype V] {s : E → Bool} (hs : Ranked G s) :
    ∃ f : V → Fin (Fintype.card V), ∀ e, f (src G s e) < f (dst G s e) := by
  have h := (ranked_iff_acyclic G s).mp hs
  let S (v : V) := Finset.univ.filter fun u => Relation.TransGen (Arc G s) u v
  have mem (a b : V) : a ∈ S b ↔ Relation.TransGen (Arc G s) a b := by simp [S]
  have card (v : V) : (S v).card < Fintype.card V := by
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    exact ⟨Finset.subset_univ _,fun hc => h v ((mem _ _).mp (hc (Finset.mem_univ v)))⟩
  refine ⟨fun v => ⟨(S v).card,card v⟩,fun e => ?_⟩
  have he : Arc G s (src G s e) (dst G s e) := ⟨e,rfl,rfl⟩
  change (S (src G s e)).card < (S (dst G s e)).card
  apply Finset.card_lt_card
  exact ⟨fun _ hu => (mem _ _).mpr (.tail ((mem _ _).mp hu) he),
    fun hle => h _ ((mem _ _).mp (hle ((mem _ _).mpr (.single he))))⟩

theorem count_bound [Fintype V] [Fintype E] :
    count G ≤ Fintype.card V ^ Fintype.card V := by
  have eq : count G = Fintype.card {s // Ranked G s} := by
    rw [Fintype.card_subtype,Finset.card_filter]
    rfl
  let code (s : {s // Ranked G s}) := (rank_fin G s.property).choose
  have key (s : {s // Ranked G s}) (e : E) :
      s.val e = true ↔ code s (G.tail e) < code s (G.head e) := by
    have h : code s (src G s.val e) < code s (dst G s.val e) :=
      (rank_fin G s.property).choose_spec e
    cases hb : s.val e with
    | true => simpa [src,dst,hb] using h
    | false =>
      simp [src,dst,hb] at h
      simp [not_lt.mpr h.le]
  have hinj : Function.Injective code := by
    intro s t h
    apply Subtype.ext
    funext e
    apply Bool.eq_iff_iff.mpr
    rw [key,key,h]
  rw [eq,← Fintype.card_fin (Fintype.card V)]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code hinj

end AO.Orientation
