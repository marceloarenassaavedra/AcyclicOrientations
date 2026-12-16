import AO.LayerMix

/-!
# Closed chains in disjoint induced subgraphs

`Runs` records increments from the final step back to the first. It is
equivalent to repeatedly adjoining one new edge and closing, starting at ∅.
-/
namespace AO.Flats
noncomputable section
open Classical Relation Finset AO.Orientation

variable {V E : Type} [Fintype E] (G : Graph V E) {S T : Set V} {A B : Finset E}

def edges (S : Set V) : Finset E := univ.filter (Inside G S)

@[simp] theorem mem_edges {e : E} : e ∈ edges G S ↔ Inside G S e := by simp [edges]

theorem size_edges (S : Set V) : (edges G S).card = edgeCount G S := by
  rw [edges,edgeCount,Fintype.card_subtype]

def crossing (S T : Set V) : Finset E :=
  edges G S \ (edges G (S \ T) ∪ edges G T)

theorem size_crossing (S T : Set V) : (crossing G S T).card = crossCount G S T := by
  rw [crossing,crossCount,Fintype.card_subtype]
  congr 1
  ext e
  simp only [mem_sdiff, mem_union, mem_filter, mem_univ, true_and,mem_edges]
  tauto

theorem edges_mono (h : S ⊆ T) : edges G S ⊆ edges G T := by
  intro e he
  obtain ⟨ha,hb⟩ := (mem_edges G).mp he
  exact (mem_edges G).mpr ⟨h ha,h hb⟩

theorem link_inside (ha : A ⊆ edges G S) {x y : V} (h : Link G A x y) : x ∈ S ∧ y ∈ S := by
  obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact (mem_edges G).mp (ha he)
  · exact ((mem_edges G).mp (ha he)).symm

abbrev Reach (A : Finset E) := ReflTransGen (Link G A)

omit [Fintype E] in
theorem reach_symm {x y : V} (h : Reach G A x y) : Reach G A y x := by
  refine ReflTransGen.symmetric ?_ h
  rintro _ _ ⟨e,he,hh⟩
  exact ⟨e,he,hh.symm⟩

omit [Fintype E] in
theorem reach_mono (ha : A ⊆ B) {x y} (h : Reach G A x y) : Reach G B x y := by
  refine ReflTransGen.mono ?_ h
  rintro _ _ ⟨e,he,hh⟩
  exact ⟨e,ha he,hh⟩

theorem reach_inside (ha : A ⊆ edges G S) {x y : V} (hx : x ∈ S)
    (h : Reach G A x y) : y ∈ S := by
  rcases h.cases_tail with rfl|⟨_,_,hp⟩
  · exact hx
  · exact (link_inside G ha hp).2

theorem close_subset (hg : Loopless G) (ha : A ⊆ edges G S) : close G A ⊆ edges G S := by
  intro e he
  have h := (mem_close G _ e).mp he
  rcases h.cases_head with eq | ⟨_,hl,hr⟩
  · exact (hg e eq).elim
  obtain ⟨hx,hy⟩ := link_inside G ha hl
  exact (mem_edges G).mpr ⟨hx,reach_inside G ha hy hr⟩

theorem reach_split (hd : Disjoint S T) (ha : A ⊆ edges G S) (hb : B ⊆ edges G T)
    {x y} (hx : x ∈ S) (h : Reach G (A ∪ B) x y) : Reach G A x y := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih =>
    obtain ⟨e,he,hes⟩ := hl
    rcases mem_union.mp he with he|he
    · exact ih.tail ⟨e,he,hes⟩
    · exact (Set.disjoint_left.mp hd (reach_inside G ha hx ih)
        (link_inside G hb ⟨e,he,hes⟩).1).elim

theorem close_union (hd : Disjoint S T) (ha : A ⊆ edges G S) (hb : B ⊆ edges G T) :
    close G (A ∪ B) = close G A ∪ close G B := by
  refine Finset.Subset.antisymm ?_ (union_subset (close_mono G subset_union_left)
    (close_mono G subset_union_right))
  intro e he
  have h := (mem_close G _ e).mp he
  rcases h.cases_head with eq | ⟨_,⟨f,hf,hf'⟩,_⟩
  · exact mem_union_left _ ((mem_close G _ _).mpr (eq ▸ ReflTransGen.refl))
  rcases mem_union.mp hf with hf|hf
  · exact mem_union_left _ ((mem_close G _ _).mpr (reach_split G hd ha hb
      (link_inside G ha ⟨f,hf,hf'⟩).1 h))
  · rw [union_comm] at h
    exact mem_union_right _ ((mem_close G _ _).mpr (reach_split G hd.symm hb ha
      (link_inside G hb ⟨f,hf,hf'⟩).1 h))

theorem no_overlap (hd : Disjoint S T) (ha : A ⊆ edges G S) (hb : B ⊆ edges G T)
    {e} (hea : e ∈ A) (heb : e ∈ B) : False :=
  Set.disjoint_left.mp hd ((mem_edges G).mp (ha hea)).1 ((mem_edges G).mp (hb heb)).1

def total : List (Finset E) → Finset E
  | [] => ∅
  | a::l => a ∪ total l

def Runs : List (Finset E) → Prop
  | [] => True
  | a::l => Runs l ∧ ∃ e ∉ total l, a = close G (insert e (total l)) \ total l

variable {x y z : List (Finset E)} {a : Finset E}

theorem run_total {e : E} (he : a = close G (insert e (total x)) \ total x) :
    total (a::x) = close G (insert e (total x)) := by
  rw [total,he,sdiff_union_of_subset]
  exact Finset.Subset.trans (subset_insert _ _) (subset_close G _)

theorem run_closed (hg : Loopless G) (h : Runs G x) : close G (total x) = total x := by
  cases x with
  | nil => exact close_empty G hg
  | cons a x =>
    rw [Runs] at h
    obtain ⟨_,_,_,he⟩ := h
    rw [run_total G he, close_idem]

theorem run_mem (h : Runs G x) (ha : a ∈ x) : a.Nonempty ∧ a ⊆ total x := by
  induction x with
  | nil => simp at ha
  | cons b x ih =>
    rw [Runs] at h
    rw [total]
    obtain ⟨hr,e,he,hb⟩ := h
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨⟨e,hb.symm ▸ mem_sdiff.mpr ⟨subset_close G _ (mem_insert_self _ _),he⟩⟩,
        subset_union_left⟩
    · exact ⟨(ih hr ha).1,(ih hr ha).2.trans subset_union_right⟩

theorem increment (hg : Loopless G) (hd : Disjoint S T) {e : E}
    (ha : insert e A ⊆ edges G S) (hb : B ⊆ edges G T) (hc : close G B = B) :
    close G (insert e (A ∪ B)) \ (A ∪ B) = close G (insert e A) \ A := by
  rw [← insert_union, close_union G hd ha hb, hc]
  ext i
  simp only [mem_sdiff, mem_union]
  have hn := no_overlap G hd (close_subset G hg ha) hb (e := i)
  tauto

theorem add_layer (hg : Loopless G) (hd : Disjoint S T)
    (hx : Runs G (a::x)) (hy : Runs G y) (hz : Runs G z)
    (sx : total (a::x) ⊆ edges G S) (sy : total y ⊆ edges G T)
    (he : total z = total x ∪ total y) :
    Runs G (a::z) ∧ total (a::z) = total (a::x) ∪ total y := by
  rw [Runs] at hx
  obtain ⟨_,e,ne,h⟩ := hx
  have ha : insert e (total x) ⊆ edges G S := (subset_close G _).trans
    ((run_total G h) ▸ sx)
  rw [Runs,total,total,he,union_assoc]
  refine ⟨⟨hz,e,fun hm => ?_,?_⟩,rfl⟩
  · rcases mem_union.mp hm with hm|hm
    · exact ne hm
    · exact no_overlap G hd ha sy (mem_insert_self _ _) hm
  · rw [increment G hg hd ha sy (run_closed G hg hy), h]

theorem run_mix (hg : Loopless G) (hd : Disjoint S T)
    (hx : Runs G x) (hy : Runs G y) (sx : total x ⊆ edges G S) (sy : total y ⊆ edges G T)
    (h : z ∈ mix x y) : Runs G z ∧ total z = total x ∪ total y := by
  induction x generalizing y z with
  | nil =>
    simp [mix] at h
    simp [h,hy,total]
  | cons a x ih =>
    induction y generalizing z with
    | nil =>
      simp [mix] at h
      simpa only [h,show total ([] : List (Finset E)) = ∅ from rfl,union_empty,and_true] using hx
    | cons b y jh =>
      rw [mix,List.mem_append,List.mem_map,List.mem_map] at h
      rcases h with ⟨w,hw,rfl⟩|⟨w,hw,rfl⟩
      · have hi := ih (show Runs G x from (show Runs G x ∧ _ by rwa [Runs] at hx).1)
          hy (subset_union_right.trans sx) sy hw
        exact add_layer G hg hd hx hy hi.1 sx sy hi.2
      · have hi := jh (show Runs G y from (show Runs G y ∧ _ by rwa [Runs] at hy).1)
          (subset_union_right.trans sy) hw
        rw [union_comm]
        exact add_layer G hg hd.symm hy hx hi.1 sy sx (hi.2.trans (union_comm _ _))

theorem separate_left (hg : Loopless G) (hd : Disjoint S T) {e : E}
    (hx : Runs G x) (hy : Runs G y) (sx : total x ⊆ edges G S)
    (sy : total y ⊆ edges G T) (h : total z = total x ∪ total y)
    (he : e ∉ total z) (ha : a = close G (insert e (total z)) \ total z)
    (hes : e ∈ edges G S) :
    Runs G (a::x) ∧ total (a::x) ⊆ edges G S ∧ total (a::z) = total (a::x) ∪ total y := by
  rw [h,increment G hg hd (insert_subset hes sx) sy (run_closed G hg hy)] at ha
  rw [Runs]
  refine ⟨⟨hx,e,?_,ha⟩,?_,?_⟩
  · rw [h] at he
    exact fun hm => he (mem_union_left _ hm)
  · rw [run_total G ha]
    exact close_subset G hg (insert_subset hes sx)
  · rw [total,total,h,union_assoc]

theorem run_separate (hg : Loopless G) (hd : Disjoint S T) (hz : Runs G z)
    (hs : total z ⊆ edges G S ∪ edges G T) :
    ∃ x y, Runs G x ∧ Runs G y ∧ total x ⊆ edges G S ∧ total y ⊆ edges G T ∧
      total z = total x ∪ total y ∧ z ∈ mix x y := by
  induction z with
  | nil => exact ⟨[],[],by simp [Runs,total,mix]⟩
  | cons a z ih =>
    rw [Runs] at hz
    obtain ⟨hr,e,he,ha⟩ := hz
    obtain ⟨x,y,hx,hy,sx,sy,h,m⟩ := ih hr (subset_union_right.trans hs)
    have he' : e ∈ total (a::z) := by
      rw [run_total G ha]
      exact subset_close G _ (mem_insert_self _ _)
    rcases mem_union.mp (hs he') with es|et
    · obtain ⟨r,s,q⟩ := separate_left G hg hd hx hy sx sy h he ha es
      exact ⟨a::x,y,r,hy,s,sy,q,mix_left a m⟩
    · obtain ⟨r,s,q⟩ := separate_left G hg hd.symm hy hx sy sx (h.trans (union_comm _ _)) he ha et
      exact ⟨x,a::y,hx,r,sx,s,q.trans (union_comm _ _),mix_right a m⟩

theorem separate_exact (hg : Loopless G) (hd : Disjoint S T) (hz : Runs G z)
    (hs : total z = edges G S ∪ edges G T) :
    ∃ x y, Runs G x ∧ Runs G y ∧ total x = edges G S ∧ total y = edges G T ∧ z ∈ mix x y := by
  obtain ⟨x,y,hx,hy,sx,sy,h,m⟩ := run_separate G hg hd hz (by rw [hs])
  rw [hs] at h
  refine ⟨x,y,hx,hy,Finset.Subset.antisymm sx ?_,Finset.Subset.antisymm sy ?_,m⟩
  · intro e he
    have h' := mem_union.mp (h ▸ mem_union_left (edges G T) he : e ∈ total x ∪ total y)
    exact h'.resolve_right (no_overlap G hd (Finset.Subset.refl _) sy he)
  · intro e he
    have h' := mem_union.mp (h ▸ mem_union_right (edges G S) he : e ∈ total x ∪ total y)
    exact h'.resolve_left (no_overlap G hd.symm (Finset.Subset.refl _) sx he)

end
end AO.Flats
