import AO.GraphicBasic
import AO.LayerCut

/-! Exchange for graphical closures, including arbitrary parallel classes.
An atom of a three-step interval can start a full chain in that interval. -/
namespace AO.Flats.Graphic
noncomputable section
open Classical Finset AO.Orientation AO.Analysis
variable {V E : Type} [Fintype E] {G : Graph V E}
  {A B C D U W : Finset E} {e f : E}

theorem exchange (he : e ∉ close G A) (h : e ∈ close G (insert f A)) :
    f ∈ close G (insert e A) := by
  have aux {x y} (p : Reach G A x y) := reach_mono G (subset_insert e A) p
  have edge : Reach G (insert e A) (G.tail e) (G.head e) :=
    .single ⟨e,mem_insert_self _ _,Or.inl ⟨rfl,rfl⟩⟩
  apply (mem_close G _ _).mpr
  rcases reach_insert G ((mem_close G _ _).mp h) with p|⟨p,q⟩|⟨p,q⟩
  · exact (he ((mem_close G _ _).mpr p)).elim
  · exact ((reach_symm G (aux p)).trans edge).trans (reach_symm G (aux q))
  · exact ((aux q).trans (reach_symm G edge)).trans (aux p)

lemma close_insert_sub (hc : close G B = B) (ha : A ⊆ B) (he : e ∈ B) :
    close G (insert e A) ⊆ B := (close_mono G (insert_subset he ha)).trans hc.le

theorem Step.closed (h : Step G A B) : close G B = B := by
  obtain ⟨e,_,rfl⟩ := h
  exact close_idem G _

theorem Step.lt (h : Step G A B) : A ⊂ B := by
  obtain ⟨e,he,rfl⟩ := h
  exact ⟨(subset_insert e _).trans (subset_close G _),
    fun h => he (h (subset_close G _ (mem_insert_self _ _)))⟩

theorem Step.sub (h : Step G A B) : A ⊆ B := h.lt.1

theorem Step.gen (h : Step G A B) (ha : close G A = A) (he : e ∉ A) (hb : e ∈ B) :
    B = close G (insert e A) := by
  refine Finset.Subset.antisymm ?_ (close_insert_sub h.closed h.sub hb)
  obtain ⟨f,_,rfl⟩ := h
  exact close_insert_sub (close_idem G _) ((subset_insert e _).trans (subset_close G _))
    (exchange (by rwa [ha]) hb)

theorem Step.eq_of_sub (h : Step G A B) (ha : close G A = A) (h' : Step G A C)
    (hs : B ⊆ C) : B = C := by
  obtain ⟨e,he,rfl⟩ := h
  exact (h'.gen ha he (hs (subset_close G _ (mem_insert_self _ _)))).symm

theorem Step.cover (h : Step G A B) (ha : close G A = A) (hc : close G C = C)
    (hs : A ⊂ C) (hs' : C ⊆ B) : C = B := by
  obtain ⟨e,he,he'⟩ := Finset.exists_of_ssubset hs
  refine Finset.Subset.antisymm hs' ?_
  rw [h.gen ha he' (hs' he)]
  exact close_insert_sub hc hs.1 he

theorem Step.diamond (h : Step G A B) (h' : Step G B C)
    (ha : close G A = A) (hu : Step G A U) (hs : U ⊆ C) : Step G U C := by
  by_cases hbu : B ⊆ U
  · rw [← h.eq_of_sub ha hu hbu]; exact h'
  have hub : ¬U ⊆ B := by
    intro hsub
    exact hbu (hu.eq_of_sub ha h hsub).ge
  obtain ⟨e,he,he'⟩ := Finset.not_subset.mp hbu
  obtain ⟨f,hf,hf'⟩ := Finset.not_subset.mp hub
  refine ⟨e,he',Finset.Subset.antisymm ?_ (close_insert_sub h'.closed hs (h'.sub he))⟩
  have hB : B ⊆ close G (insert e U) := by
    rw [h.gen ha (fun t => he' (hu.sub t)) he]
    exact close_mono G (insert_subset_insert _ hu.sub)
  rw [h'.gen h.closed hf' (hs hf)]
  exact close_insert_sub (close_idem G _) hB (subset_close G _ (mem_insert_of_mem hf))

theorem Step.triple (h : Step G A B) (h' : Step G B C) (h'' : Step G C D)
    (ha : close G A = A) (hu : Step G A U) (hs : U ⊆ D) : Two G U D := by
  by_cases huc : U ⊆ C
  · exact ⟨C,h.diamond h' ha hu huc,h''⟩
  obtain ⟨f,hf,hf'⟩ := Finset.not_subset.mp huc
  let W := close G (insert f B)
  have hw : Step G B W := ⟨f,fun t => hf' (h'.sub t),rfl⟩
  have huw : U ⊆ W := by
    rw [hu.gen ha (fun t => hf' (h'.sub (h.sub t))) hf]
    exact close_mono G (insert_subset_insert _ h.sub)
  have hwd : W ⊆ D := close_insert_sub h''.closed (h'.sub.trans h''.sub) (hs hf)
  exact ⟨W,h.diamond hw ha hu huw,h'.diamond h'' h.closed hw hwd⟩

theorem Two.incident (h : Two G A C) (ha : close G A = A)
    (hu : Step G A U) (hs : U ⊆ C) : Step G U C := by
  obtain ⟨_,h1,h2⟩ := h
  exact h1.diamond h2 ha hu hs

theorem Two.closed (h : Two G A C) : close G C = C := by
  obtain ⟨_,_,hn⟩ := h
  exact hn.closed

theorem Two.sub (h : Two G A C) : A ⊆ C := by
  obtain ⟨_,h1,h2⟩ := h
  exact h1.sub.trans h2.sub

theorem line_exists_unique (ha : close G A = A) (hd : close G D = D)
    (hb : Step G A B) (hc : Step G A C) (hbd : B ⊆ D) (hcd : C ⊆ D) (hne : B ≠ C) :
    ∃! W : Finset E, Two G A W ∧ W ⊆ D ∧ B ⊆ W ∧ C ⊆ W := by
  have hcb : ¬C ⊆ B := fun h => hne (hc.eq_of_sub ha hb h).symm
  obtain ⟨e,he,he'⟩ := Finset.not_subset.mp hcb
  let W := close G (insert e B)
  have hw : Step G B W := ⟨e,he',rfl⟩
  have hcw : C ⊆ W := by
    rw [hc.gen ha (fun t => he' (hb.sub t)) he]
    exact close_mono G (insert_subset_insert _ hb.sub)
  refine ⟨W,⟨⟨B,hb,hw⟩,close_insert_sub hd hbd (hcd he),hw.sub,hcw⟩,?_⟩
  rintro T ⟨ht,_,hbt,hct⟩
  exact (ht.incident ha hb hbt).gen hb.closed he' (hct he)

end
end AO.Flats.Graphic
