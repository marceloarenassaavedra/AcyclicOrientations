import AO.GraphicExchange

/-! Graphical rank-three intervals yield weighted linear spaces:
each pair of distinct atoms defines one line. The atom sizes in this
representation are their actual edge multiplicities. -/
namespace AO.Flats.Graphic
noncomputable section
open Classical Finset AO.Orientation AO.Analysis
variable {V E : Type} [Fintype E] {G : Graph V E} {n : ℕ}
  (z : Flag G n) (i j : Fin (n-1))

lemma low_closed (hg : Loopless G) : close G (low z i) = low z i :=
  flat_closed hg z _
lemma high_closed : close G (high z j) = high z j := (mid_high z j).closed

lemma mid_mid (hi : j.val = i.val + 1) : Step G (mid z i) (mid z j) := by
  rw [mid_low z i j hi]
  exact low_mid z j

lemma through (hg : Loopless G) (x t : X z i j) (hne : x ≠ t) :
    ∃! y : Y z i j, x.val ⊆ y.val ∧ t.val ⊆ y.val := by
  obtain ⟨W,⟨hW,hWD,hx,ht⟩,h⟩ := line_exists_unique (low_closed z i hg) (high_closed z j)
    x.property.1 t.property.1 x.property.2 t.property.2 (fun he => hne (Subtype.ext he))
  exact ⟨⟨W,hW,hWD⟩,⟨hx,ht⟩,fun y hy =>
    Subtype.ext (h _ ⟨y.property.1,y.property.2,hy⟩)⟩

def inc (hg : Loopless G) : Incidence (X z i j) (Y z i j) where
  N x y := if x.val ⊆ y.val then 1 else 0
  binary x y := by by_cases h : x.val ⊆ y.val <;> simp [h]
  pair x t hne := by
    obtain ⟨y,⟨hx,ht⟩,h⟩ := through z i j hg x t hne
    rw [Finset.sum_eq_single_of_mem y (mem_univ _)]
    · simp [hx,ht]
    · intro w _ hw
      by_cases ha : x.val ⊆ w.val
      · have hb : ¬t.val ⊆ w.val := fun h' => hw (h _ ⟨ha,h'⟩)
        simp [hb]
      · simp [ha]

lemma incident (hg : Loopless G) (x : X z i j) (y : Y z i j) :
    (inc z i j hg).N x y = 1 ↔ x.val ⊆ y.val := by simp [inc]

lemma atom_sum (hg : Loopless G) (T : Finset E) (ht : close G T = T)
    (hA : low z i ⊆ T) (hD : T ⊆ high z j) :
    (∑ x : X z i j, if x.val ⊆ T then a z i j x else 0) =
      ((T \ low z i).card : ℝ) := by
  let A := low z i
  have repr (x : X z i j) :
      (if x.val ⊆ T then a z i j x else 0) =
      ∑ e ∈ T \ A, if e ∈ x.val then (1:ℝ) else 0 := by
    by_cases hs : x.val ⊆ T
    · have he : (T \ A).filter (fun e => e ∈ x.val) = x.val \ A := by
        ext e
        simp only [mem_filter,mem_sdiff]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
      rw [if_pos hs,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]
      rfl
    · rw [if_neg hs]
      symm
      apply Finset.sum_eq_zero
      intro e he
      obtain ⟨het,hea⟩ := mem_sdiff.mp he
      apply if_neg
      intro hex
      apply hs
      rw [x.property.1.gen (low_closed z i hg) hea hex]
      exact close_insert_sub ht hA het
  simp_rw [repr]
  rw [Finset.sum_comm]
  have unique (e) (he : e ∈ T \ A) :
      (∑ x : X z i j, if e ∈ x.val then (1:ℝ) else 0) = 1 := by
    obtain ⟨het,hea⟩ := mem_sdiff.mp he
    let x : X z i j := ⟨close G (insert e A),⟨e,hea,rfl⟩,(close_insert_sub ht hA het).trans hD⟩
    rw [Finset.sum_eq_single_of_mem x (mem_univ _)]
    · exact if_pos (subset_close G _ (mem_insert_self _ _))
    · intro y _ hy
      exact if_neg (fun hey => hy (Subtype.ext (y.property.1.gen (low_closed z i hg) hea hey)))
  rw [Finset.sum_congr rfl unique,sum_const,nsmul_eq_mul,mul_one]

lemma sum_a (hg : Loopless G) (hi : j.val = i.val + 1) :
    ∑ x, a z i j x = c z i j := by
  have hA := (low_mid z i).sub.trans ((mid_mid z i j hi).sub.trans (mid_high z j).sub)
  have ht := atom_sum z i j hg _ (high_closed z j) hA (Finset.Subset.refl _)
  refine Eq.trans ?_ ht
  exact Finset.sum_congr rfl (fun x _ => (if_pos x.property.2).symm)

lemma onLine (hg : Loopless G) (y : Y z i j) :
    (inc z i j hg).onLine (a z i j) y = b z i j y := by
  simp only [Incidence.onLine,inc,ite_mul,one_mul,zero_mul]
  exact atom_sum z i j hg _ y.property.1.closed y.property.1.sub y.property.2

lemma upper (hg : Loopless G) (hi : j.val = i.val + 1) (y : Y z i j) :
    Step G y.val (high z j) := by
  obtain ⟨B,hb,hc⟩ := y.property.1
  have aux := (low_mid z i).triple (mid_mid z i j hi) (mid_high z j)
    (low_closed z i hg) hb (hc.sub.trans y.property.2)
  exact aux.incident hb.closed hc y.property.2

omit [Fintype E] in
lemma wt_lt {A B C : Finset E} (h : A ⊆ B) (h' : B ⊂ C) :
    ((B \ A).card : ℝ) < (C \ A).card := by
  have hb := card_sdiff_add_card_eq_card h
  have hc := card_sdiff_add_card_eq_card (h.trans h'.1)
  have hlt := card_lt_card h'
  exact_mod_cast (show (B \ A).card < (C \ A).card by omega)

lemma a_pos (x : X z i j) : 0 < a z i j x := by
  have h := wt_lt (Finset.Subset.refl _) x.property.1.lt
  simpa [a] using h

theorem weights (hg : Loopless G) (hi : j.val = i.val + 1) :
    (inc z i j hg).Weights (a z i j) := by
  refine ⟨a_pos z i j,?_,?_,?_,?_⟩
  · intro x
    rw [sum_a z i j hg hi]
    obtain ⟨C,hC,hD⟩ := (low_mid z i).triple (mid_mid z i j hi) (mid_high z j)
      (low_closed z i hg) x.property.1 x.property.2
    exact (wt_lt x.property.1.sub hC.lt).trans
      (wt_lt (x.property.1.sub.trans hC.sub) hD.lt)
  · intro x y hxy
    rw [onLine]
    exact wt_lt x.property.1.sub
      (y.property.1.incident (low_closed z i hg) x.property.1 ((incident _ _ _ _ _ _).mp hxy)).lt
  · intro y
    rw [onLine,sum_a z i j hg hi]
    exact wt_lt y.property.1.sub (upper z i j hg hi y).lt
  · let x : X z i j := ⟨_,low_mid z i, (mid_mid z i j hi).sub.trans (mid_high z j).sub⟩
    exact Finset.sum_pos (fun y _ => a_pos _ _ _ y) ⟨x,mem_univ _⟩

end
end AO.Flats.Graphic
