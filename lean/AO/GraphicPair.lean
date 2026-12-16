import AO.GraphicIncidence

/-! The two consecutive missing flats are precisely the incident
point-line pairs in the corresponding rank-three interval. -/
noncomputable section
namespace AO.Flats.Graphic
open Classical Finset AO.Orientation
variable {V E : Type} [Fintype E] {G : Graph V E} {n : ℕ}
  (z : Flag G n) (i j : Fin (n-1)) (hg : Loopless G) (hi : j.val = i.val+1)

abbrev Arc (hg : Loopless G) := {p : X z i j × Y z i j // (inc z i j hg).N p.1 p.2 = 1}

include hi in
theorem low_eq (w : pair z i j) : low w.val i = low z i :=
  w.property _ (by simp [left]) (by simp [left]; omega)

include hi in
theorem high_eq (w : pair z i j) : high w.val j = high z j :=
  w.property _ (by simp [right]; omega) (by simp [right])

def point (hi : j.val = i.val+1) (w : pair z i j) : X z i j :=
  ⟨mid w.val i,by rw [← low_eq z i j hi w]; exact low_mid _ _,
   by rw [← high_eq z i j hi w]; exact (mid_mid _ _ _ hi).sub.trans (mid_high _ _).sub⟩

def line (hi : j.val = i.val+1) (w : pair z i j) : Y z i j :=
  ⟨mid w.val j,by rw [← low_eq z i j hi w]; exact ⟨_,low_mid _ _,mid_mid _ _ _ hi⟩,
   by rw [← high_eq z i j hi w]; exact (mid_high _ _).sub⟩

def arc (hg : Loopless G) (hi : j.val = i.val+1) (w : pair z i j) : Arc z i j hg :=
  ⟨⟨point z i j hi w,line z i j hi w⟩,
    (incident _ _ _ _ _ _).mpr (mid_mid _ _ _ hi).sub⟩

include hg hi in
lemma arc_inj : Function.Injective (arc z i j hg hi) := by
  intro x y he
  have hx : mid x.val i = mid y.val i :=
    congrArg (fun p : Arc z i j hg => p.val.1.val) he
  have hy : mid x.val j = mid y.val j :=
    congrArg (fun p : Arc z i j hg => p.val.2.val) he
  apply Subtype.ext
  apply Subtype.ext
  funext k
  by_cases hk : k.val = i.val+1
  · rw [show k = (left i).succ from Fin.ext hk]
    exact hx
  by_cases hk' : k.val = j.val+1
  · rw [show k = (left j).succ from Fin.ext hk']
    exact hy
  exact (x.property k hk hk').trans (y.property k hk hk').symm

def replace (x : X z i j) (y : Y z i j) (k : Fin (n+1)) :=
  if k.val = i.val+1 then x.val else if k.val = j.val+1 then y.val else z.val k

include hg hi in
lemma replace_valid (x : X z i j) (y : Y z i j) (h : x.val ⊆ y.val) :
    Valid G (replace z i j x y) := by
  have hm : Step G x.val y.val := y.property.1.incident (low_closed z i hg) x.property.1 h
  refine ⟨by simp [replace,z.property.1],?_,?_⟩
  · rw [replace,if_neg (by simp; omega),if_neg (by simp; omega),z.property.2.1]
  intro k
  change Step G (replace z i j x y k.castSucc) (replace z i j x y k.succ)
  by_cases hk : k.val = i.val
  · have he : k = left i := Fin.ext hk
    rw [he]
    have hij : i.val ≠ j.val := by omega
    simpa [replace,left,low,hij,show i.val ≠ j.val+1 by omega] using x.property.1
  by_cases hk' : k.val = j.val
  · have he : k = left j := Fin.ext hk'
    rw [he]
    have hji : j.val ≠ i.val := by omega
    simpa [replace,left,hji,hi] using hm
  by_cases hk'' : k.val = j.val+1
  · have he : k = right j := Fin.ext hk''
    rw [he]
    have hji : j.val ≠ i.val := by omega
    simpa [replace,right,hji,show j.val+1 ≠ i.val by omega,high] using upper z i j hg hi y
  have h1 : k.val ≠ i.val+1 := by omega
  simp only [replace,show k.castSucc.val = k.val by rfl,Fin.val_succ,if_neg h1,if_neg hk'',Nat.succ.injEq,
    if_neg hk,if_neg hk']
  exact z.property.2.2 k

include hg hi in
lemma arc_surj : Function.Surjective (arc z i j hg hi) := by
  rintro ⟨⟨x,y⟩,h⟩
  have hv := replace_valid z i j hg hi x y ((incident _ _ _ _ _ _).mp h)
  let w : pair z i j := ⟨⟨replace z i j x y,hv⟩,by
    intro k hki hkj
    simp [replace,hki,hkj]⟩
  refine ⟨w,Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
  · change replace z i j x y (left i).succ = x.val
    simp [replace,left]
  · change replace z i j x y (left j).succ = y.val
    simp [replace,left,show j.val ≠ i.val by omega]

def bij (hg : Loopless G) (hi : j.val = i.val+1) : pair z i j ≃ Arc z i j hg :=
  Equiv.ofBijective _ ⟨arc_inj z i j hg hi,arc_surj z i j hg hi⟩

include hg hi in
lemma bij_first (w : pair z i j) : (bij z i j hg hi w).val.1.val = mid w.val i := rfl
include hg hi in
lemma bij_second (w : pair z i j) : (bij z i j hg hi w).val.2.val = mid w.val j := rfl

include hg hi in
lemma bij_obs_first (x y : pair z i j) :
    obs i x.val = obs i y.val ↔ (bij z i j hg hi x).val.2 = (bij z i j hg hi y).val.2 := by
  rw [obs_first z i j (show i ≠ j by intro e; subst j; omega), Subtype.ext_iff]
  rfl

include hg hi in
lemma bij_obs_second (x y : pair z i j) :
    obs j x.val = obs j y.val ↔ (bij z i j hg hi x).val.1 = (bij z i j hg hi y).val.1 := by
  rw [obs_second z i j (show i ≠ j by intro e; subst j; omega), Subtype.ext_iff]
  rfl

include hi in
lemma X_nonempty : Nonempty (X z i j) := ⟨point z i j hi (center z i j)⟩
include hi in
lemma Y_nonempty : Nonempty (Y z i j) := ⟨line z i j hi (center z i j)⟩

end AO.Flats.Graphic
