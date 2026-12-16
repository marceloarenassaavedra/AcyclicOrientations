import AO.LayerCut

/-! The recursive enumeration of labelled layers projects to the
profile list in AO.Partition, in exactly the same order. -/
namespace AO.Flats
noncomputable section
open Classical Relation Finset AO.Orientation AO.Profiles
variable {V E : Type} [Fintype E] (G : Graph V E)
variable {S W : Set V} {u : V}

abbrev Layers (E : Type) := List (List (Finset E))
def Catalog (S : Set V) (X : Layers E) := X.Nodup ∧ ∀ x, x ∈ X ↔ Full G S x

def Sizes (X : Layers E) := X.map (List.map Finset.card)

def block (S W : Set V) (X Y : Layers E) : Layers E :=
  if crossCount G S W = 0 then [] else (weave X Y).map (crossing G S W :: ·)

variable {X Y : Layers E}

theorem sizes_block (S W : Set V) (X Y : Layers E) :
    Sizes (block G S W X Y) = lastStep (crossCount G S W) (Sizes X) (Sizes Y) := by
  rw [block,lastStep]
  split
  · rfl
  unfold Sizes
  rw [← weave_map]
  simp [Function.comp_def,size_crossing]

theorem in_block {z} :
    z ∈ block G S W X Y ↔ (crossing G S W).Nonempty ∧
      ∃ x ∈ X, ∃ y ∈ Y, ∃ t ∈ mix x y, z = crossing G S W :: t := by
  rw [block,← Finset.card_pos,size_crossing]
  split
  · next h => simp [h]
  next h =>
    rw [List.mem_map]
    refine ⟨?_,?_⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp ht
      obtain ⟨y,hy,hm⟩ := List.mem_flatMap.mp hy
      exact ⟨Nat.pos_of_ne_zero h,x,hx,y,hy,t,hm,rfl⟩
    · rintro ⟨_,x,hx,y,hy,t,hm,rfl⟩
      exact ⟨t,List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,hm⟩⟩,rfl⟩

theorem block_distinct (hx : Catalog G (S \ W) X) (hy : Catalog G W Y) :
    (block G S W X Y).Nodup := by
  rw [block]
  split
  · simp
  apply List.Nodup.map (by simp [Function.Injective])
  apply weave_nodup (L := fun a => a.Nonempty ∧ a ⊆ edges G (S \ W))
    (R := fun a => a.Nonempty ∧ a ⊆ edges G W) _ hx.1 hy.1
  · intro x h a ha
    have hr := (hx.2 x).mp h
    rw [← hr.2.2]
    exact run_mem G hr.2.1 ha
  · intro y h a ha
    have hr := (hy.2 y).mp h
    rw [← hr.2.2]
    exact run_mem G hr.2.1 ha
  · rintro a ⟨⟨e,he⟩,sx⟩ ⟨_,sy⟩
    exact no_overlap G (sides_disjoint S W) sx sy he he

theorem block_sound (hg : Loopless G) (hu : u ∈ S) (w : Piece S u)
    (hx : Catalog G (S \ w.val) X) (hy : Catalog G w.val Y)
    {z} (hz : z ∈ block G S w.val X Y) :
    Full G S z ∧ w.val = {v ∈ S | ¬Reach G (total z.tail) u v} := by
  obtain ⟨⟨e,he⟩,x,ex,y,ey,t,hm,rfl⟩ := (in_block G).mp hz
  have h := (hx.2 x).mp ex
  have hi := full_join G hg w.property.1 h ((hy.2 y).mp ey) hm he
  exact ⟨hi.1,recover_side G hu w.property.1 w.property.2.2 h.1 hi.2⟩

theorem catalog_base (hu : u ∈ S) (he : edgeCount G S = 0) :
    Catalog G S (if S = {u} then [[]] else []) := by
  have he' : edges G S = ∅ := Finset.card_eq_zero.mp ((size_edges G S).trans he)
  rw [Catalog]
  split
  · next h =>
    refine ⟨by simp,?_⟩
    intro z
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨(conn_zero G hu he).mpr h,by simp [Runs],he'.symm⟩
    rintro ⟨_,hr,ht⟩
    cases z with
    | nil => rfl
    | cons a z =>
      obtain ⟨⟨e,hee⟩,sa⟩ := run_mem G hr (List.mem_cons_self _ _)
      rw [ht,he'] at sa
      exact (Finset.not_mem_empty _ (sa hee)).elim
  · next h => simp [Full,conn_zero G hu he,h]

variable [Fintype V]

theorem catalog_step (hg : Loopless G) (hu : u ∈ S) (he : edgeCount G S ≠ 0)
    (X Y : Piece S u → Layers E) (hx : ∀ w, Catalog G (S \ w.val) (X w) ∨
      crossCount G S w.val = 0) (hy : ∀ w, Catalog G w.val (Y w) ∨ crossCount G S w.val = 0) :
    Catalog G S ((univ : Finset (Piece S u)).toList.flatMap
      fun w => block G S w.val (X w) (Y w)) := by
  have sound (w : Piece S u) {z} (hz : z ∈ block G S w.val (X w) (Y w)) :
      Full G S z ∧ w.val = {v ∈ S | ¬Reach G (total z.tail) u v} := by
    have non : crossCount G S w.val ≠ 0 := fun h => by simp [block,h] at hz
    exact block_sound G hg hu w ((hx w).resolve_right non) ((hy w).resolve_right non) hz
  constructor
  · apply flat_nodup (nodup_toList _)
    · intro w _
      by_cases h : crossCount G S w.val = 0
      · simp [block,h]
      exact block_distinct G ((hx w).resolve_right h) ((hy w).resolve_right h)
    · intro w _ v _ z hz hz'
      exact Subtype.ext ((sound w hz).2.trans (sound v hz').2.symm)
  intro z
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨w,_,hw⟩
    exact (sound w hw).1
  intro hz
  cases z with
  | nil =>
    have h := hz.2.2.symm
    exact (he (by rw [← size_edges,h];rfl)).elim
  | cons a z =>
    obtain ⟨w,rfl,hc,x,y,ex,ey,hm⟩ := full_split G hg hu hz
    have non : crossCount G S w.val ≠ 0 := by
      rw [←size_crossing]; exact (Finset.card_pos.mpr hc).ne'
    exact ⟨w,mem_toList.mpr (mem_univ _),(in_block G).mpr ⟨hc,x,
      (((hx w).resolve_right non).2 x).mpr ex,y,(((hy w).resolve_right non).2 y).mpr ey,
      z,hm,rfl⟩⟩

def enumerate (avoid : V) : ℕ → Set V → V → Layers E
  | 0, S, u => if S = {u} then [[]] else []
  | d+1, S, u =>
    if edgeCount G S = 0 then (if S = {u} then [[]] else [])
    else (univ : Finset (Piece S u)).toList.flatMap fun W =>
      block G S W.val (enumerate avoid d (S \ W.val) u)
        (enumerate avoid d W.val (pick avoid _ W.property.2.1))

theorem enumerate_sizes (avoid : V) (d : ℕ) (S : Set V) (u : V) :
    Sizes (enumerate G avoid d S u) = profiles G avoid d S u := by
  induction d generalizing S u with
  | zero => simp [Sizes,enumerate,profiles,apply_ite]
  | succ d ih =>
    rw [enumerate,profiles]
    split
    · split <;> rfl
    unfold Sizes
    rw [List.map_flatMap]
    apply congrArg (List.flatMap (univ : Finset (Piece S u)).toList)
    funext w
    exact (sizes_block G S w.val _ _).trans (by rw [ih,ih])

theorem enumerate_catalog (hg : Loopless G) (avoid : V) (d : ℕ)
    (hu : u ∈ S) (he : edgeCount G S ≤ d) :
    Catalog G S (enumerate G avoid d S u) := by
  induction d generalizing S u with
  | zero =>
    rw [enumerate]
    exact catalog_base G hu (Nat.eq_zero_of_le_zero he)
  | succ d ih =>
    rw [enumerate]
    split
    · next h => exact catalog_base G hu h
    next h =>
      apply catalog_step G hg hu h
      · intro w
        by_cases hc : crossCount G S w.val = 0
        · exact .inr hc
        have := edgeCount_split G w.property.1
        exact .inl (ih ⟨hu,w.property.2.2⟩ (by omega))
      · intro w
        by_cases hc : crossCount G S w.val = 0
        · exact .inr hc
        have := edgeCount_split G w.property.1
        exact .inl (ih (pick_mem avoid _ w.property.2.1) (by omega))

end
end AO.Flats
