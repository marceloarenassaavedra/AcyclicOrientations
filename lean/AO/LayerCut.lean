import AO.LayerRun

/-!
# Decomposing graphical flags at the last flat

Given a closed set of edges whose closure after inserting one edge spans S,
the components before this insertion give a unique unordered bipartition.
A root u distinguishes its two sides.
-/
namespace AO.Flats
noncomputable section
open Classical Relation Finset AO.Orientation
variable {V E : Type} [Fintype E] (G : Graph V E)
variable {A : Finset E} {S W : Set V} {u : V} {e : E}

def Conn (S : Set V) := ∀ x ∈ S, ∀ y ∈ S, Reach G (edges G S) x y

theorem conn_single (u : V) : Conn G {u} := by
  rintro _ rfl _ rfl
  exact .refl

theorem conn_zero (hu : u ∈ S) (he : edgeCount G S = 0) : Conn G S ↔ S = {u} := by
  constructor
  · intro h
    ext y
    constructor
    · intro hy
      rcases (h y hy u hu).cases_head with eq|⟨_,⟨j,hj,_⟩,_⟩
      · exact eq
      · have := Finset.card_pos.mpr (show (edges G S).Nonempty from ⟨j,hj⟩)
        rw [size_edges,he] at this
        exact (Nat.lt_irrefl _ this).elim
    · rintro rfl
      exact hu
  · rintro rfl
    exact conn_single G u

theorem reach_close {x y} (h : Reach G (close G A) x y) : Reach G A x y := by
  induction h with
  | refl => exact .refl
  | tail _ ht ih =>
    apply ih.trans
    obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := ht
    · exact (mem_close G _ _).mp he
    · exact reach_symm G ((mem_close G _ _).mp he)

omit [Fintype E] in
theorem reach_insert {x y} (h : Reach G (insert e A) x y) :
    Reach G A x y ∨ (Reach G A x (G.tail e) ∧ Reach G A (G.head e) y) ∨
      (Reach G A x (G.head e) ∧ Reach G A (G.tail e) y) := by
  induction h with
  | refl => exact .inl .refl
  | tail _ h ih =>
    obtain ⟨f,hf,hf'⟩ := h
    rcases mem_insert.mp hf with rfl|hf
    · rcases hf' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rcases ih with h|⟨h,_⟩|⟨h,_⟩
        · exact .inr (.inl ⟨h,.refl⟩)
        · exact .inr (.inl ⟨h,.refl⟩)
        · exact .inl h
      · rcases ih with h|⟨h,_⟩|⟨h,_⟩
        · exact .inr (.inr ⟨h,.refl⟩)
        · exact .inl h
        · exact .inr (.inr ⟨h,.refl⟩)
    · rcases ih with h|⟨h,h'⟩|⟨h,h'⟩
      · exact .inl (h.tail ⟨f,hf,hf'⟩)
      · exact .inr (.inl ⟨h,h'.tail ⟨f,hf,hf'⟩⟩)
      · exact .inr (.inr ⟨h,h'.tail ⟨f,hf,hf'⟩⟩)

theorem sides_disjoint (S W : Set V) : Disjoint (S \ W) W :=
  Set.disjoint_left.mpr fun _ h => h.2

def sides (S W : Set V) := edges G (S \ W) ∪ edges G W

theorem sides_sub (hw : W ⊆ S) : sides G S W ⊆ edges G S :=
  union_subset (edges_mono G Set.diff_subset) (edges_mono G hw)

theorem recover_side (hu : u ∈ S) (hw : W ⊆ S) (hn : u ∉ W) (hl : Conn G (S \ W))
    (he : A = sides G S W) : W = {x ∈ S | ¬Reach G A u x} := by
  subst A
  ext x
  constructor
  · intro hx
    refine ⟨hw hx, fun h => ?_⟩
    have r := reach_split G (sides_disjoint S W) (Finset.Subset.refl _)
      (Finset.Subset.refl _) (show u ∈ S \ W from ⟨hu,hn⟩) h
    exact (reach_inside G (Finset.Subset.refl _) (show u ∈ S \ W from ⟨hu,hn⟩) r).2 hx
  · rintro ⟨hx,h⟩
    exact by_contra fun hx' => h (reach_mono G subset_union_left (hl u ⟨hu,hn⟩ x ⟨hx,hx'⟩))

theorem find_sides (hu : u ∈ S) (hc : Conn G S) (hA : close G A = A) (he : e ∉ A)
    (he' : close G (insert e A) = edges G S) :
    ∃ w : Piece S u, A = sides G S w.val ∧ Conn G (S \ w.val) ∧ Conn G w.val ∧
      e ∈ crossing G S w.val := by
  have hin : insert e A ⊆ edges G S := by rw [←he']; exact subset_close G _
  have ha : A ⊆ edges G S := (subset_insert _ _).trans hin
  have hh := (mem_edges G).mp (hin (mem_insert_self _ _))
  have hn : ¬Reach G A (G.tail e) (G.head e) := by
    intro h
    exact he (hA ▸ (mem_close G A e).mpr h)
  let W := {x ∈ S | ¬Reach G A u x}
  have hne : W.Nonempty := by
    by_cases h : Reach G A u (G.head e)
    · exact ⟨G.tail e,hh.1,fun h' => hn ((reach_symm G h').trans h)⟩
    · exact ⟨G.head e,hh.2,h⟩
  have hl : ∀ x ∈ S \ W, Reach G A u x := fun x hx =>
    by_contra fun h => hx.2 ⟨hx.1,h⟩
  have hr : ∀ x ∈ W, (Reach G A u (G.tail e) ∧ Reach G A (G.head e) x) ∨
      (Reach G A u (G.head e) ∧ Reach G A (G.tail e) x) := by
    intro x hx
    have h := hc u hu x hx.1
    rw [← he'] at h
    exact (reach_insert G (reach_close G h)).resolve_left hx.2
  have hrr (x) (hx : x ∈ W) (y) (hy : y ∈ W) : Reach G A x y := by
    rcases hr x hx with ⟨a,b⟩|⟨a,b⟩ <;> rcases hr y hy with ⟨c,d⟩|⟨c,d⟩
    · exact (reach_symm G b).trans d
    · exact (hx.2 (c.trans b)).elim
    · exact (hx.2 (c.trans b)).elim
    · exact (reach_symm G b).trans d
  have hll (x) (hx : x ∈ S \ W) (y) (hy : y ∈ S \ W) : Reach G A x y :=
    (reach_symm G (hl x hx)).trans (hl y hy)
  have eq : A = sides G S W := by
    apply Finset.Subset.antisymm
    · intro j hj
      have lj : Reach G A (G.tail j) (G.head j) := .single ⟨j,hj,.inl ⟨rfl,rfl⟩⟩
      obtain ⟨a,b⟩ := (mem_edges G).mp (ha hj)
      by_cases h : Reach G A u (G.tail j)
      · exact mem_union_left _ ((mem_edges G).mpr ⟨⟨a,fun t => t.2 h⟩,b,fun t => t.2 (h.trans lj)⟩)
      · exact mem_union_right _ ((mem_edges G).mpr ⟨⟨a,h⟩,b,fun t => h (t.trans (reach_symm G lj))⟩)
    · intro j hj
      rw [← hA,mem_close]
      rcases mem_union.mp hj with hj|hj
      · exact hll _ ((mem_edges G).mp hj).1 _ ((mem_edges G).mp hj).2
      · exact hrr _ ((mem_edges G).mp hj).1 _ ((mem_edges G).mp hj).2
  refine ⟨⟨W,fun _ h => h.1,hne,fun h => h.2 .refl⟩,eq,?_,?_,mem_sdiff.mpr
    ⟨hin (mem_insert_self _ _),by rw [eq] at he; exact he⟩⟩
  · intro x hx y hy
    have r := hll x hx y hy
    rw [eq] at r
    exact reach_split G (sides_disjoint S W) (Finset.Subset.refl _) (Finset.Subset.refl _) hx r
  · intro x hx y hy
    have r := hrr x hx y hy
    rw [eq,sides,union_comm] at r
    exact reach_split G ((sides_disjoint S W).symm) (Finset.Subset.refl _) (Finset.Subset.refl _) hx r

theorem join_sides (hg : Loopless G) (hw : W ⊆ S)
    (hl : Conn G (S \ W)) (hr : Conn G W) (he : e ∈ crossing G S W) :
    Conn G S ∧ close G (insert e (sides G S W)) = edges G S := by
  obtain ⟨hes,hne⟩ := mem_sdiff.mp he
  have sub := insert_subset hes (sides_sub G hw)
  obtain ⟨ht,hh⟩ := (mem_edges G).mp hes
  have hin : Reach G (insert e (sides G S W)) (G.tail e) (G.head e) :=
    .single ⟨e,mem_insert_self _ _,.inl ⟨rfl,rfl⟩⟩
  have cross : ∃ a ∈ S \ W, ∃ b ∈ W, Reach G (insert e (sides G S W)) a b := by
    by_cases h : G.tail e ∈ W
    · have n : G.head e ∉ W := fun k => hne (mem_union_right _ ((mem_edges G).mpr ⟨h,k⟩))
      exact ⟨G.head e,⟨hh,n⟩,G.tail e,h,reach_symm G hin⟩
    · have n : G.head e ∈ W := by_contra fun k => hne (mem_union_left _
        ((mem_edges G).mpr ⟨⟨ht,h⟩,hh,k⟩))
      exact ⟨G.tail e,⟨ht,h⟩,G.head e,n,hin⟩
  obtain ⟨a,ha,b,hb,r⟩ := cross
  have all (x) (hx : x ∈ S) : Reach G (insert e (sides G S W)) a x := by
    by_cases h : x ∈ W
    · exact r.trans (reach_mono G (subset_union_right.trans (subset_insert _ _)) (hr b hb x h))
    · exact reach_mono G (subset_union_left.trans (subset_insert _ _)) (hl a ha x ⟨hx,h⟩)
  refine ⟨fun x hx y hy => reach_mono G sub ((reach_symm G (all x hx)).trans (all y hy)),
    Finset.Subset.antisymm (close_subset G hg sub) ?_⟩
  intro j hj
  obtain ⟨x,y⟩ := (mem_edges G).mp hj
  exact (mem_close G _ _).mpr ((reach_symm G (all _ x)).trans (all _ y))

def Full (S : Set V) (z : List (Finset E)) := Conn G S ∧ Runs G z ∧ total z = edges G S

theorem full_join (hg : Loopless G) (hw : W ⊆ S) {x y z : List (Finset E)}
    (hx : Full G (S \ W) x) (hy : Full G W y) (hm : z ∈ mix x y)
    (he : e ∈ crossing G S W) :
    Full G S (crossing G S W :: z) ∧ total z = sides G S W := by
  obtain ⟨hr,ht⟩ := run_mix G hg (sides_disjoint S W) hx.2.1 hy.2.1
    (by rw [hx.2.2]) (by rw [hy.2.2]) hm
  rw [hx.2.2,hy.2.2] at ht
  obtain ⟨hc,hc'⟩ := join_sides G hg hw hx.1 hy.1 he
  have ht' : total z = sides G S W := ht
  have eq : crossing G S W = close G (insert e (total z)) \ total z := by
    rw [ht',hc']
    rfl
  refine ⟨⟨hc,?_,?_⟩,ht'⟩
  · rw [Runs]
    exact ⟨hr,e,by rw [ht]; exact (mem_sdiff.mp he).2,eq⟩
  · rw [run_total G eq,ht',hc']

theorem full_split (hg : Loopless G) (hu : u ∈ S) {a : Finset E} {z : List (Finset E)}
    (hz : Full G S (a::z)) :
    ∃ w : Piece S u, a = crossing G S w.val ∧ (crossing G S w.val).Nonempty ∧
      ∃ x y, Full G (S \ w.val) x ∧ Full G w.val y ∧ z ∈ mix x y := by
  obtain ⟨hc,hr,ht⟩ := hz
  rw [Runs] at hr
  obtain ⟨hr,e,he,ha⟩ := hr
  rw [run_total G ha] at ht
  obtain ⟨w,eq,hl,hr',hew⟩ := find_sides G hu hc (run_closed G hg hr) he ht
  obtain ⟨x,y,hx,hy,tx,ty,hm⟩ := separate_exact G hg (sides_disjoint S w.val) hr eq
  rw [ht,eq] at ha
  exact ⟨w,ha,⟨e,hew⟩,x,y,⟨hl,hx,tx⟩,⟨hr',hy,ty⟩,hm⟩

end
end AO.Flats
