import AO.Average

/-!
# The cone after identifying a pair of original vertices

The contracted vertex is left out of the vertex domain. Parallel edges are
retained, in particular both spokes that now end at the merged vertex.
-/
noncomputable section
open Classical
namespace AO.Orientation
variable {V E : Type*} (G : Graph V E) {u v : V}

theorem merge_neq (hne : u ≠ v) (x : V) : merge u v x ≠ u := by
  unfold merge
  split
  · exact hne.symm
  · assumption

theorem merge_some (u v x : V) :
    merge (some u) (some v) (some x) = some (merge u v x) := by
  by_cases hx : x = u <;> simp [merge,hx]

theorem merge_none (u v : V) : merge (some u) (some v) none = none := by
  simp [merge]

abbrev cc (u v : V) := contract (cone G) (some u) (some v)

abbrev remain (u : V) : Set (Option V) := Set.univ \ {some u}

theorem inside_cc (hne : u ≠ v) (e : E ⊕ V) : Inside (cc G u v) (remain u) e :=
  ⟨⟨Set.mem_univ _, merge_neq (fun h => hne (Option.some.inj h)) _⟩,
   ⟨Set.mem_univ _, merge_neq (fun h => hne (Option.some.inj h)) _⟩⟩

theorem remain_none (u : V) : none ∈ remain u := by simp [remain]

theorem remain_merge (hne : u ≠ v) (x : V) : some (merge u v x) ∈ remain u := by
  simp [remain,merge_neq hne]

theorem cc_src (u v : V) (a : E ⊕ V → Bool) (e : E) :
    src (cc G u v) a (.inl e) =
      some (src (contract G u v) (fun i => a (.inl i)) e) := by
  simp only [src,cc,cone,contract,Sum.elim_inl,Function.comp_apply,merge_some]
  split_ifs <;> rfl

theorem cc_dst (u v : V) (a : E ⊕ V → Bool) (e : E) :
    dst (cc G u v) a (.inl e) =
      some (dst (contract G u v) (fun i => a (.inl i)) e) := by
  simp only [dst,cc,cone,contract,Sum.elim_inl,Function.comp_apply,merge_some]
  split_ifs <;> rfl

theorem cc_lift [Fintype V] (hne : u ≠ v) {s : E → Bool} (hs : Ranked (contract G u v) s) :
    Rooted (cc G u v) (remain u) none (liftSign s) := by
  refine ⟨remain_none _,fun e he => (he (inside_cc G hne e)).elim,?_,?_⟩
  · obtain ⟨f,hf⟩ := hs
    let g : Option V → ℤ := fun x => x.elim (-(∑ z, |f z|) - 1) f
    refine ⟨g,?_⟩
    rintro _ _ ⟨_,_,e,rfl,rfl⟩
    cases e with
    | inl e =>
      rw [cc_src,cc_dst]
      exact hf e
    | inr x =>
      change g (merge (some u) (some v) none) < g (merge (some u) (some v) (some x))
      rw [merge_some,merge_none]
      change -(∑ z, |f z|) - 1 < f (merge u v x)
      linarith [abs_bound f (merge u v x),neg_le_abs (f (merge u v x))]
  · rintro (_|x) hx
    · exact .refl
    · refine .single ⟨remain_none _,hx,.inr x,merge_none u v,?_⟩
      change merge (some u) (some v) (some x) = some x
      exact if_neg hx.2

theorem cc_restrict (hne : u ≠ v) {a : E ⊕ V → Bool}
    (ha : Rooted (cc G u v) (remain u) none a) :
    Ranked (contract G u v) (fun i => a (.inl i)) := by
  obtain ⟨g,hg⟩ := ha.inc
  refine ⟨g ∘ some,fun e => ?_⟩
  have h := (inside_iff (cc G u v) (remain u) a (.inl e)).mp (inside_cc G hne _)
  have hi := hg _ _ ⟨h.1,h.2,.inl e,rfl,rfl⟩
  rw [cc_src,cc_dst] at hi
  exact hi

theorem cc_outgoing (hne : u ≠ v) {a : E ⊕ V → Bool}
    (ha : Rooted (cc G u v) (remain u) none a) (z : V) : a (.inr z) = true := by
  cases hz : a (.inr z) with
  | true => rfl
  | false =>
    exfalso
    apply no_return (cc G u v) ha (remain_merge hne z)
    refine ⟨remain_merge hne z,remain_none _,.inr z,?_,?_⟩
    · simp only [src,hz,Bool.false_eq_true,if_false]
      exact merge_some u v z
    · simp only [dst,hz,Bool.false_eq_true,if_false]
      exact merge_none u v

def ccEquiv [Fintype V] (hne : u ≠ v) :
    {s // Ranked (contract G u v) s} ≃ Obj (cc G u v) (remain u) none where
  toFun s := ⟨liftSign s.val,cc_lift G hne s.property⟩
  invFun a := ⟨fun i => a.val (.inl i),cc_restrict G hne a.property⟩
  left_inv _ := rfl
  right_inv a := by
    apply Subtype.ext
    funext e
    cases e with
    | inl i => rfl
    | inr z => exact (cc_outgoing G hne a.property z).symm

theorem Z_contracted_cone [Fintype V] [Fintype E] (hne : u ≠ v) :
    Z (contract (cone G) (some u) (some v)) (Set.univ \ {some u}) none =
      count (contract G u v) := by
  letI : DecidableEq (E ⊕ V) := Classical.typeDecidableEq _
  unfold Z
  change Fintype.card (Obj (cc G u v) (remain u) none) = _
  rw [← Fintype.card_congr (ccEquiv G hne), Fintype.card_subtype, Finset.card_filter]
  rfl

end AO.Orientation
