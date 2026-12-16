import AO.Cut
import Mathlib.Algebra.BigOperators.Ring

/-!
# The weighted bipartition identity for rooted acyclic orientations

We prove the recurrence in Lemma 2.1 by a bijection. The sum allows
disconnected sides, which have rooted count zero.
-/

noncomputable section
open Classical Relation
namespace AO.Orientation
variable {V E : Type*} (G : Graph V E) {S W : Set V} {u v : V}

/-- A cut separating u and v, represented by its side containing v. -/
abbrev Side (S : Set V) (u v : V) := {W : Set V // W ⊆ S ∧ u ∉ W ∧ v ∈ W}

def sideOf (hv : v ∈ S) (ha : Adj G u v) (o : Obj G S u) : Side S u v :=
  ⟨zone G S o.val v, zone_sub G hv, zone_excludes G o.property hv ha, .refl⟩

def fiberEquiv [Fintype V] (hv : v ∈ S) (ha : Adj G u v) (w : Side S u v) :
    {o : Obj G S u // sideOf G hv ha o = w} ≃
      Obj G (S \ w.val) u × Obj G w.val v where
  toFun o :=
    let eq : zone G S o.val.val v = w.val := congrArg Subtype.val o.property
    let hc : ClosedIn G S w.val o.val.val := eq ▸ zone_closed G
    (⟨mask G (S \ w.val) o.val.val,mask_outside G o.val.property w.property.2.1 hc⟩,
     ⟨mask G w.val o.val.val,mask_zone G o.val.property hv eq⟩)
  invFun p :=
    ⟨⟨combine G S w.val p.1.val p.2.val,combine_rooted G w.property.1 ha p.1.property p.2.property⟩,
      Subtype.ext (combine_zone G w.property.1 p.2.property)⟩
  left_inv o := by
    have eq : zone G S o.val.val v = w.val := congrArg Subtype.val o.property
    have hc : ClosedIn G S w.val o.val.val := eq ▸ zone_closed G
    exact Subtype.ext (Subtype.ext (combine_mask G o.val.property hc))
  right_inv p := by
    exact Prod.ext (Subtype.ext (mask_combine_left G p.1.property))
      (Subtype.ext (mask_combine_right G w.property.1 p.2.property))

theorem fixed_cut [Fintype V] [Fintype E] (hv : v ∈ S) (ha : Adj G u v) :
    Z G S u = ∑ w : Side S u v, Z G (S \ w.val) u * Z G w.val v := by
  have h := Fintype.sum_fiberwise (sideOf G hv ha) (fun _ => (1:ℕ))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at h
  refine h.symm.trans (Fintype.sum_congr _ _ ?_)
  intro w
  exact (Fintype.card_congr (fiberEquiv G hv ha w)).trans (Fintype.card_prod _ _)

theorem double_diff (hw : W ⊆ S) : S \ (S \ W) = W := by
  ext x
  simp only [Set.mem_diff]
  exact ⟨fun hx => by_contra fun h => hx.2 ⟨hx.1,h⟩,fun hx => ⟨hw hx,fun h => h.2 hx⟩⟩

def flipSide (hu : u ∈ S) (hv : v ∈ S) : Side S u v ≃ Side S v u where
  toFun w := ⟨S \ w.val,Set.diff_subset,fun h => h.2 w.property.2.2,hu,w.property.2.1⟩
  invFun w := ⟨S \ w.val,Set.diff_subset,fun h => h.2 w.property.2.2,hv,w.property.2.1⟩
  left_inv w := Subtype.ext (double_diff w.property.1)
  right_inv w := Subtype.ext (double_diff w.property.1)

theorem root_adj [Fintype V] [Fintype E] (hu : u ∈ S) (hv : v ∈ S)
    (ha : Adj G u v) : Z G S u = Z G S v := by
  rw [fixed_cut G hv ha,fixed_cut G hu (adj_symm G ha)]
  refine Fintype.sum_equiv (flipSide hu hv) _ _ ?_
  intro w
  change _ = Z G (S \ (S \ w.val)) v * Z G (S \ w.val) u
  rw [double_diff w.property.1,Nat.mul_comm]

theorem root_bot [Fintype V] [Fintype E] (hv : v ∈ S) (o : Obj G S u) :
    Z G S u = Z G S v := by
  have h := o.property.reach v hv
  clear hv
  induction h with
  | refl => rfl
  | tail _ ha ih => exact ih.trans (root_adj G ha.1 ha.2.1 (step_adj G ha))

theorem root_independent [Fintype V] [Fintype E] (hu : u ∈ S) (hv : v ∈ S) :
    Z G S u = Z G S v := by
  by_cases h : Nonempty (Obj G S u)
  · exact root_bot G hv h.some
  by_cases j : Nonempty (Obj G S v)
  · exact (root_bot G hu j.some).symm
  simp [Z,Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h),
    Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp j)]

section Unordered

variable {r : V}

def Separates (W : Set V) (a b : V) : Prop :=
  (a ∉ W ∧ b ∈ W) ∨ (a ∈ W ∧ b ∉ W)

/-- Canonical representative of an unordered cut, avoiding a prescribed vertex. -/
def away (S : Set V) (r : V) (W : Set V) := if r ∈ W then S \ W else W

theorem away_sub (r : V) (h : W ⊆ S) : away S r W ⊆ S := by
  unfold away
  split
  · exact Set.diff_subset
  · exact h

theorem away_not (S W : Set V) (r : V) : r ∉ away S r W := by
  unfold away
  split
  · exact fun h => h.2 ‹r ∈ W›
  · assumption

theorem away_split (hu : u ∈ S) (hv : v ∈ S) (r : V) (h : Separates W u v) :
    Separates (away S r W) u v := by
  unfold away
  split
  · rcases h with ⟨hn,hy⟩|⟨hy,hn⟩
    · exact Or.inr ⟨⟨hu,hn⟩,fun k => k.2 hy⟩
    · exact Or.inl ⟨fun k => k.2 hy,⟨hv,hn⟩⟩
  · exact h

theorem away_twice (hu : u ∈ S) (hw : W ⊆ S) (hn : u ∉ W) (r : V) :
    away S u (away S r W) = W := by
  have hd : u ∈ S \ W := ⟨hu,hn⟩
  by_cases hr : r ∈ W <;> simp [away,hr,hd,hn,double_diff hw]

abbrev Separated (S : Set V) (r u v : V) :=
  {p : Piece S r // Separates p.val u v}

def sideEquiv (hu : u ∈ S) (hv : v ∈ S) (hr : r ∈ S) :
    Side S u v ≃ Separated S r u v where
  toFun w := by
    have h := away_split hu hv r (W := w.val) (.inl w.property.2)
    have hne : (away S r w.val).Nonempty := by
      rcases h with h|h
      · exact ⟨v,h.2⟩
      · exact ⟨u,h.1⟩
    exact ⟨⟨away S r w.val,away_sub r w.property.1,hne,away_not _ _ _⟩,h⟩
  invFun p := by
    have h := away_split hu hv u p.property
    have h' := h.resolve_right (fun j => away_not _ _ _ j.1)
    exact ⟨away S u p.val.val,away_sub u p.val.property.1,h'⟩
  left_inv w := Subtype.ext (away_twice hu w.property.1 w.property.2.1 r)
  right_inv p := Subtype.ext <| Subtype.ext <|
    away_twice hr p.val.property.1 p.val.property.2.2 u

def factor [Fintype E] (p : Piece S r) :=
  Z G (S \ p.val) r * Z G p.val p.property.2.1.choose

theorem factor_side [Fintype V] [Fintype E] (hu : u ∈ S) (hv : v ∈ S) (hr : r ∈ S)
    (w : Side S u v) :
    Z G (S \ w.val) u * Z G w.val v = factor G (sideEquiv hu hv hr w).val := by
  let p := (sideEquiv hu hv hr w).val
  have h : p.val = away S r w.val := rfl
  have hr' : r ∈ S \ p.val := ⟨hr,p.property.2.2⟩
  let a := p.property.2.1.choose
  have ht : a ∈ p.val := p.property.2.1.choose_spec
  change _ = Z G (S \ p.val) r * Z G p.val a
  by_cases hw : r ∈ w.val
  · have eq : p.val = S \ w.val := h.trans (if_pos hw)
    rw [eq] at ht ⊢
    rw [double_diff w.property.1,Nat.mul_comm]
    exact congrArg₂ (· * ·) (root_independent G w.property.2.2 hw)
      (root_independent G ⟨hu,w.property.2.1⟩ ht)
  · have eq : p.val = w.val := h.trans (if_neg hw)
    rw [eq] at ht hr' ⊢
    exact congrArg₂ (· * ·) (root_independent G ⟨hu,w.property.2.1⟩ hr')
      (root_independent G w.property.2.2 ht)

theorem sum_subtype_ite {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p]
    (f : A → ℕ) :
    ∑ z : {a // p a}, f z.val = ∑ a, if p a then f a else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

theorem one_edge [Fintype V] [Fintype E] (hr : r ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (ha : Adj G u v) :
    Z G S r = ∑ p : Piece S r, if Separates p.val u v then factor G p else 0 := by
  rw [root_independent G hr hu, fixed_cut G hv ha]
  refine Eq.trans ?_ (sum_subtype_ite (fun p : Piece S r => Separates p.val u v) (factor G))
  exact Fintype.sum_equiv (sideEquiv hu hv hr) _ _ (factor_side G hu hv hr)

end Unordered

/-- Counting pairs consisting of an internal edge and a rooted orientation. -/
theorem total_cut [Fintype V] [Fintype E] (hu : u ∈ S) :
    edgeCount G S * Z G S u = ∑ p : Piece S u, crossCount G S p.val * factor G p := by
  unfold edgeCount crossCount
  simp only [Fintype.card_subtype, Finset.card_filter, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun (p : Piece S u) (e : E) =>
    (if Inside G S e ∧ ¬Inside G p.val e ∧ ¬Inside G (S \ p.val) e then 1 else 0) * factor G p)]
  apply Fintype.sum_congr
  intro e
  by_cases he : Inside G S e
  · rw [if_pos he,one_mul,one_edge G hu he.1 he.2 ⟨e,Or.inl ⟨rfl,rfl⟩⟩]
    apply Fintype.sum_congr
    intro p
    have key : (Inside G S e ∧ ¬Inside G p.val e ∧ ¬Inside G (S \ p.val) e) ↔
        Separates p.val (G.tail e) (G.head e) := by
      by_cases h : G.tail e ∈ p.val <;> by_cases k : G.head e ∈ p.val <;>
        simp [Inside,Separates,he.1,he.2,h,k]
    rw [if_congr key rfl rfl,ite_mul,zero_mul,one_mul]
  · simp [he]

/-- The side W excludes the fixed root, so each unordered bipartition
appears exactly once. -/
theorem average_cut [Fintype V] [Fintype E] (_hloop : Loopless G)
    (hu : u ∈ S) (he : 0 < edgeCount G S) :
    (Z G S u : ℝ) = ∑ W : Piece S u,
      ((crossCount G S W.val : ℝ) / edgeCount G S) *
        (Z G (S \ W.val) u : ℝ) * (Z G W.val W.property.2.1.choose : ℝ) := by
  have hne : (edgeCount G S : ℝ) ≠ 0 := by positivity
  have h := congrArg (fun z : ℕ => (z : ℝ)) (total_cut G hu)
  simp only [Nat.cast_mul, Nat.cast_sum, factor] at h
  apply mul_left_cancel₀ hne
  rw [h,Finset.mul_sum]
  apply Fintype.sum_congr
  intro w
  field_simp
  rw [mul_assoc]

end AO.Orientation
