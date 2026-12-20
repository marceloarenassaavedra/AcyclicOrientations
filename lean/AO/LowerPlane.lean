import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The counterexample as a simple rank-four geometry. Points determine
lines, and each line and external point determine a plane. The two
additional points are indexed by Bool.
-/
noncomputable section
open scoped Classical
namespace AO.Lower

variable (K : Type) [Field K]
abbrev H := K × K
abbrev Dir := Option K
abbrev L := Dir K × K

variable {K}

def intercept (d : Dir K) (p : H K) : K :=
  match d with
  | none => p.1
  | some s => p.2 - s*p.1

def through (p : H K) (d : Dir K) : L K := (d, intercept d p)
def On (p : H K) (l : L K) : Prop := intercept l.1 p = l.2

lemma two_points {p p' : H K} (h : p ≠ p') :
    ∃! l : L K, On p l ∧ On p' l := by
  obtain ⟨x,y⟩ := p
  obtain ⟨z,w⟩ := p'
  by_cases hx : x = z
  · subst z
    refine ⟨(none,x),⟨rfl,rfl⟩,?_⟩
    rintro ⟨_|s,b⟩ ⟨hb,hb'⟩
    · exact Prod.ext rfl hb.symm
    · change y-s*x = b at hb
      change w-s*x = b at hb'
      exact (h (Prod.ext rfl (show y = w by linear_combination hb - hb'))).elim
  · have hn := sub_ne_zero.mpr hx
    let s := (y-w)/(x-z)
    have hs : s*(x-z)=y-w := div_mul_cancel₀ _ hn
    refine ⟨(some s,y-s*x),⟨rfl,show w-s*z = y-s*x by linear_combination hs⟩,?_⟩
    rintro ⟨_|t,b⟩ ⟨hb,hb'⟩
    · exact (hx ((show x=b from hb).trans (show z=b from hb').symm)).elim
    · change y-t*x=b at hb
      change w-t*z=b at hb'
      have ht : t = s := (eq_div_iff hn).mpr (by linear_combination hb' - hb)
      subst t
      exact Prod.ext rfl hb.symm

def onEquiv (l : L K) : K ≃ {p : H K // On p l} := by
  obtain ⟨_|s,b⟩ := l
  · exact ⟨fun y => ⟨(b,y),rfl⟩,fun p => p.val.2,fun _ => rfl,
      fun p => Subtype.ext (Prod.ext p.property.symm rfl)⟩
  · refine ⟨fun x => ⟨(x,b+s*x),show b+s*x-s*x=b by ring⟩,fun p => p.val.1,
      fun _ => rfl,?_⟩
    rintro ⟨⟨x,y⟩,hy⟩
    change y-s*x = b at hy
    exact Subtype.ext (Prod.ext rfl (show b+s*x=y by linear_combination -hy))

variable (K)
abbrev Point := Bool ⊕ H K
abbrev Line := Option (L K ⊕ Bool × H K)
abbrev Plane := Option (H K ⊕ Bool × L K)
variable {K}

def pl : Point K → Line K → Prop
  | .inl _, none => True
  | .inr _, none => False
  | .inl _, some (.inl _) => False
  | .inr x, some (.inl l) => On x l
  | .inl a, some (.inr (c,_)) => a=c
  | .inr y, some (.inr (_,x)) => y=x

def pt : Point K → Plane K → Prop
  | .inl _, none => False
  | .inr _, none => True
  | .inl _, some (.inl _) => True
  | .inr y, some (.inl x) => y=x
  | .inl a, some (.inr (c,_)) => a=c
  | .inr y, some (.inr (_,l)) => On y l

def lt : Line K → Plane K → Prop
  | none, none => False
  | none, some (.inl _) => True
  | none, some (.inr _) => False
  | some (.inl _), none => True
  | some (.inl _), some (.inl _) => False
  | some (.inl l), some (.inr (_,l')) => l=l'
  | some (.inr _), none => False
  | some (.inr (_,x)), some (.inl y) => x=y
  | some (.inr (a,x)), some (.inr (c,l)) => a=c ∧ On x l

lemma pl_lt {x : Point K} {y : Line K} {z : Plane K} (hx : pl x y) (hy : lt y z) :
    pt x z := by
  rcases x with a|p <;> rcases y with _|⟨l|⟨c,u⟩⟩ <;>
    rcases z with _|⟨t|⟨d,v⟩⟩ <;> simp [pl,lt,pt] at * <;> subst_vars <;> simp_all

lemma pair_line {x x' : Point K} (hn : x ≠ x') :
    ∃! y : Line K, pl x y ∧ pl x' y := by
  rcases x with a|p <;> rcases x' with b|p'
  · refine ⟨none,⟨trivial,trivial⟩,?_⟩
    rintro (_|⟨l|⟨c,u⟩⟩) h <;> simp_all [pl]
  · refine ⟨some (.inr (a,p')),⟨rfl,rfl⟩,?_⟩
    rintro (_|⟨l|⟨c,u⟩⟩) h <;> simp_all [pl]
  · refine ⟨some (.inr (b,p)),⟨rfl,rfl⟩,?_⟩
    rintro (_|⟨l|⟨c,u⟩⟩) h <;> simp_all [pl]
  · obtain ⟨l,hl,hu⟩ := two_points (show p ≠ p' by simpa using hn)
    refine ⟨some (.inl l),hl,?_⟩
    rintro (_|⟨l'|⟨c,u⟩⟩) h <;> simp [pl] at h ⊢
    · exact hu _ h
    · exact (hn (congrArg Sum.inr (h.1.trans h.2.symm))).elim

lemma point_line_plane {x : Point K} {y : Line K} (hn : ¬pl x y) :
    ∃! z : Plane K, lt y z ∧ pt x z := by
  rcases x with a|p <;> rcases y with _|⟨l|⟨b,t⟩⟩ <;> simp [pl] at hn
  · refine ⟨some (.inr (a,l)),⟨rfl,rfl⟩,?_⟩
    rintro (_|⟨s|⟨c,u⟩⟩) h <;> simp_all [pt,lt]
  · refine ⟨some (.inl t),⟨rfl,trivial⟩,?_⟩
    rintro (_|⟨s|⟨c,u⟩⟩) h <;> simp_all [pt,lt]
  · refine ⟨some (.inl p),⟨trivial,rfl⟩,?_⟩
    rintro (_|⟨s|⟨c,u⟩⟩) h <;> simp_all [pt,lt]
  · refine ⟨none,⟨trivial,trivial⟩,?_⟩
    rintro (_|⟨s|⟨c,u⟩⟩) h <;> simp_all [pt,lt]
  · obtain ⟨l,hl,hu⟩ := two_points (Ne.symm hn)
    refine ⟨some (.inr (b,l)),⟨⟨rfl,hl.1⟩,hl.2⟩,?_⟩
    rintro (_|⟨s|⟨c,u⟩⟩) h <;> simp [pt,lt] at h ⊢
    · exact (hn (h.2.trans h.1.symm)).elim
    exact ⟨h.1.1.symm,hu _ ⟨h.1.2,h.2⟩⟩

lemma closes_line {x x' : Point K} {y : Line K} {z : Plane K} (hn : x ≠ x')
    (hx : pl x y) (hx' : pl x' y) (ht : pt x z) (ht' : pt x' z) : lt y z := by
  rcases x with a|p <;> rcases x' with b|p' <;>
    rcases y with _|⟨l|⟨c,u⟩⟩ <;> rcases z with _|⟨t|⟨d,v⟩⟩ <;>
      simp [pl,lt,pt] at * <;> subst_vars <;> try contradiction
  all_goals try exact (two_points hn).unique ⟨hx,hx'⟩ ⟨ht,ht'⟩
  all_goals simp_all

variable [Fintype K]

def nL (y : Line K) := Fintype.card {x : Point K // pl x y}
def nT (z : Plane K) := Fintype.card {x : Point K // pt x z}
abbrev q (K : Type) [Fintype K] := Fintype.card K

theorem q2 : 2 ≤ q K := Fintype.one_lt_card
omit [Field K] in
@[simp] lemma nPoints : Fintype.card (Point K) = (q K)^2+2 := by
  simp [Point,H,q,pow_two,add_comm]

lemma nOn (l : L K) : (∑ x : H K, if On x l then 1 else 0 : ℕ) = q K := by
  have h := (Fintype.card_congr (onEquiv l)).symm
  rwa [Fintype.card_subtype,Finset.card_filter] at h

@[simp] lemma nL_none : nL (K := K) none = 2 := by
  simp [nL,Point,Fintype.card_subtype,Finset.card_filter,Fintype.sum_sum_type,pl]

@[simp] lemma nL_old (l : L K) : nL (some (.inl l)) = q K := by
  simp [nL,Point,Fintype.card_subtype,Finset.card_filter,Fintype.sum_sum_type,pl,nOn]

@[simp] lemma nL_new (c : Bool) (p : H K) : nL (some (.inr (c,p))) = 2 := by
  rw [nL,Fintype.card_subtype,Finset.card_filter,Fintype.sum_sum_type]
  simp only [pl]
  rw [Finset.sum_eq_single p] <;> cases c <;> simp_all

@[simp] lemma nT_none : nT (K := K) none = (q K)^2 := by
  simp [nT,Point,Fintype.card_subtype,Finset.card_filter,Fintype.sum_sum_type,pt,H,q,pow_two]

@[simp] lemma nT_top (p : H K) : nT (some (.inl p)) = 3 := by
  rw [nT,Fintype.card_subtype,Finset.card_filter,Fintype.sum_sum_type]
  simp only [pt]
  rw [Finset.sum_eq_single p] <;> simp_all

@[simp] lemma nT_new (c : Bool) (l : L K) : nT (some (.inr (c,l))) = q K+1 := by
  simp [nT,Point,Fintype.card_subtype,Finset.card_filter,Fintype.sum_sum_type,pt,nOn,add_comm]
  cases c <;> simp

lemma sizes {y : Line K} {z : Plane K} (h : lt y z) :
    1 < nL y ∧ nL y < nT z ∧ nT z < Fintype.card (Point K) := by
  rw [nPoints]
  have hq := q2 (K := K)
  have hs : q K + 1 < q K ^ 2 := by nlinarith
  rcases y with _|⟨l|⟨c,p⟩⟩ <;> rcases z with _|⟨t|⟨d,v⟩⟩ <;>
    simp [lt] at * <;> omega

/-- Incidence axioms for a finite simple geometry of rank four.
An incident triple specifies all proper nonempty members of a maximal flag. -/
structure SimpleFour (P Y Z : Type) [Fintype P] (l : P → Y → Prop)
    (t : P → Z → Prop) (i : Y → Z → Prop) : Prop where
  two : ∀ {x x'}, x ≠ x' → ∃! y, l x y ∧ l x' y
  three : ∀ {x y}, ¬ l x y → ∃! z, i y z ∧ t x z
  trans : ∀ {x y z}, l x y → i y z → t x z
  closed : ∀ {x x' y z}, x ≠ x' → l x y → l x' y → t x z → t x' z → i y z
  line : ∀ y, ∃ z, i y z
  plane : ∀ z, ∃ y, i y z
  strict : ∀ {y z}, i y z →
    1 < Fintype.card {x // l x y} ∧
    Fintype.card {x // l x y} < Fintype.card {x // t x z} ∧
    Fintype.card {x // t x z} < Fintype.card P

theorem geometry : SimpleFour (Point K) (Line K) (Plane K) pl pt lt where
  two := pair_line
  three := point_line_plane
  trans := pl_lt
  closed := closes_line
  line := by
    rintro (_|⟨l|⟨c,p⟩⟩)
    · exact ⟨some (.inl (0,0)),trivial⟩
    · exact ⟨none,trivial⟩
    · exact ⟨some (.inl p),rfl⟩
  plane := by
    rintro (_|⟨p|⟨c,l⟩⟩)
    · exact ⟨some (.inl (none,0)),trivial⟩
    · exact ⟨none,trivial⟩
    · exact ⟨some (.inl l),rfl⟩
  strict := sizes

end AO.Lower
