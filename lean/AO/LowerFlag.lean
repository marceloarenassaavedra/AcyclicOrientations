import AO.LowerPlane
import AO.LowerFlow
import Mathlib.Data.Fintype.Prod

/-! Complete flags and the single-level conditional resampling chain. -/
noncomputable section
open scoped Classical
open Finset AO.Chain
namespace AO.Lower

variable (K : Type) [Field K]

abbrev Flag := {f : Point K × Line K × Plane K // pl f.1 f.2.1 ∧ lt f.2.1 f.2.2}

variable {K}
def first (c : Bool) (p : H K) (i : Bool) : Point K :=
  if i then .inl c else .inr p

def inside (c : Bool) (p : H K) (d : Dir K) (i : Bool) : Flag K :=
  ⟨(first c p i, some (.inr (c,p)), some (.inr (c,through p d))),
    by cases i <;> rfl, ⟨rfl,rfl⟩⟩

def side (c : Bool) (p : H K) (d : Dir K) : Flag K :=
  ⟨(.inr p,some (.inl (through p d)),some (.inr (c,through p d))),rfl,rfl⟩

def top (c : Bool) (p : H K) (i : Bool) : Flag K :=
  ⟨(first c p i,some (.inr (c,p)),some (.inl p)),by cases i <;> rfl,rfl⟩

instance flags_exist : Nonempty (Flag K) := ⟨inside true (0,0) none true⟩

def obs : Fin 3 → Flag K → Option (Point K) × Option (Line K) × Option (Plane K)
  | 0,f => (none, some f.val.2.1, some f.val.2.2)
  | 1,f => (some f.val.1,none, some f.val.2.2)
  | 2,f => (some f.val.1,some f.val.2.1,none)

abbrev Index (K : Type) := H K × Dir K

def sample (c : Bool) (j : Index K × Bool) := inside c j.1.1 j.1.2 j.2
def zone (c : Bool) (f : Flag K) := ∃ j, sample c j = f

lemma inj_sample (c : Bool) : Function.Injective (sample (K := K) c) := by
  rintro ⟨⟨p,d⟩,i⟩ ⟨⟨u,v⟩,j⟩ h
  have h' := congrArg Subtype.val h
  cases i <;> cases j <;> simp [sample,inside,first,through] at h' <;>
    simp_all

lemma zones_disjoint : ∀ f : Flag K, zone false f → ¬zone true f := by
  rintro _ ⟨j,rfl⟩ ⟨j',h⟩
  have h' := congrArg Subtype.val h
  simp [sample,inside] at h'

lemma inside_zone (c : Bool) (p : H K) (d : Dir K) (i : Bool) :
    zone c (inside c p d i) := ⟨((p,d),i),rfl⟩

variable [Fintype K]

def weight (f : Flag K) : ℝ :=
  let A : ℝ := nL f.val.2.1
  let B : ℝ := nT f.val.2.2
  let C : ℝ := Fintype.card (Point K)
  ((A-1)/A) * ((B-A)/B) * ((C-B)/C)

lemma weight_pos (f : Flag K) : 0 < weight f := by
  obtain ⟨h,h',h''⟩ := sizes f.property.2
  have ha : (1:ℝ) < nL f.val.2.1 := by exact_mod_cast h
  have hb : (nL f.val.2.1 : ℝ) < nT f.val.2.2 := by exact_mod_cast h'
  have hc : (nT f.val.2.2 : ℝ) < Fintype.card (Point K) := by exact_mod_cast h''
  have ha' := lt_trans zero_lt_one ha
  have hb' := lt_trans ha' hb
  have hc' := lt_trans hb' hc
  unfold weight
  dsimp only
  exact mul_pos (mul_pos (div_pos (sub_pos.mpr ha) ha') (div_pos (sub_pos.mpr hb) hb'))
    (div_pos (sub_pos.mpr hc) hc')

def law (K : Type) [Field K] [Fintype K] := normalize (weight (K := K)) weight_pos
def walk (K : Type) [Field K] [Fintype K] := heat (law K) obs

lemma mass_inside (c : Bool) (p : H K) (d d' : Dir K) (i j : Bool) :
    (law K).p (inside c p d i) = (law K).p (inside c p d' j) := by
  simp [law,normalize,weight,inside]

lemma mass_side (c : Bool) (p : H K) (d : Dir K) :
    (((q K : ℝ)+2)/2-1) * (law K).p (side c p d) = (law K).p (inside c p d false) := by
  have hq : (0 : ℝ) < q K := by exact_mod_cast (show 0 < q K from lt_of_lt_of_le (by decide) q2)
  simp only [law,normalize,weight,inside,side,nPoints,nL_old,nL_new,nT_new]
  push_cast
  rw [←mul_div_assoc]
  congr 1
  field_simp
  ring

lemma mass_top (c : Bool) (p : H K) (d : Dir K) (i : Bool) :
    (2 * (q K : ℝ)-1) * (law K).p (top c p i) ≤
      (Fintype.card (Dir K) : ℝ) * (law K).p (inside c p d i) := by
  have hq : (2:ℝ) ≤ q K := by exact_mod_cast q2 (K := K)
  have hZ : 0 < ∑ z : Flag K, weight z := sum_pos (fun z _ => weight_pos z) univ_nonempty
  have hdir : Fintype.card (Dir K) = q K + 1 := Fintype.card_option
  rw [hdir]
  change _ * (weight _ / _) ≤ _ * (weight _ / _)
  rw [←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hZ.le
  simp only [weight,inside,top,nPoints,nL_new,nT_top,nT_new]
  push_cast
  have hp : 0 < (q K:ℝ) - 1 := by linarith
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hp.le (sq_nonneg ((q K:ℝ)-2)))
    (show (0:ℝ) ≤ q K + 1 by positivity)) (show (0:ℝ) ≤ (q K:ℝ)^2+2 by positivity)]

end AO.Lower
