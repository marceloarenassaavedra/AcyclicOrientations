import AO.Sampling
import Mathlib.Data.Nat.Size

/-! For a requested relative error u/v in (0,1], use the reciprocal
of a positive integer. The preprocessing takes one rounded-up division
on integers of at most one bit more than the denominator. -/
namespace AO.Accuracy

def ceiling (u v : ℕ) := (v + u - 1) / u

variable {u v b : ℕ}

theorem mul_bounds (hu : 0 < u) :
    v ≤ u * ceiling u v ∧ u * ceiling u v < v + u := by
  unfold ceiling
  have h := Nat.div_add_mod (v + u - 1) u
  have hr := Nat.mod_lt (v + u - 1) hu
  omega

theorem bounds (hu : 0 < u) (hv : u ≤ v) :
    1 ≤ ceiling u v ∧ ceiling u v ≤ v := by
  obtain ⟨h₁,h₂⟩ := mul_bounds (v := v) hu
  constructor
  · by_contra! h
    have hz : ceiling u v = 0 := by omega
    rw [hz,mul_zero] at h₁
    omega
  · by_contra! h
    have hm := Nat.mul_le_mul_left u (show v + 1 ≤ ceiling u v from h)
    have h' := Nat.mul_le_mul_right v (show 1 ≤ u from hu)
    rw [Nat.mul_add,Nat.mul_one] at hm
    rw [Nat.one_mul] at h'
    omega

theorem target (hu : 0 < u) (hv : u ≤ v) :
    1 / (ceiling u v : ℝ) ≤ (u : ℝ) / v := by
  have ha : 0 < ceiling u v := (bounds hu hv).1
  have hv' : 0 < v := hu.trans_le hv
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (mul_bounds hu).1

theorem cost (hu : 0 < u) (v : ℕ) :
    (ceiling u v : ℝ) ≤ 1 + ((u : ℝ) / v)⁻¹ := by
  have h : (u:ℝ) * ceiling u v < (v:ℝ) + u := by exact_mod_cast (mul_bounds hu).2
  rw [inv_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith

theorem dividend (hv : u ≤ v) (hb : v < 2^b) : v + u - 1 < 2^(b+1) := by
  rw [pow_succ]
  omega

theorem sizes (hu : 0 < u) (hv : u ≤ v) (hb : v < 2^b) :
    (v + u - 1).size ≤ b+1 ∧ (ceiling u v).size ≤ b ∧ u.size ≤ b ∧ v.size ≤ b :=
  ⟨Nat.size_le.mpr (dividend hv hb),Nat.size_le.mpr ((bounds hu hv).2.trans_lt hb),
    Nat.size_le.mpr (hv.trans_lt hb),Nat.size_le.mpr hb⟩

theorem spec (hu : 0 < u) (hv : u ≤ v) :
    1 ≤ ceiling u v ∧ ceiling u v ≤ v ∧
    1 / (ceiling u v : ℝ) ≤ (u : ℝ) / v ∧
    (ceiling u v : ℝ) ≤ 1 + ((u : ℝ) / v)⁻¹ :=
  ⟨(bounds hu hv).1,(bounds hu hv).2,target hu hv,cost hu v⟩

theorem admissible (hu : 0 < u) (hv : u ≤ v) :
    0 < 1 / (ceiling u v : ℝ) ∧ 1 / (ceiling u v : ℝ) ≤ 1 := by
  have ha : (1:ℝ) ≤ ceiling u v := by exact_mod_cast (bounds hu hv).1
  have hp : (0:ℝ) < ceiling u v := zero_lt_one.trans_le ha
  exact ⟨one_div_pos.mpr hp,(div_le_one hp).mpr ha⟩

theorem bad_event (hu : 0 < u) (hv : u ≤ v) {A z : ℝ} (hA : 0 ≤ A)
    (h : ((u:ℝ)/v) * A < |z-A|) : (1 / (ceiling u v:ℝ)) * A < |z-A| :=
  (mul_le_mul_of_nonneg_right (target hu hv) hA).trans_lt h

end AO.Accuracy
