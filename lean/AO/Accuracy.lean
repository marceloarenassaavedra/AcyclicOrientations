import AO.Sampling

/-! Pass from the requested accuracy u/v to the reciprocal of an integer. -/
namespace AO.Accuracy

def ceiling (u v : ℕ) := (v + u - 1) / u

variable {u v : ℕ}

theorem le_mul_ceiling (hu : 0 < u) : v ≤ u * ceiling u v := by
  unfold ceiling
  have h := Nat.div_add_mod (v + u - 1) u
  have hr := Nat.mod_lt (v + u - 1) hu
  omega

theorem positive (hu : 0 < u) (hv : u ≤ v) : 0 < ceiling u v := by
  have h := le_mul_ceiling (v := v) hu
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,mul_zero] at h
  omega

theorem target (hu : 0 < u) (hv : u ≤ v) :
    1 / (ceiling u v : ℝ) ≤ (u : ℝ) / v := by
  have ha : 0 < ceiling u v := positive hu hv
  have hv' : 0 < v := hu.trans_le hv
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast le_mul_ceiling hu

end AO.Accuracy
