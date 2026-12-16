import AO.Profiles
import AO.Chain

/-! The contraction correction in Lemma 3.1, with sizes recorded in reverse order. -/
namespace AO.Profiles
noncomputable section
open Finset
open scoped Classical

def correction : List ℕ → ℝ
  | [] => 1
  | a :: xs => ((↑(a + xs.sum) : ℝ) + 1) / ↑(a + xs.sum) * correction xs

theorem correction_bounds {xs : List ℕ} (h : good xs) :
    0 ≤ correction xs ∧ correction xs ≤ (xs.length : ℝ) + 1 := by
  induction xs with
  | nil => simp [correction]
  | cons a xs ih =>
    have h' := size_lower h
    obtain ⟨ha,hx⟩ := good_cons.mp h
    obtain ⟨h₁,h₂⟩ := ih hx
    rw [List.length_cons, List.sum_cons] at h'
    have hsize : (xs.length : ℝ) + 1 ≤ ↑(a + xs.sum) := by exact_mod_cast h'
    have hsize' : (0:ℝ) < ↑(a + xs.sum) := by positivity
    rw [correction, List.length_cons, Nat.cast_succ]
    have hn : 0 ≤ ((↑(a + xs.sum):ℝ)+1) / ↑(a + xs.sum) := by positivity
    refine ⟨mul_nonneg hn h₁, (mul_le_mul_of_nonneg_left h₂ hn).trans ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hsize']
    linarith

theorem shift {xs : List ℕ} (h : good xs) :
    weight (xs ++ [1]) * correction xs = weight xs := by
  induction xs with
  | nil => norm_num [weight, correction]
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := good_cons.mp h
    rw [List.cons_append]
    rw [weight, correction]
    simp only [List.sum_append, List.sum_cons, List.sum_nil,
      add_zero, ← Nat.add_assoc, Nat.cast_succ, weight]
    have aux := ih hx
    rw [mul_mul_mul_comm, aux]
    congr 1
    have hn : (0:ℝ) < ↑(a + xs.sum) := by positivity
    generalize (↑(a + xs.sum) : ℝ) = z at *
    field_simp

variable {Ω Y : Type} [Fintype Ω] [Fintype Y]

/-- The total correction vanishes off the image of the extension map. -/
def statistic (ι : Y → Ω) (t : Y → List ℕ) (x : Ω) : ℝ :=
  ∑ y, if ι y = x then correction (t y) else 0

omit [Fintype Ω] in
theorem statistic_at (ι : Y → Ω) (hinj : Function.Injective ι)
    (t : Y → List ℕ) (y : Y) : statistic ι t (ι y) = correction (t y) := by
  unfold statistic
  simp only [hinj.eq_iff, Fintype.sum_ite_eq']

omit [Fintype Ω] in
theorem statistic_bounds (ι : Y → Ω) (hinj : Function.Injective ι)
    (t : Y → List ℕ) (ht : ∀ y, good (t y)) (n : ℝ) (hn : 0 ≤ n)
    (hlen : ∀ y, ((t y).length : ℝ) + 1 ≤ n) (x : Ω) :
    0 ≤ statistic ι t x ∧ statistic ι t x ≤ n := by
  by_cases h : ∃ y, ι y = x
  · obtain ⟨y,rfl⟩ := h
    rw [statistic_at ι hinj]
    obtain ⟨h₁,h₂⟩ := correction_bounds (ht y)
    exact ⟨h₁,h₂.trans (hlen y)⟩
  · push_neg at h
    simp only [statistic, if_neg (h _), sum_const_zero, le_refl, hn, and_self]

/-- Change of normalizer when the flags of the contraction occur as those with
a prescribed first singleton. Only the profile relation is needed for this equality. -/
theorem weighted_statistic (ι : Y → Ω) (s : Ω → List ℕ) (t : Y → List ℕ)
    (ht : ∀ y, good (t y)) (hp : ∀ y, s (ι y) = t y ++ [1]) :
    ∑ x, weight (s x) * statistic ι t x = ∑ y, weight (t y) := by
  simp only [statistic, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.sum_ite_eq (ι y) (fun x => weight (s x) * correction (t y)), hp]
  exact shift (ht y)

def law [Nonempty Ω] (s : Ω → List ℕ) (hs : ∀ x, good (s x)) : Chain.Law Ω :=
  Chain.normalize (fun x => weight (s x)) (fun x => weight_pos (hs x))

theorem statistic_mean [Nonempty Ω] (ι : Y → Ω) (s : Ω → List ℕ)
    (hs : ∀ x, good (s x)) (t : Y → List ℕ) (ht : ∀ y, good (t y))
    (hp : ∀ y, s (ι y) = t y ++ [1]) :
    ∑ x, (law s hs).p x * statistic ι t x =
    (∑ y, weight (t y)) / ∑ x, weight (s x) := by
  change ∑ x, weight (s x) / (∑ z, weight (s z)) * statistic ι t x = _
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div, weighted_statistic ι s t ht hp]

end
end AO.Profiles

