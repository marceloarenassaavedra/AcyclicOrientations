import AO.Profiles
import AO.Chain

/-! The contraction correction, with sizes recorded in reverse order. -/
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

variable {Ω : Type} [Fintype Ω]

def law [Nonempty Ω] (s : Ω → List ℕ) (hs : ∀ x, good (s x)) : Chain.Law Ω :=
  Chain.normalize (fun x => weight (s x)) (fun x => weight_pos (hs x))

end
end AO.Profiles
