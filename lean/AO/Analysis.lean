import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite point-line incidence matrices and their quadratic forms. -/

noncomputable section
open scoped BigOperators

namespace AO.Analysis
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Incidence in a rank-three interval. Atom weights may account for
multiplicities. -/
structure Incidence (X Y : Type*) [Fintype Y] where
  N : X → Y → ℝ
  binary : ∀ x y, N x y = 0 ∨ N x y = 1
  pair : ∀ x z, x ≠ z → ∑ y, N x y * N z y = 1

namespace Incidence
variable (I : Incidence X Y)

def degree (x : X) : ℝ := ∑ y, I.N x y

def onLine (a : X → ℝ) (y : Y) : ℝ := ∑ x, I.N x y * a x

omit [Fintype X] in
theorem entry_nonneg (x : X) (y : Y) : 0 ≤ I.N x y := by
  rcases I.binary x y with h | h <;> simp [h]

omit [Fintype X] in
theorem gram [DecidableEq X] (x z : X) :
    (∑ y, I.N x y * I.N z y) =
      1 + (if z = x then I.degree x - 1 else 0) := by
  by_cases h : z = x
  · subst z
    simp only [ite_true]
    rw [show 1 + (I.degree x - 1) = I.degree x by ring]
    unfold degree
    apply Finset.sum_congr rfl
    intro y _
    rcases I.binary x y with hh | hh <;> rw [hh] <;> ring
  · rw [I.pair x z (Ne.symm h), if_neg h, add_zero]

theorem sum_neighbours (a : X → ℝ) (x : X) :
    ∑ y, I.N x y * I.onLine a y =
      (∑ z, a z) + (I.degree x - 1) * a x := by
  classical
  calc
    _ = ∑ z, (∑ y, I.N x y * I.N z y) * a z := by
      simp only [onLine, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [I.gram, add_mul, one_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      simp

theorem degree_weight (a : X → ℝ) (x : X) :
    ∑ y, I.N x y * ((∑ z, a z) - I.onLine a y) =
      (I.degree x - 1) * ((∑ z, a z) - a x) := by
  rw [show (∑ y, I.N x y * ((∑ z, a z) - I.onLine a y)) =
    I.degree x * (∑ z, a z) - ∑ y, I.N x y * I.onLine a y by
       simp only [degree, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]]
  rw [I.sum_neighbours]
  ring

theorem line_norm (u : X → ℝ) :
    (∑ y, (I.onLine u y)^2) =
      (∑ x, (I.degree x - 1) * (u x)^2) + (∑ x, u x)^2 := by
  calc
    _ = ∑ y, ∑ x, I.N x y * I.onLine u y * u x := by
      apply Finset.sum_congr rfl
      intro y _
      rw [sq, onLine, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x, (∑ y, I.N x y * I.onLine u y) * u x := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      rw [sq (∑ x, u x), Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [I.sum_neighbours]
      ring

theorem schur (u : X → ℝ) (v : Y → ℝ) :
    (∑ x, (I.degree x - 1) * (u x)^2) +
      (∑ y, ((v y)^2 - 2 * v y * I.onLine u y)) =
      (∑ y, (v y - I.onLine u y)^2) - (∑ x, u x)^2 := by
  have h (y : Y) : (v y - I.onLine u y)^2 =
      ((v y)^2 - 2 * v y * I.onLine u y) + (I.onLine u y)^2 := by ring
  simp only [h, Finset.sum_add_distrib, I.line_norm]
  ring


end Incidence

namespace Incidence
variable (I : Incidence X Y)

/-- The mass of a line is the sum of the masses of its atoms. -/
structure Weights (a : X → ℝ) : Prop where
  pos : ∀ x, 0 < a x
  nontrivial : ∀ x, a x < ∑ z, a z
  strict : ∀ x y, I.N x y = 1 → a x < I.onLine a y
  proper : ∀ y, I.onLine a y < ∑ z, a z
  total : 0 < ∑ z, a z

end Incidence
end AO.Analysis
