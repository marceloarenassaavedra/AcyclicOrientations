import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Moments and products of finite probability laws. No sampling oracle is postulated. -/
namespace AO.Sampling
noncomputable section
open Finset

structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law
variable {Ω : Type} [Fintype Ω] (P : Law Ω)

def avg (f : Ω → ℝ) : ℝ := ∑ x, P.mass x * f x

theorem avg_const (a : ℝ) : P.avg (fun _ => a) = a := by
  simp only [avg, ← Finset.sum_mul, P.total, one_mul]

theorem avg_sub (f g : Ω → ℝ) :
    P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (f : Ω → ℝ) (a : ℝ) :
    P.avg (fun x => f x * a) = P.avg f * a := by
  simp only [avg, ← mul_assoc, ← Finset.sum_mul]

theorem avg_div (f : Ω → ℝ) (a : ℝ) :
    P.avg (fun x => f x / a) = P.avg f / a := by
  simp only [div_eq_mul_inv, avg_mul]

theorem avg_sum {ι : Type} [Fintype ι] (f : ι → Ω → ℝ) :
    P.avg (fun x => ∑ i, f i x) = ∑ i, P.avg (f i) := by
  simp only [avg, Finset.mul_sum]
  exact sum_comm

theorem avg_le {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : P.avg f ≤ P.avg g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

theorem avg_le_const {f : Ω → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : P.avg f ≤ a :=
  (P.avg_le (g := fun _ => a) h).trans_eq (P.avg_const a)

theorem const_le_avg {f : Ω → ℝ} {a : ℝ} (h : ∀ x, a ≤ f x) : a ≤ P.avg f :=
  (P.avg_const a).symm.trans_le (P.avg_le h)

/-- TV bias, written in terms of twice the total variation distance. -/
theorem bias (Q : Law Ω) (f : Ω → ℝ) (n : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ n) :
    |P.avg f - Q.avg f| ≤ (∑ x, |P.mass x - Q.mass x|) * (n/2) := by
  have ha : P.avg f - Q.avg f =
      ∑ x, (P.mass x - Q.mass x) * (f x - n/2) := by
    simp only [sub_mul, sum_sub_distrib]
    change P.avg f - Q.avg f =
      P.avg (fun x => f x - n/2) - Q.avg (fun x => f x - n/2)
    rw [P.avg_sub f (fun _ => n/2), Q.avg_sub f (fun _ => n/2),
      avg_const, avg_const]
    ring
  rw [ha, Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
    have := hf x
    constructor <;> linarith)) (abs_nonneg _)

section Products
variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]

def independent (p : ∀ i, Law (T i)) : Law ((i : I) → T i) where
  mass x := ∏ i, (p i).mass (x i)
  nonneg x := prod_nonneg fun i _ => (p i).nonneg (x i)
  total := by
    rw [← Fintype.prod_sum (fun i x => (p i).mass x)]
    simp only [Law.total, prod_const_one]

theorem independent_mul (p : ∀ i, Law (T i)) (f : ∀ i, T i → ℝ) :
    (independent p).avg (fun x => ∏ i, f i (x i)) = ∏ i, (p i).avg (f i) := by
  simp only [avg, independent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (p i).mass x * f i x)).symm

theorem marginal (p : ∀ i, Law (T i)) (f : ∀ i, T i → ℝ) (i : I) :
    (independent p).avg (fun x => f i (x i)) = (p i).avg (f i) := by
  let g : ∀ j, T j → ℝ := fun j x => if i = j then f j x else 1
  have h : ∀ j, (p j).avg (g j) = if i = j then (p j).avg (f j) else 1 := by
    intro j
    by_cases e : i = j
    · simp only [g, if_pos e]
    · simp only [g, if_neg e, avg_const]
  have A := independent_mul p g
  simp_rw [h] at A
  simpa only [g, Fintype.prod_ite_eq] using A

end Products

variable {M : ℕ}

def iid (P : Law Ω) (M : ℕ) := independent (T := fun _ : Fin M => Ω) (fun _ => P)

theorem cross_zero (f : Ω → ℝ) (hf : P.avg f = 0) (i j : Fin M) (hij : i ≠ j) :
    (P.iid M).avg (fun x => f (x i) * f (x j)) = 0 := by
  let g : Fin M → Ω → ℝ := fun k x =>
    (if i = k then f x else 1) * (if j = k then f x else 1)
  have H : (P.iid M).avg (fun x => ∏ k, g k (x k)) = ∏ k, P.avg (g k) :=
    independent_mul (T := fun _ : Fin M => Ω) (fun _ => P) g
  have hz : ∏ k, P.avg (g k) = 0 := by
    apply prod_eq_zero (mem_univ i)
    simpa only [g, if_pos rfl, if_neg (Ne.symm hij), mul_one] using hf
  rw [hz] at H
  simpa only [g, prod_mul_distrib, Fintype.prod_ite_eq] using H

theorem iid_sq_sum (f : Ω → ℝ) (hf : P.avg f = 0) (M : ℕ) :
    (P.iid M).avg (fun x => (∑ i, f (x i))^2) = M * P.avg (fun x => (f x)^2) := by
  have h (i j : Fin M) :
      (P.iid M).avg (fun x => f (x i) * f (x j)) =
        if i = j then P.avg (fun x => (f x)^2) else 0 := by
    by_cases e : i = j
    · subst j
      simp only [if_pos rfl, ← sq]
      exact marginal (T := fun _ : Fin M => Ω) (fun _ => P) (fun _ t => f t ^ 2) i
    · rw [if_neg e, P.cross_zero f hf i j e]
  have row (i : Fin M) :
      (P.iid M).avg (fun x => ∑ j, f (x j) * f (x i)) = P.avg (fun x => f x ^ 2) := by
    rw [avg_sum (P.iid M) (fun j x => f (x j) * f (x i))]
    simp [h]
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [avg_sum (P.iid M) (fun i x => ∑ j, f (x j) * f (x i))]
  simp_rw [row]
  simp [sq]


def sampleMean (M : ℕ) (f : Ω → ℝ) (x : Fin M → Ω) :=
  (∑ i, f (x i)) / M

theorem mse (f : Ω → ℝ) (n : ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ n)
    {M : ℕ} (hM : 0 < M) :
    (P.iid M).avg (fun x => (sampleMean M f x - P.avg f)^2) ≤ n^2 / M := by
  let g (x : Ω) := f x - P.avg f
  have g0 : P.avg g = 0 := by
    unfold g
    rw [P.avg_sub f (fun _ => P.avg f), avg_const, sub_self]
  have h : P.avg (fun x => g x ^ 2) ≤ n^2 := by
    have v₁ := P.const_le_avg (f := f) (a := 0) (fun x => (hf x).1)
    have v₂ := P.avg_le_const (f := f) (a := n) (fun x => (hf x).2)
    apply avg_le_const
    intro x
    exact sq_le_sq.mpr ((abs_le.mpr (by unfold g; constructor <;> linarith [hf x])).trans
      (le_abs_self n))
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have eq (x : Fin M → Ω) :
      (sampleMean M f x - P.avg f)^2 = (∑ i, g (x i))^2 / (M : ℝ)^2 := by
    rw [← div_pow]
    congr 1
    simp only [g, sampleMean, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  simp_rw [eq]
  rw [avg_div (P.iid M) (fun x => (∑ i, g (x i))^2), iid_sq_sum P _ g0]
  rw [div_le_div_iff₀ (by positivity) hM']
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (M : ℝ))]

end Law
end
end AO.Sampling

