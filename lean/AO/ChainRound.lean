import AO.ChainBudget
import Mathlib.Algebra.BigOperators.Fin

/-!
# Rounding sparse finite transition rows

Each row is compressed to its positive entries. Any enumeration of that
support works. Prefix masses are rounded down, so row sums stay exactly
one. The following proofs only use the number of nonzero entries.
-/

open Finset
open scoped Classical
noncomputable section

namespace AO.Chain

variable {n : ℕ}

/-- Sum of masses with indices strictly below j. -/
def cumulative (p : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < j then p i else 0

theorem cumulative_zero (p : Fin n → ℝ) : cumulative p 0 = 0 := by
  simp [cumulative]

theorem cumulative_end (p : Fin n → ℝ) : cumulative p n = ∑ i, p i := by
  simp [cumulative]

theorem cumulative_step (p : Fin n → ℝ) (i : Fin n) :
    cumulative p (i.val + 1) = cumulative p i.val + p i := by
  have he : cumulative p (i.val + 1) =
      ∑ j : Fin n, ((if j.val < i.val then p j else 0) + if j = i then p j else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst j; simp
    · have ht : j.val ≠ i.val := fun h => hj (Fin.ext h)
      have hi : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp only [hi, if_neg hj, add_zero]
  rw [he, Finset.sum_add_distrib]
  simp [cumulative]

/-- Quantization on a grid with q positive equal subintervals. -/
def grid (q : ℕ) (x : ℝ) : ℝ := (⌊(q:ℝ) * x⌋₊ : ℝ) / q

theorem grid_mono (q : ℕ) : Monotone (grid q) := by
  intro a b hab
  have hm := Nat.floor_mono (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg q))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg q)

theorem grid_error {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) :
    grid q x ≤ x ∧ x ≤ grid q x + 1 / q := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  unfold grid
  constructor
  · rw [div_le_iff₀ hq', mul_comm x]
    exact Nat.floor_le (mul_nonneg hq'.le hx)
  · rw [← add_div, le_div_iff₀ hq', mul_comm x]
    exact (Nat.lt_floor_add_one _).le

def gridMass (p : Fin n → ℝ) (q : ℕ) (i : Fin n) : ℝ :=
  grid q (cumulative p (i.val + 1)) - grid q (cumulative p i.val)

theorem gridMass_nonneg {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (q : ℕ) (i : Fin n) : 0 ≤ gridMass p q i := by
  apply sub_nonneg.mpr
  apply grid_mono
  rw [cumulative_step]
  exact le_add_of_nonneg_right (hp i)

theorem gridMass_total {p : Fin n → ℝ} (ht : ∑ i, p i = 1)
    {q : ℕ} (hq : 0 < q) : ∑ i, gridMass p q i = 1 := by
  let c := fun j => grid q (cumulative p j)
  change ∑ i : Fin n, (c (i.val+1) - c i.val) = 1
  rw [Fin.sum_univ_eq_sum_range (fun j => c (j+1) - c j), Finset.sum_range_sub]
  have hn : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [c, cumulative_zero, cumulative_end, ht, grid, hn]

theorem gridMass_error {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    {q : ℕ} (hq : 0 < q) (i : Fin n) : |gridMass p q i - p i| ≤ 1 / q := by
  have hc : ∀ j, 0 ≤ cumulative p j := by
    intro j
    exact Finset.sum_nonneg fun k _ => by split; exact hp k; exact le_rfl
  obtain ⟨h₁,h₂⟩ := grid_error hq (hc i.val)
  obtain ⟨h₃,h₄⟩ := grid_error hq (hc (i.val+1))
  have he := cumulative_step p i
  rw [gridMass, abs_sub_le_iff]
  constructor <;> linarith

variable {Ω : Type*} [Fintype Ω]

def compressed (p : Ω → ℝ) (e : {y // 0 < p y} ≃ Fin n) (i : Fin n) :=
  p (e.symm i).val

def roundedRow (p : Ω → ℝ) (e : {y // 0 < p y} ≃ Fin n) (q : ℕ) (y : Ω) : ℝ :=
  if h : 0 < p y then gridMass (compressed p e) q (e ⟨y,h⟩) else 0

theorem positive_sum {p : Ω → ℝ} (e : {y // 0 < p y} ≃ Fin n)
    (f : Ω → ℝ) (hf : ∀ y, ¬0 < p y → f y = 0) :
    ∑ y, f y = ∑ i : Fin n, f (e.symm i).val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y => 0 < p y) f]
  have h : ∑ y : {y // ¬0 < p y}, f y.val = 0 :=
    Finset.sum_eq_zero fun y _ => hf y y.property
  rw [h, add_zero]
  exact (e.symm.sum_comp (fun y => f y.val)).symm

theorem roundedRow_total {p : Ω → ℝ} (e : {y // 0 < p y} ≃ Fin n) {q : ℕ}
    (hp : ∀ y, 0 ≤ p y) (ht : ∑ y, p y = 1) (hq : 0 < q) :
    ∑ y, roundedRow p e q y = 1 := by
  have ht' : ∑ i, compressed p e i = 1 := by
    rw [positive_sum e p (fun y h => le_antisymm (le_of_not_gt h) (hp y))] at ht
    exact ht
  rw [positive_sum e _ (fun y h => by simp [roundedRow, h])]
  simpa only [roundedRow, dif_pos (e.symm _).property, Subtype.coe_eta,
    Equiv.apply_symm_apply] using gridMass_total ht' hq

theorem roundedRow_error {p : Ω → ℝ} (e : {y // 0 < p y} ≃ Fin n) {q : ℕ}
    (hp : ∀ y, 0 ≤ p y) (hq : 0 < q) :
    ∑ y, |roundedRow p e q y - p y| ≤ (n : ℝ) / q := by
  have hz : ∀ y, ¬0 < p y → |roundedRow p e q y - p y| = 0 := by
    intro y h
    rw [roundedRow, dif_neg h, le_antisymm (le_of_not_gt h) (hp y)]
    simp
  rw [positive_sum e _ hz]
  calc
    _ ≤ ∑ _i : Fin n, (1:ℝ) / q := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [roundedRow, dif_pos (e.symm i).property, Subtype.coe_eta, Equiv.apply_symm_apply]
      exact gridMass_error (p := compressed p e) (fun j => (e.symm j).property.le) hq i
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end AO.Chain
