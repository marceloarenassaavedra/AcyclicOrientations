import AO.ProfileStat
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Arithmetic of the profile weights

Partial sums of a positive profile are strictly increasing. Their product
thus divides m! whenever the profile contains at most m elements. We give both
a short rational representation and one uniform denominator for all states.
-/

open Finset
open scoped Classical
noncomputable section

namespace AO.Profiles

def num : List ℕ → ℕ
  | [] => 1
  | a :: xs => a * num xs

def den : List ℕ → ℕ
  | [] => 1
  | a :: xs => (a + xs.sum) * den xs

theorem weight_ratio (xs : List ℕ) : weight xs = (num xs : ℝ) / den xs := by
  induction xs with
  | nil => simp [weight,num,den]
  | cons a xs ih => rw [weight,num,den,ih,div_mul_div_comm,Nat.cast_mul,Nat.cast_mul]

theorem ratio_bounds {xs : List ℕ} {m : ℕ} (h : good xs) (he : xs.sum ≤ m) :
    1 ≤ num xs ∧ num xs ≤ den xs ∧ den xs ≤ m ^ xs.length := by
  induction xs with
  | nil => simp [num,den]
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := good_cons.mp h
    rw [List.sum_cons] at he
    obtain ⟨hlo,hle,hhi⟩ := ih hx (by omega)
    rw [num,den,List.length_cons,pow_succ']
    exact ⟨Nat.mul_pos ha hlo, Nat.mul_le_mul (Nat.le_add_right _ _) hle, Nat.mul_le_mul he hhi⟩

theorem weight_min {xs : List ℕ} {m : ℕ} (h : good xs) (he : xs.sum ≤ m) :
    1 ≤ (m:ℝ)^xs.length * weight xs := by
  obtain ⟨hlo,hle,hhi⟩ := ratio_bounds h he
  have hp : 0 < (den xs:ℝ) := by exact_mod_cast (hlo.trans hle : 1 ≤ den xs)
  rw [weight_ratio,← mul_div_assoc,le_div_iff₀ hp,one_mul]
  exact_mod_cast hhi.trans (Nat.le_mul_of_pos_right _ hlo)

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem warm (s : Ω → List ℕ) (hs : ∀ x, good (s x)) {m r : ℕ} (hm : 1 ≤ m)
    (hl : ∀ x, (s x).length = r) (he : ∀ x, (s x).sum ≤ m)
    (htotal : ∑ x, weight (s x) ≤ (m:ℝ)^r) (start : Ω) :
    1 ≤ ((m:ℝ)^r)^2 * (law s hs).p start := by
  have h := weight_min (hs start) (he start)
  rw [hl start] at h
  have hp : 0 < ∑ x, weight (s x) := sum_pos (fun x _ => weight_pos (hs x)) univ_nonempty
  change 1 ≤ ((m:ℝ)^r)^2 * (weight (s start) / (∑ x, weight (s x)))
  rw [← mul_div_assoc, le_div_iff₀ hp, one_mul, sq, mul_assoc]
  exact htotal.trans (le_mul_of_one_le_right (by positivity) h)

end AO.Profiles
