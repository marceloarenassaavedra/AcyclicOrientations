import Mathlib.Data.Real.Archimedean
import AO.Confidence
import AO.ChainWarm

/-! The complete statistical estimate with the prescribed sample sizes.
The hypotheses are discharged for the rounded walk in Ordered.lean. -/
noncomputable section
open scoped Classical
open AO.Sampling
namespace AO.Estimator

variable {p : ℕ}

def precision (p : ℕ) (ε : ℝ) := ε / (8*p)
def draws (p n : ℕ) (ε : ℝ) := ⌈16 * (p : ℝ) * (n : ℝ)^2 / (precision p ε)^2⌉₊

lemma precision_ok (hp : 0 < p) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1) :
    0 < precision p ε ∧ precision p ε ≤ 1 ∧ (p : ℝ) * precision p ε = ε/8 := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold precision
  refine ⟨by have := hε.1; positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  field_simp
  ring

lemma draws_ok (hp : 0 < p) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1) :
    0 < draws p n ε ∧ 16 * (p : ℝ) * (n : ℝ)^2 ≤ (draws p n ε : ℝ) * precision p ε ^ 2 := by
  have hx := (precision_ok hp hε).1
  unfold draws
  exact ⟨Nat.ceil_pos.mpr (by positivity), (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)⟩

def asLaw {X : Type} [Fintype X] (μ : Chain.Law X) : Sampling.Law X :=
  ⟨μ.p,fun x => (μ.pos x).le,μ.total⟩

end AO.Estimator
