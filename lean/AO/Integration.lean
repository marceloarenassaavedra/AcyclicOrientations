import Mathlib.Data.Real.Archimedean
import AO.Stage
import AO.Confidence
import AO.ChainWarm

/-! The complete statistical estimate with the prescribed sample sizes.
The hypotheses are discharged for the rounded walk in AO.Ordered. -/
noncomputable section
open scoped Classical
open AO.Orientation AO.Sampling
namespace AO.Estimator

variable {p : ℕ} {V : Type} [Fintype V] (G : Graph V (Fin p))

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

lemma vertices (hg : Loopless G) (hp : 0 < p) : 2 ≤ Fintype.card V := by
  let e : Fin p := ⟨0,hp⟩
  haveI : Nontrivial V := ⟨G.tail e,G.head e,hg e⟩
  exact Fintype.one_lt_card

def asLaw {X : Type} [Fintype X] (μ : Chain.Law X) : Sampling.Law X :=
  ⟨μ.p,fun x => (μ.pos x).le,μ.total⟩

variable {Ω : Fin p → Type} [∀ i, Fintype (Ω i)]

/-- Confidence for any family of statistics realizing the deletion ratios. -/
theorem via_ratios (hg : Loopless G) (hp : 0 < p) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1)
    (μ : ∀ i, Chain.Law (Ω i)) (Q : ∀ i, Sampling.Law (Ω i)) (f : ∀ i, Ω i → ℝ)
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ (Fintype.card V : ℝ))
    (hmean : ∀ i, R G i = 1 - ∑ x, (μ i).p x * f i x)
    (htv : ∀ i, (∑ x, |(Q i).mass x - (μ i).p x|) ≤ precision p ε / Fintype.card V) :
    (experiment Q (draws p (Fintype.card V) ε)).avg
      (fun x => failure (count G) ε (answer f x)) ≤ 1/4 := by
  have hn := vertices G hg hp
  have hx := precision_ok hp hε
  have hd := draws_ok hp (show 0 < Fintype.card V by omega) hε
  exact confidence (fun i => asLaw (μ i)) Q f (R G) (count G) ε (precision p ε)
    (Fintype.card V) (by exact_mod_cast (show 0 < Fintype.card V by omega)) hd.1 hf htv
    (R_mem G hg) hmean (by exact_mod_cast count_pos G hg) (R_prod G hg) hε hx.1 hx.2.2.le hd.2

end AO.Estimator
