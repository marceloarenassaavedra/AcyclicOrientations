import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Heat-bath chains on finite fibres

A state space can be any finite type, for instance the type of maximal flags.
At a site, the map `obs` records precisely the data held fixed during the
update. The proofs do not assume lumpability or a lower bound on fibre sizes.
-/

open Finset
open scoped Classical
noncomputable section

namespace AO.Chain

variable {Ω I Q : Type*} [Fintype Ω]

/-- A strictly positive probability vector. -/
structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ x, 0 < p x
  total : ∑ x, p x = 1

def normalize [Nonempty Ω] (w : Ω → ℝ) (hw : ∀ x, 0 < w x) : Law Ω :=
  have hp : 0 < ∑ x, w x := Finset.sum_pos (fun x _ => hw x) univ_nonempty
  { p := fun x => w x / ∑ y, w y
    pos := fun x => div_pos (hw x) hp
    total := by rw [← Finset.sum_div, div_self hp.ne'] }

/-- Action of a matrix on functions. -/
def act (K : Ω → Ω → ℝ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ y, K x y * f y

/-- Weighted real bilinear form. -/
def pair (μ : Law Ω) (f g : Ω → ℝ) : ℝ :=
  ∑ x, μ.p x * f x * g x

def mean (μ : Law Ω) (f : Ω → ℝ) : ℝ := ∑ x, μ.p x * f x

theorem pair_symm (μ : Law Ω) (f g : Ω → ℝ) : pair μ f g = pair μ g f := by
  unfold pair
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pair_nonneg (μ : Law Ω) (f : Ω → ℝ) : 0 ≤ pair μ f f := by
  apply Finset.sum_nonneg
  intro x _
  rw [mul_assoc, ← pow_two]
  exact mul_nonneg (μ.pos x).le (sq_nonneg _)

theorem mean_as_pair (μ : Law Ω) (f : Ω → ℝ) :
    mean μ f = pair μ (fun _ => 1) f := by
  simp only [mean, pair, mul_one]

structure Reversible (μ : Law Ω) (K : Ω → Ω → ℝ) : Prop where
  prob : ∀ x y, 0 ≤ K x y
  rows : ∀ x, ∑ y, K x y = 1
  balance : ∀ x y, μ.p x * K x y = μ.p y * K y x

variable {μ : Law Ω} {K : Ω → Ω → ℝ}

theorem Reversible.ones (hK : Reversible μ K) :
    act K (fun _ => 1) = fun _ => 1 := by
  funext x
  simp only [act, mul_one, hK.rows]

theorem Reversible.adjoint (hK : Reversible μ K) (f g : Ω → ℝ) :
    pair μ f (act K g) = pair μ (act K f) g := by
  unfold pair act
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  calc
    μ.p x * f x * (K x y * g y) = (μ.p x * K x y) * f x * g y := by ring
    _ = _ := by rw [hK.balance]; ring

theorem Reversible.stationary (hK : Reversible μ K) (f : Ω → ℝ) :
    mean μ (act K f) = mean μ f := by
  rw [mean_as_pair, hK.adjoint, hK.ones, ← mean_as_pair]

/-- Resampling on a fibre. -/
def mass (μ : Law Ω) (obs : Ω → Q) (q : Q) : ℝ :=
  ∑ y, if obs y = q then μ.p y else 0

def site (μ : Law Ω) (obs : Ω → Q) (x y : Ω) : ℝ :=
  (if obs y = obs x then μ.p y else 0) / mass μ obs (obs x)

theorem mass_pos (μ : Law Ω) (obs : Ω → Q) (x : Ω) :
    0 < mass μ obs (obs x) := by
  refine Finset.sum_pos' (fun y _ => ?_) ⟨x, mem_univ _, ?_⟩
  · split
    · exact (μ.pos y).le
    · exact le_rfl
  · simpa only [if_pos rfl] using μ.pos x

theorem site_reversible (μ : Law Ω) (obs : Ω → Q) :
    Reversible μ (site μ obs) := by
  constructor
  · intro x y
    unfold site
    exact div_nonneg (by split; exact (μ.pos y).le; exact le_rfl) (mass_pos μ obs x).le
  · intro x
    unfold site
    rw [← Finset.sum_div]
    exact div_self (mass_pos μ obs x).ne'
  · intro x y
    by_cases h : obs y = obs x
    · simp [site, h]
      ring
    · simp only [site, if_neg h, if_neg (Ne.symm h), zero_div, mul_zero]

theorem site_const_on_fibre (μ : Law Ω) (obs : Ω → Q) (f : Ω → ℝ)
    {x y : Ω} (h : obs y = obs x) :
    act (site μ obs) f y = act (site μ obs) f x := by
  simp only [act, site, h]

theorem site_projection (μ : Law Ω) (obs : Ω → Q) (f : Ω → ℝ) :
    act (site μ obs) (act (site μ obs) f) = act (site μ obs) f := by
  funext x
  let g := act (site μ obs) f
  change (∑ y, site μ obs x y * g y) = g x
  calc
    _ = ∑ y, site μ obs x y * g x := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : obs y = obs x
      · exact congrArg (site μ obs x y * ·) (site_const_on_fibre μ obs f h)
      · simp only [site, if_neg h, zero_div, zero_mul]
    _ = g x := by rw [← Finset.sum_mul, (site_reversible μ obs).rows, one_mul]

theorem site_energy (μ : Law Ω) (obs : Ω → Q) (f : Ω → ℝ) :
    pair μ f (act (site μ obs) f) =
      pair μ (act (site μ obs) f) (act (site μ obs) f) := by
  rw [← (site_reversible μ obs).adjoint, site_projection]

theorem site_residual (μ : Law Ω) (obs : Ω → Q) (f : Ω → ℝ) :
    ∑ x, μ.p x * (act (site μ obs) f x - f x)^2 =
      pair μ f f - pair μ f (act (site μ obs) f) := by
  let g := act (site μ obs) f
  have h : pair μ f g = pair μ g g := site_energy μ obs f
  calc
    _ = pair μ f f - 2 * pair μ f g + pair μ g g := by
      unfold pair
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [g]; ring
    _ = _ := by change _ = pair μ f f - pair μ f g; rw [h]; ring

variable [Fintype I] [Nonempty I]

def heat (μ : Law Ω) (obs : I → Ω → Q) (x y : Ω) : ℝ :=
  (∑ i, site μ (obs i) x y) / Fintype.card I

theorem heat_reversible (μ : Law Ω) (obs : I → Ω → Q) :
    Reversible μ (heat μ obs) := by
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · intro x y
    exact div_nonneg (Finset.sum_nonneg fun i _ => (site_reversible μ (obs i)).prob x y) hp.le
  · intro x
    unfold heat
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [(site_reversible μ _).rows, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact div_self hp.ne'
  · intro x y
    unfold heat
    rw [← mul_div_assoc, ← mul_div_assoc, Finset.mul_sum, Finset.mul_sum]
    exact congrArg (· / (Fintype.card I : ℝ)) <|
      Finset.sum_congr rfl fun i _ => (site_reversible μ (obs i)).balance x y

omit [Nonempty I] in
theorem pair_heat (μ : Law Ω) (obs : I → Ω → Q) (f g : Ω → ℝ) :
    pair μ f (act (heat μ obs) g) =
      (∑ i, pair μ f (act (site μ (obs i)) g)) / Fintype.card I := by
  unfold pair act heat
  simp only [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div, ← mul_div_assoc]
  rw [Finset.sum_comm (f := fun i x => μ.p x * f x * ∑ y, site μ (obs i) x y * g y)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, ← Finset.mul_sum]

omit [Nonempty I] in
theorem heat_psd (μ : Law Ω) (obs : I → Ω → Q) (f : Ω → ℝ) :
    0 ≤ pair μ f (act (heat μ obs) f) := by
  rw [pair_heat]
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (Nat.cast_nonneg _)
  rw [site_energy]
  exact pair_nonneg _ _

/-- The discrete Dirichlet identity for each finite positive law. -/
theorem heat_dirichlet (μ : Law Ω) (obs : I → Ω → Q) (f : Ω → ℝ) :
    (∑ i, ∑ x, μ.p x * (act (site μ (obs i)) f x - f x)^2) =
      (Fintype.card I : ℝ) * (pair μ f f - pair μ f (act (heat μ obs) f)) := by
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [site_residual, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
    nsmul_eq_mul, pair_heat]
  rw [mul_sub, mul_div_cancel₀ _ hp.ne']

end AO.Chain
