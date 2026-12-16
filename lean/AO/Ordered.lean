import AO.ChainEstimator
import AO.Finite
import AO.RuntimeDraw

/-! The algorithm with explicit local enumeration and only natural-number
budgets. Any order for the vertices and edges works. The output is a pair
of natural numbers representing the rational estimate. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation AO.Flats AO.Algorithm AO.Algorithm.Arithmetic
open AO.Runtime AO.Sampling
namespace AO.Ordered

variable {V : Type} [Fintype V] {p n : ℕ} (G : Graph V (Fin p))
    (hg : Simple G) (hp : 0 < p) (hn : Fintype.card V = n+1)
    (o : ∀ i : Fin p, Order (Option V) (Option (Fin (p-(i.val+1))) ⊕ V))
    (start : ∀ i, State G n i) (a : ℕ)

abbrev Word (a n : ℕ) (i : Fin p) :=
  Fin (rounds p (n+1) (size G i) a) → Fin (digits p (n+1) (size G i) a) → Bool

abbrev Tape (a n : ℕ) :=
  ∀ i : Fin p, Fin (restarts p (Fintype.card V) a) → Word G a n i

def bits (a : ℕ) :=
  ∑ i : Fin p, restarts p (Fintype.card V) a *
    (digits p (Fintype.card V) (size G i) a * rounds p (Fintype.card V) (size G i) a)

include hn in
lemma tape_card : Fintype.card (Tape G a n) = 2 ^ bits G a := by
  unfold Tape bits
  rw [Fintype.card_pi,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rw [hn]
  simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_mul]
  rw [mul_comm (restarts _ _ _)]

def one (i : Fin p) : Word G a n i → State G n i :=
  walk (o i) (loopless_stage G hg i) (digits p (n+1) (size G i) a)
    (start i) (rounds p (n+1) (size G i) a)

def sampled (u : Tape G a n) :=
  fun i j => one G hg o start a i (u i j)

def output (u : Tape G a n) : ℕ × ℕ :=
  (resultNum G (restarts p (Fintype.card V) a), resultDen G (sampled G hg o start a u))

def value (x : ℕ × ℕ) := (x.1 : ℝ) / x.2

def lawAt (hp : 0 < p) (hn : Fintype.card V = n+1) (o : ∀ i : Fin p,
    Order (Option V) (Option (Fin (p-(i.val+1))) ⊕ V)) (start : ∀ i, State G n i)
    (a : ℕ) (i : Fin p) : Sampling.Law (State G n i) :=
  letI := sites_exist G hg hp hn
  letI := inhabited G hg (totals G hg hn) i
  Runtime.law (o i) (loopless_stage G hg i) (digits p (n+1) (size G i) a)
    (start i) (rounds p (n+1) (size G i) a)

include hp hn in
theorem word_freq (i : Fin p) (y : State G n i) :
    freq (one G hg o start a i) y = (lawAt G hg hp hn o start a i).mass y := by
  letI := sites_exist G hg hp hn
  letI := inhabited G hg (totals G hg hn) i
  exact walk_freq (o i) (loopless_stage G hg i) _ (start i) _ y

theorem acc {a : ℕ} (ha : 0 < a) : 0 < (a:ℝ)⁻¹ ∧ (a:ℝ)⁻¹ ≤ 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast ha)⟩

include hp hn in
theorem close_law (ha : 0 < a) (i : Fin p) :
    (∑ y, |(lawAt G hg hp hn o start a i).mass y - (targetLaw G hg hn i).p y|) ≤
    Estimator.precision p (a:ℝ)⁻¹ / Fintype.card V := by
  letI := sites_exist G hg hp hn
  letI := inhabited G hg (totals G hg hn) i
  have hr := Estimator.vertices G hg.1 hp
  rw [hn] at hr
  have hm : 1 ≤ size G i := by rw [size_eq]; omega
  have hgap := Discrete.flag_gap (loopless_stage G hg i) hr
  have h : Chain.Gap (prob (H G i) (n+1)) (Chain.heat (prob (H G i) (n+1)) obs)
      (factor (size G i) (n+1)) := by
    rw [Runtime.factor,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact hgap
  have e := Runtime.precision (o i) (loopless_stage G hg i) hp hr ha hm (start i)
    (start_bound G hg (totals G hg hn) hn i (start i)) h
  exact e.trans (le_of_eq (by rw [hn]))

include hp hn hg in
theorem reps_pos (ha : 0 < a) : 0 < restarts p (Fintype.card V) a := by
  have h := Estimator.vertices G hg.1 hp
  have hr : 0 < Fintype.card V := by omega
  unfold restarts
  positivity

include hp hn in
theorem output_ok (ha : 0 < a) (u : Tape G a n) :
    let z := output G hg o start a u
    value z = answer (X G n) (sampled G hg o start a u) ∧
    0 < z.2 ∧ z.2 ≤ z.1 ∧ z.1 < 2^resultBits p (n+1) (restarts p (Fintype.card V) a) := by
  have hh := result_bits G (reps_pos G hg hp hn a ha) hp hn (sampled G hg o start a u)
  exact ⟨hh.1.symm,hh.2⟩

include hp hn in
theorem success (ha : 0 < a) :
    (∑ u : Tape G a n, Sampling.failure (count G) (a:ℝ)⁻¹ (value (output G hg o start a u))) /
      (Fintype.card (Tape G a n) : ℝ) ≤ 1/4 := by
  let L := lawAt G hg hp hn o start a
  have hf := freq_restarts (one G hg o start a) L (word_freq G hg hp hn o start a)
    (restarts p (Fintype.card V) a)
  have h := Estimator.via_ratios G hg.1 hp (acc ha) (targetLaw G hg hn)
    L (X G n) (fun i z => (φ G i).value_bounds
      (loopless_ccone _ (contract_B_loopless G hg i)) z |>.imp_right
        (fun t => t.trans_eq (by rw [hn])))
    (expected G hg (totals G hg hn)) (close_law G hg hp hn o start a ha)
  rw [← restart_eq hp ha] at h
  have he (u : Tape G a n) := (output_ok G hg hp hn o start a ha u).1
  simp_rw [he]
  exact (avg_freq _ _ hf (fun x => Sampling.failure (count G) (a:ℝ)⁻¹ (answer (X G n) x))).trans_le h

end AO.Ordered
