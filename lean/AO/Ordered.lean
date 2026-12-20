import AO.ChainEstimator
import AO.Ratio
import AO.SamplerDraw
import AO.FlagGap

/-! Independent restarts from a computed flag. All stages use the original
label type, so that the tape dimensions can be set before the first walk. -/
noncomputable section
open scoped Classical
open Finset AO.Flats AO.Sampler AO.Sampling
namespace AO.Input

variable {E : Type} [Fintype E] {p n : ℕ} (G : Input E p n) (a : ℕ)

abbrev Word (_G : Input E p n) (a : ℕ) :=
  Fin (rounds p (n+1) (Fintype.card E) a) → Fin (digits p (n+1) (Fintype.card E) a) → Bool

abbrev Tape := Fin p → Fin (restarts p (n+1) a) → G.Word a

def one (i : Fin p) : G.Word a → G.State i :=
  walk (G:=G.H i) G.o (G.loop i.val : Loopless (G.H i)) (digits p (n+1) (Fintype.card E) a)
    (G.start i) (rounds p (n+1) (Fintype.card E) a)
def sampled (u : G.Tape a) := fun i j => G.one a i (u i j)
def output (u : G.Tape a) : ℕ × ℕ :=
  (G.resultNum (restarts p (n+1) a), G.resultDen (G.sampled a u))
def value (x : ℕ × ℕ) := (x.1 : ℝ) / x.2

def lawAt (i : Fin p) : Sampling.Law (G.State i) :=
  letI : Nonempty (Fin (n+1-1)) := ⟨⟨0,by have := G.sites; omega⟩⟩
  letI := G.states i
  Sampler.law G.o (G.loop i.val : Loopless (G.H i)) (digits p (n+1) (Fintype.card E) a)
    (G.start i) (rounds p (n+1) (Fintype.card E) a)

theorem word_freq (i : Fin p) (y : G.State i) :
    freq (G.one a i) y = (G.lawAt a i).mass y := by
  letI : Nonempty (Fin (n+1-1)) := ⟨⟨0,by have := G.sites; omega⟩⟩
  letI := G.states i
  exact walk_freq (G:=G.H i) G.o (G.loop i.val : Loopless (G.H i)) _ (G.start i) _ y

theorem close_law (hp : 0 < p) (ha : 0 < a) (i : Fin p) :
    (∑ y, |(G.lawAt a i).mass y - (G.target i).p y|) ≤
    Estimator.precision p (a:ℝ)⁻¹ / (n+1:ℕ) := by
  letI : Nonempty (Fin (n+1-1)) := ⟨⟨0,by have := G.sites; omega⟩⟩
  letI := G.states i
  have hm : 1 ≤ Fintype.card E := by rw [G.size]; omega
  have hl : Loopless (G.H i) := G.loop i.val
  have h : Chain.Gap (prob (G.H i) (n+1)) (Chain.heat (prob (G.H i) (n+1)) obs)
      (factor (Fintype.card E) (n+1)) := by
    rw [Sampler.factor,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact Discrete.flag_gap hl G.sites
  exact Sampler.precision G.o hl hp G.sites ha hm (G.start i) (G.start_bound i (G.start i)) h

theorem output_ok (hp : 0 < p) (ha : 0 < a) (u : G.Tape a) :
    let z := G.output a u
    value z = answer (n+1:ℕ) G.X (G.sampled a u) ∧
    0 < z.2 := by
  have hh := G.result_spec (M:=restarts p (n+1) a) (by unfold restarts; positivity)
    (G.sampled a u)
  exact ⟨hh.1.symm,hh.2⟩

theorem acc {a : ℕ} (ha : 0 < a) : 0 < (a:ℝ)⁻¹ ∧ (a:ℝ)⁻¹ ≤ 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast ha)⟩

theorem success (hp : 0 < p) (ha : 0 < a) :
    let d := (n+1)*a
    (∑ u : G.Tape d, Sampling.failure (G.M.b univ) (a:ℝ)⁻¹ (value (G.output d u))) /
      (Fintype.card (G.Tape d) : ℝ) ≤ 1/4 := by
  intro d
  have hd : 0 < d := Nat.mul_pos (Nat.succ_pos _) ha
  let ξ := Estimator.precision p (d:ℝ)⁻¹
  have hx := Estimator.precision_ok hp (acc hd)
  have hs := Estimator.draws_ok hp (Nat.succ_pos n) (acc hd)
  have hb : (p:ℝ) * (((n+1:ℕ):ℝ) * ξ) ≤ (a:ℝ)⁻¹ / 4 := by
    rw [mul_left_comm,show (p:ℝ)*ξ = _ from hx.2.2]
    dsimp [d]
    rw [Nat.cast_mul,mul_inv,← mul_div_assoc,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  have hf := freq_restarts (G.one d) (G.lawAt d) (G.word_freq d) (restarts p (n+1) d)
  have h := confidence (fun i => Estimator.asLaw (G.target i)) (G.lawAt d) G.X G.R
    (G.M.b univ) (a:ℝ)⁻¹ ξ (n+1:ℕ) (by positivity) hs.1 G.X_bounds (G.close_law d hp hd)
    G.R_bounds G.expected (G.M.b_pos G.hl) G.product (acc ha) hx.1 hb hs.2
  rw [← restart_eq hp hd] at h
  simp_rw [fun u => (G.output_ok d hp hd u).1]
  exact (avg_freq _ _ hf (fun x => Sampling.failure (G.M.b univ) (a:ℝ)⁻¹
    (answer (n+1:ℕ) G.X x))).trans_le h

end AO.Input
