import AO.Ordered
import AO.Accuracy
import AO.GraphCone
import AO.GraphOracle
import AO.NbcCount

/-! The estimator as a function of an independence oracle and a fair
Boolean tape. Correctness concerns its rational output on the uniform
distribution over all tapes, including the unique tape in the exact cases. -/
noncomputable section
open scoped Classical
open Finset AO.Sampler AO.Orientation
namespace AO.Paper

abbrev Coins (p N T b : ℕ) := Fin p → Fin N → Fin T → Fin b → Bool

structure Experiment where
  p : ℕ
  N : ℕ
  T : ℕ
  b : ℕ
  out : Coins p N T b → ℕ × ℕ

theorem card_coins (p N T b : ℕ) :
    Fintype.card (Coins p N T b) = 2 ^ (p*N*T*b) := by
  simp only [Coins,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_mul]
  ring

def fraction {Ω : Type} [Fintype Ω] (out : Ω → ℕ × ℕ) (A ε : ℝ) : ℝ :=
  ((univ.filter fun t : Ω =>
    (1-ε)*A ≤ Input.value (out t) ∧ Input.value (out t) ≤ (1+ε)*A).card : ℝ) /
  Fintype.card Ω

def Correct (D : Experiment) (A ε : ℝ) : Prop :=
  (∀ t, 0 < (D.out t).2) ∧ 3/4 ≤ fraction D.out A ε

variable {E : Type} [Fintype E]

/-- The only source of ranks is the greedy scan of the input enumeration. -/
def rankOf (o : Order E) (I : Finset E → Bool) (A : Finset E) : ℕ :=
  (Rank.greedy I (o.elements.filter fun e => decide (e ∈ A))).card

theorem rankOf_eq (o : Order E) (M : Rank E) : rankOf o M.indepOracle = M.rk := by
  funext A
  have h : (o.elements.filter fun e => decide (e ∈ A)).toFinset = A := by
    ext e
    simp [o.ec]
  exact (M.greedy_spec _).2.2.trans (congrArg M.rk h)

/-- The oracle promise is used only to prove the rank axioms. -/
def fromOracle (o : Order E) (I : Finset E → Bool)
    (valid : ∃ M : Rank E, I = M.indepOracle) : Rank E where
  rk := rankOf o I
  empty := by obtain ⟨M,rfl⟩ := valid; rw [rankOf_eq]; exact M.empty
  mono := by obtain ⟨M,rfl⟩ := valid; rw [rankOf_eq]; exact M.mono
  step := by obtain ⟨M,rfl⟩ := valid; rw [rankOf_eq]; exact M.step
  span := by obtain ⟨M,rfl⟩ := valid; rw [rankOf_eq]; exact M.span

theorem fromOracle_eq (o : Order E) (M : Rank E) {I : Finset E → Bool}
    (hI : I = M.indepOracle) : fromOracle o I ⟨M,hI⟩ = M := by
  subst I
  have h := rankOf_eq o M
  cases M
  simp only [fromOracle,h]

def constant (z : ℕ) : Experiment := ⟨0,0,0,0,fun _ => (z,1)⟩

def sampled {p n : ℕ} (G : Input E p n) (a : ℕ) : Experiment :=
  let r := n+1
  let d := r*a
  let m := Fintype.card E
  ⟨p, restarts p r d, rounds p r m d, digits p r m d, G.output d⟩

def estimate (o : Order E) (M : Rank E) (u v : ℕ) : Experiment :=
  if hl : M.freeOfLoops univ then
    if h : 2 ≤ M.rk univ ∧ M.rk univ < Fintype.card E then
      let G : Input E (Fintype.card E - M.rk univ) (M.rk univ - 1) :=
        ⟨M,o,hl,by omega,by omega,by omega⟩
      sampled G (Accuracy.ceiling u v)
    else constant 1
  else constant 0

def algorithm (o : Order E) (I : Finset E → Bool)
    (valid : ∃ M : Rank E, I = M.indepOracle) (u v : ℕ) : Experiment :=
  estimate o (fromOracle o I valid) u v

omit [Fintype E] in
private lemma fraction_of_error {Ω : Type} [Fintype Ω] {A ε η : ℝ}
    {out : Ω → ℕ × ℕ} (hc : 0 < Fintype.card Ω)
    (h : (∑ t, Sampling.failure A η (Input.value (out t))) / (Fintype.card Ω : ℝ) ≤ 1/4)
    (ha : 0 ≤ A) (ht : η ≤ ε) : 3/4 ≤ fraction out A ε := by
  let good (t : Ω) := (1-ε)*A ≤ Input.value (out t) ∧ Input.value (out t) ≤ (1+ε)*A
  have hp : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast hc
  have hsum : (Fintype.card Ω : ℝ) ≤ ((univ.filter good).card : ℝ) +
      ∑ t, Sampling.failure A η (Input.value (out t)) := by
    have he : ((univ.filter good).card : ℝ) = ∑ t, if good t then (1:ℝ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [he,← sum_add_distrib,show (Fintype.card Ω:ℝ) = ∑ _ : Ω, (1:ℝ) by simp]
    apply sum_le_sum
    intro t _
    unfold Sampling.failure
    by_cases he : |Input.value (out t) - A| ≤ η * A
    · obtain ⟨hl,hr⟩ := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right ht ha))
      have gf : good t := by unfold good; constructor <;> linarith
      rw [if_pos gf,if_pos he,add_zero]
    · rw [if_neg he]; split <;> norm_num
  rw [div_le_iff₀ hp] at h
  change 3/4 ≤ ((univ.filter good).card : ℝ)/(Fintype.card Ω:ℝ)
  rw [le_div_iff₀ hp]
  linarith

private theorem constant_correct (z : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Correct (constant z) z ε := by
  refine ⟨fun _ => Nat.one_pos, fraction_of_error (η:=0) ?_ ?_ (Nat.cast_nonneg z) hε⟩
  · exact Fintype.card_pos
  · simp [constant,Sampling.failure,Input.value]

variable {u v : ℕ}

private theorem sampled_correct {p n : ℕ} (G : Input E p n)
    (hp : 0 < p) (hu : 0 < u) (hv : u ≤ v) :
    Correct (sampled G (Accuracy.ceiling u v)) (G.M.b univ) ((u:ℝ)/v) := by
  let a := Accuracy.ceiling u v
  have ha : 0 < a := Accuracy.positive hu hv
  have hd := Nat.mul_pos (Nat.succ_pos n) ha
  refine ⟨fun t => (G.output_ok _ hp hd t).2, ?_⟩
  exact fraction_of_error Fintype.card_pos (G.success a hp ha)
    (G.M.b_nonneg _) (by simpa only [one_div] using Accuracy.target hu hv)

private theorem estimate_correct (o : Order E) (M : Rank E)
    (hu : 0 < u) (hv : u ≤ v) :
    Correct (estimate o M u v) (M.b univ) ((u:ℝ)/v) := by
  have hε : (0:ℝ) ≤ (u:ℝ)/v := by positivity
  unfold estimate
  split
  next hl =>
    split
    next h =>
      exact sampled_correct _ (by omega) hu hv
    next h =>
      have one : M.b univ = 1 := by
        by_cases hr : 2 ≤ M.rk univ
        · apply M.b_free
          have hm := M.le_card univ
          rw [card_univ] at hm ⊢
          omega
        · exact M.low_rank hl (by omega)
      rw [one]
      simpa only [Nat.cast_one] using constant_correct 1 hε
  next hl =>
    unfold Rank.freeOfLoops at hl
    push_neg at hl
    obtain ⟨e,he,hne⟩ := hl
    have hb := M.le_card {e}
    rw [card_singleton] at hb
    rw [M.b_loop he (by omega)]
    simpa only [Nat.cast_zero] using constant_correct 0 hε

/-- The order defining broken circuits occurs only in the target count. -/
theorem nbc_correct (o : Order E) (I : Finset E → Bool)
    (M : Rank E) (hI : I = M.indepOracle)
    (order : E → ℕ) (ho : Function.Injective order) (hu : 0 < u) (hv : u ≤ v) :
    Correct (algorithm o I ⟨M,hI⟩ u v) (M.nbc univ order) ((u:ℝ)/v) := by
  rw [algorithm,fromOracle_eq o M hI,← M.b_eq_nbc univ order ho]
  exact estimate_correct o M hu hv

/-- Use the reachability test on the cone as the independence oracle. -/
theorem acyclic_orientations_correct {V : Type} [Fintype V]
    (o : Order (E ⊕ V)) (G : Graph V E) (hu : 0 < u) (hv : u ≤ v) :
    Correct (algorithm o (Cone.oracle G) ⟨Cone.mat G ∅,Cone.oracle_eq G⟩ u v)
      ((∑ t : E → Bool, if Acyclic G t then 1 else 0 : ℕ) : ℝ) ((u:ℝ)/v) := by
  rw [algorithm,fromOracle_eq o _ (Cone.oracle_eq G),← Cone.cone_count]
  exact estimate_correct o _ hu hv

end AO.Paper
