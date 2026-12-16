import AO.General
import AO.ExecRun
import AO.RuntimeWidth

/-! Certificates for the executable integer estimator on arbitrary finite
multigraphs, using the same bits as the metered computation. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation AO.Algorithm AO.Runtime
namespace AO.Exec

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (o : Runtime.Order V E) (F : Graph V E) (a : ℕ)

def coinCount :=
  ∑ i : Fin (q o F), restarts (q o F) (Fintype.card V) a *
    (digits (q o F) ((Fintype.card V - 1)+1) (size (input o F) i) a *
     rounds (q o F) ((Fintype.card V - 1)+1) (size (input o F) i) a)

theorem card_coins : Fintype.card (Coins o F a) = 2^coinCount o F a := by
  unfold Coins Ordered.Tape coinCount
  rw [Fintype.card_pi,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  simp only [Ordered.Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_mul]
  rw [mul_comm (restarts _ _ _)]

private lemma stage_bits (p r m a : ℕ) :
    restarts p r a * (digits p r m a * rounds p r m a) ≤ stageCost p r m a := by
  have hb : digits p r m a ≤ updateOps r m (digits p r m a) := by
    unfold updateOps selectOps
    omega
  have hw : 1 ≤ charge (width p r m a) := by
    unfold charge
    exact Nat.succ_le_of_lt (by positivity)
  apply le_trans _ (Nat.le_mul_of_pos_left _ hw)
  unfold stageOps
  apply le_trans _ (Nat.le_add_left _ _)
  apply Nat.mul_le_mul_left
  rw [mul_comm (digits _ _ _ _)]
  unfold repOps
  exact (Nat.mul_le_mul_left _ hb).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem coin_bound : coinCount o F a ≤ poly (Fintype.card E) (Fintype.card V) a := by
  by_cases hv : Fintype.card V = 0
  · simp [coinCount,hv,restarts]
  have hn : Fintype.card V - 1 + 1 = Fintype.card V := by omega
  refine le_trans ?_ (total_bound (q_le o F) (size (input o F))
    (fun i => by rw [size_eq]; omega))
  apply le_trans _ (Nat.le_add_left _ _)
  unfold coinCount
  rw [hn]
  exact sum_le_sum (fun i _ => stage_bits _ _ _ _)

private lemma vertex_count (h : Loopless F) (hp : 0 < q o F) :
    Fintype.card V = (Fintype.card V - 1)+1 := by
  have := Estimator.vertices _ (input_simple o F h).1 hp
  omega

def trial : Trial := ⟨Coins o F a,coinCount o F a,card_coins o F a,
  fun t => Ordered.value (estimate o F a t)⟩

theorem trial_error (ha : 0 < a) :
    (trial o F a).error (count F) (a:ℝ)⁻¹ ≤ 1/4 := by
  unfold Trial.error
  simp only [trial]
  by_cases h : Loopless F
  · have hl := (loopless_iff o F).mpr h
    by_cases hp : 0 < q o F
    · have hn := vertex_count o F h hp
      simp only [estimate,if_pos hl,if_pos hp,dif_pos hn]
      have hc := core_success o (input o F) a hn (input_simple o F h) hp ha
      rw [input_count] at hc
      exact hc
    · letI : IsEmpty (Fin (q o F)) := ⟨fun i => hp (Nat.zero_lt_of_lt i.isLt)⟩
      have hc := (input_count o F).symm.trans (count_no_edges _)
      simp [estimate,hl,hp,Sampling.failure,hc,Ordered.value, show (0:ℝ) ≤ (a:ℝ)⁻¹ by positivity]
  · have hl := mt (loopless_iff o F).mp h
    simp [estimate,hl,Sampling.failure,count_of_not_loopless _ h,Ordered.value]

def metered (t : Coins o F a) : Meter (ℕ × ℕ) :=
  if h : Loopless F then
    if hp : 0 < q o F then
      Runtime.run (input o F) (input_simple o F h) (stageOrder o)
        (start o (input o F) (input_simple o F h) (vertex_count o F h hp)) a t (Fintype.card E)
    else ⟨(1,1),totalCost (Fintype.card E) (Fintype.card V) a⟩
  else ⟨(0,1),totalCost (Fintype.card E) (Fintype.card V) a⟩

theorem metered_spec (ha : 0 < a) (t : Coins o F a) :
    (metered o F a t).value = estimate o F a t ∧
    0 < (estimate o F a t).2 ∧
    (metered o F a t).ops ≤ poly (Fintype.card E) (Fintype.card V) a := by
  by_cases h : Loopless F
  · have hl := (loopless_iff o F).mpr h
    by_cases hp : 0 < q o F
    · have hn := vertex_count o F h hp
      have hg := input_simple o F h
      have H := run_bound (input o F) hg hn (stageOrder o)
        (start o _ hg hn) a t (Fintype.card E) (q_le o F)
      simp only [metered,dif_pos h,dif_pos hp,estimate,if_pos hl,if_pos hp,dif_pos hn,
        core_eq o _ _ _ hg]
      exact ⟨H.1,(Ordered.output_ok _ hg hp hn _ _ a ha t).2.1,H.2⟩
    · simp [metered,h,hp,estimate,hl,poly]
  · have hl := mt (loopless_iff o F).mp h
    simp [metered,h,estimate,hl,poly]

end AO.Exec
