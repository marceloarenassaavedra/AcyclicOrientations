import AO.ExecCorrect

/-! The combined statement for the executable estimator with rational
precision. The operation bound refers to the declared table RAM tariffs
of AO.Runtime, with the same result on every random tape. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation AO.Algorithm AO.Algorithm.Arithmetic AO.Runtime
namespace AO.Exec

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (o : Runtime.Order V E) (F : Graph V E) (a : ℕ)

private lemma sizes_bound (p P r a : ℕ) (hp : p ≤ P) :
    resultBits p r (restarts p r a) + 1 ≤ poly P r a := by
  have hh := (workspace p r (r+P) a).2.1
  have hw := width_mono (r:=r) (a:=a) hp (le_refl (r+P))
  apply (hh.trans hw).trans
  unfold poly totalCost
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
  unfold charge
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
  exact (Nat.le_succ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)

theorem output_sizes (ha : 0 < a) (t : Coins o F a) :
    (estimate o F a t).1.size ≤ poly (Fintype.card E) (Fintype.card V) a ∧
    (estimate o F a t).2.size ≤ poly (Fintype.card E) (Fintype.card V) a := by
  let P := Fintype.card E
  let r := Fintype.card V
  have hb := sizes_bound (q o F) P r a (q_le o F)
  have h1 : 1 ≤ poly P r a := by omega
  by_cases h : Loopless F
  · have hl := (loopless_iff o F).mpr h
    by_cases hp : 0 < q o F
    · have hn : Fintype.card V = (Fintype.card V - 1)+1 := by
        have := Estimator.vertices _ (input_simple o F h).1 hp
        omega
      have hg := input_simple o F h
      simp only [estimate,if_pos hl,if_pos hp,dif_pos hn,core_eq o _ _ _ hg]
      obtain ⟨_,_,hle,hlt⟩ := Ordered.output_ok (input o F) hg hp hn (stageOrder o)
        (start o _ hg hn) a ha t
      have hw : resultBits (q o F) ((Fintype.card V - 1) + 1)
          (restarts (q o F) (Fintype.card V) a) ≤ poly P r a := by
        rw [← hn]
        exact (Nat.le_succ _).trans hb
      exact ⟨(Nat.size_le.mpr hlt).trans hw,(Nat.size_le.mpr (hle.trans_lt hlt)).trans hw⟩
    · simpa only [estimate,hl,if_true,if_neg hp,Nat.size_one,and_self] using h1
  · have hl := mt (loopless_iff o F).mp h
    simpa [estimate,hl] using h1

variable {u v : ℕ}

theorem bad_coins (hu : 0 < u) (hv : u ≤ v) :
    4 * (univ.filter fun t : Coins o F (Accuracy.ceiling u v) =>
      (u:ℝ)/v * count F < |Ordered.value (run o F u v t) - count F|).card ≤
        2^coinCount o F (Accuracy.ceiling u v) := by
  let k := Accuracy.ceiling u v
  have ha : 0 < k := (Accuracy.bounds hu hv).1
  have hh := ((trial o F k).bad_tapes _ _).mp (trial_error o F k ha)
  refine le_trans ?_ hh
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro t ht
  have ht' := (mem_filter.mp ht).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa only [one_div] using
    (Accuracy.bad_event hu hv (Nat.cast_nonneg (α:=ℝ) (count F)) ht')

/-- Allow four word operations for the conversion to reciprocal accuracy:
read the input words, add, subtract one, and divide. -/
def conversion (v : ℕ) := 4 * charge (v.size + 1)

def evaluateMeter (u v : ℕ) (t : Coins o F (Accuracy.ceiling u v)) : Meter (ℕ × ℕ) :=
  let z := metered o F (Accuracy.ceiling u v) t
  ⟨z.value,z.ops + conversion v⟩

/-- The exponent is independent of the graph, its ordering, the requested
accuracy and the random tape. The last summand in the cost bound accounts
for the input bit length of the rational accuracy. -/
theorem fpras :
    ∃ d : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (o : Runtime.Order V E) (F : Graph V E) (u v : ℕ), 0 < u → u ≤ v →
    let a := Accuracy.ceiling u v
    let B := (Fintype.card E + Fintype.card V + a + 2)^d
    (a:ℝ) ≤ 1 + ((u:ℝ)/v)⁻¹ ∧
    (v + u - 1).size ≤ v.size + 1 ∧ u.size ≤ v.size ∧
    Fintype.card (Coins o F a) = 2^coinCount o F a ∧ coinCount o F a ≤ B ∧
    4 * (univ.filter fun t : Coins o F a =>
      (u:ℝ)/v * count F < |Ordered.value (run o F u v t) - count F|).card ≤
        2^coinCount o F a ∧
    ∀ t : Coins o F a, (evaluateMeter o F u v t).value = run o F u v t ∧
      0 < (run o F u v t).2 ∧ (run o F u v t).1.size ≤ B ∧
      (run o F u v t).2.size ≤ B ∧
      (evaluateMeter o F u v t).ops ≤ B + 128 * (v.size + 2)^2 := by
  obtain ⟨d,hd⟩ := poly_degree
  refine ⟨d,?_⟩
  intro V E _ _ _ o F u v hu hv a B
  have ha : 0 < a := (Accuracy.bounds hu hv).1
  have hp := hd (Fintype.card E) (Fintype.card V) a
  have hs := Accuracy.sizes hu hv (Nat.size_le.mp (le_refl v.size))
  refine ⟨Accuracy.cost hu v,hs.1,hs.2.2.1,card_coins o F a,
    (coin_bound o F a).trans hp,bad_coins o F hu hv,fun t => ?_⟩
  obtain ⟨he,hpos,hops⟩ := metered_spec o F a ha t
  obtain ⟨h₁,h₂⟩ := output_sizes o F a ha t
  refine ⟨he,hpos,h₁.trans hp,h₂.trans hp,?_⟩
  have hc : conversion v = 128 * (v.size + 2)^2 := by
    unfold conversion charge
    ring
  exact Nat.add_le_add (hops.trans hp) hc.le

end AO.Exec
