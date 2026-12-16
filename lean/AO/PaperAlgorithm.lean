import AO.Fpras

/-!
# Counting acyclic orientations, in the notation of Theorem 1.1

The input encodes the graph by two endpoint maps and enumerations
of the vertices and edges. The precision is a pair of natural numbers.
Operation counts refer to the table model specified in COST.md.
-/

open scoped Classical
open Finset AO.Orientation AO.Exec
namespace AO.Paper

/-- The pair returned by the program denotes this exact rational number. -/
def quotient (z : ℕ × ℕ) : ℚ := (z.1 : ℚ) / z.2

noncomputable section

lemma quotient_cast (z : ℕ × ℕ) : (quotient z : ℝ) = Ordered.value z := by
  simp [quotient,Ordered.value]

lemma interval_iff (x A ε : ℝ) :
    (1-ε)*A ≤ x ∧ x ≤ (1+ε)*A ↔ |x - A| ≤ ε*A := by
  rw [abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private lemma success_fraction {Ω : Type} [Fintype Ω] (z : Ω → ℕ × ℕ)
    {ε ε' A : ℝ} {bits : ℕ} (hA : 0 ≤ A) (ht : ε' ≤ ε)
    (hc : Fintype.card Ω = 2^bits)
    (hb : 4 * (univ.filter fun t => ε'*A < |Ordered.value (z t) - A|).card ≤ 2^bits) :
    (3:ℝ)/4 ≤ ((univ.filter fun t => (1-ε)*A ≤ (quotient (z t) : ℝ) ∧
        (quotient (z t) : ℝ) ≤ (1+ε)*A).card : ℝ) / Fintype.card Ω := by
  let good (t : Ω) := (1-ε)*A ≤ (quotient (z t) : ℝ) ∧ (quotient (z t) : ℝ) ≤ (1+ε)*A
  have hb' : 4 * (univ.filter fun t => ¬good t).card ≤ 2^bits := by
    refine le_trans ?_ hb
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro t ht'
    have h := (mem_filter.mp ht').2
    unfold good at h
    rw [quotient_cast,interval_iff] at h
    exact mem_filter.mpr ⟨mem_univ _,(mul_le_mul_of_nonneg_right ht hA).trans_lt
      (lt_of_not_ge h)⟩
  have hc' := filter_card_add_filter_neg_card_eq_card (s:=univ) good
  rw [card_univ] at hc'
  have h : 3 * Fintype.card Ω ≤ 4 * (univ.filter good).card := by omega
  have hpos : 0 < (Fintype.card Ω : ℝ) := by rw [hc]; positivity
  rw [div_le_div_iff₀ (by norm_num) hpos,mul_comm _ (4:ℝ)]
  exact_mod_cast h

/-- Theorem 1.1 for the enumerated input graph, including loops and
parallel edges. The target counts Boolean orientations without a directed
cycle. The numerator and denominator of the tolerance are input integers.
The polynomial bound refers to the explicit table cost model. -/
theorem acyclic_orientations_fpras :
    ∃ d : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (o : Runtime.Order V E) (G : Graph V E) (u v : ℕ), 0 < u → u ≤ v →
    let ε := (u : ℝ) / v
    let a := Accuracy.ceiling u v
    let B := (Fintype.card E + Fintype.card V + a + 2)^d
    let A : ℝ := ((∑ s : E → Bool, if Acyclic G s then 1 else 0 : ℕ) : ℝ)
    let z := Exec.run o G u v
    (a : ℝ) ≤ 1 + ε⁻¹ ∧
    Fintype.card (Coins o G a) = 2^coinCount o G a ∧
    coinCount o G a ≤ B ∧
    (3:ℝ)/4 ≤ ((univ.filter fun t => (1-ε)*A ≤ (quotient (z t) : ℝ) ∧
          (quotient (z t) : ℝ) ≤ (1+ε)*A).card : ℝ) / Fintype.card (Coins o G a) ∧
    ∀ t : Coins o G a,
      (evaluateMeter o G u v t).value = z t ∧
      0 < (z t).2 ∧ (z t).1.size ≤ B ∧ (z t).2.size ≤ B ∧
      (evaluateMeter o G u v t).ops ≤ B + 128 * (v.size + 2)^2 := by
  obtain ⟨d,h⟩ := Exec.fpras
  refine ⟨d,?_⟩
  intro V E _ _ _ o G u v hu hv ε a B A z
  obtain ⟨ha,_,_,hcard,hbits,hbad,hrun⟩ := h o G u v hu hv
  refine ⟨ha,hcard,hbits,?_,hrun⟩
  unfold A
  rw [← count_eq_acyclic]
  exact success_fraction z (Nat.cast_nonneg (count G)) (le_refl ε) hcard hbad


end
end AO.Paper
