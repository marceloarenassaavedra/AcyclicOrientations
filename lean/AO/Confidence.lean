import AO.Estimation

/-! Finite product distribution for all restarted samples, and an error
event with mass at most 1/4. The distributions at distinct stages can live
on different state spaces. -/
open Finset
open scoped Classical
noncomputable section
namespace AO.Sampling

variable {p M : ℕ} {Ω : Fin p → Type} [∀ i, Fintype (Ω i)]

def experiment (Q : ∀ i, Law (Ω i)) (M : ℕ) :
    Law ((i : Fin p) → Fin M → Ω i) :=
  Law.independent (T := fun i => Fin M → Ω i) (fun i => (Q i).iid M)

def answer (n : ℝ) (f : ∀ i, Ω i → ℝ) (x : (i : Fin p) → Fin M → Ω i) : ℝ :=
  1 / ∏ i, clip n (1 - Law.sampleMean M (f i) (x i))

def failure (A ε : ℝ) (Y : ℝ) := if |Y-A| ≤ ε * A then (0 : ℝ) else 1

/-- The expected total squared error of all stages. -/
theorem total_mse (Q : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ) (n : ℝ)
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ n) (hM : 0 < M) :
    (experiment Q M).avg (fun x =>
      ∑ i, (Law.sampleMean M (f i) (x i) - (Q i).avg (f i))^2) ≤
      (p : ℝ) * (n^2 / (M : ℝ)) := by
  let g (i : Fin p) (x : Fin M → Ω i) :=
    (Law.sampleMean M (f i) x - (Q i).avg (f i))^2
  rw [Law.avg_sum (experiment Q M) (fun i x => g i (x i))]
  calc
    _ ≤ ∑ _i : Fin p, n^2 / (M : ℝ) := by
      apply sum_le_sum
      intro i _
      rw [experiment, Law.marginal (fun j => (Q j).iid M) g i]
      exact (Q i).mse (f i) n (hf i) hM
    _ = _ := by simp

/-- From stationary expectation, mixing precision, and telescoping to relative
accuracy. All independent restarts are integrated over explicitly. -/
theorem confidence (P Q : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ)
    (R : Fin p → ℝ) (A ε ξ n : ℝ)
    (hn : 0 < n) (hM : 0 < M)
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ n)
    (htv : ∀ i, (∑ x, |(Q i).mass x - (P i).mass x|) ≤ ξ/n)
    (hR : ∀ i, 1/n ≤ R i ∧ R i ≤ 1)
    (hmean : ∀ i, R i = 1 - (P i).avg (f i))
    (hA : 0 < A) (htel : (∏ i, R i) * A = 1)
    (hε : 0 < ε ∧ ε ≤ 1) (hξ : 0 < ξ) (hbudget : (p : ℝ)*(n*ξ) ≤ ε/4)
    (hs : 16 * (p : ℝ) * n^2 ≤ (M : ℝ) * ξ^2) :
    (experiment Q M).avg (fun x => failure A ε (answer n f x)) ≤ 1/4 := by
  let D (i : Fin p) (x : Fin M → Ω i) :=
    Law.sampleMean M (f i) x - (Q i).avg (f i)
  have bias (i : Fin p) : |(Q i).avg (f i) - (P i).avg (f i)| ≤ ξ/2 := by
    apply ((Q i).bias (P i) (f i) n (hf i)).trans
    apply (mul_le_mul_of_nonneg_right (htv i) (show 0 ≤ n/2 by positivity)).trans
    apply le_of_eq
    field_simp
  have point (x : (i : Fin p) → Fin M → Ω i) :
      failure A ε (answer n f x) * ((ξ/2)^2) ≤ ∑ i, (D i (x i))^2 := by
    by_cases hgood : ∀ i, |D i (x i)| ≤ ξ/2
    · have hsuc : |answer n f x - A| ≤ ε * A := by
        apply product_accuracy R (fun i => clip n (1 - Law.sampleMean M (f i) (x i)))
          A ε ξ n hn hε hξ.le hbudget (fun i => (hR i).1) (fun i => le_max_left _ _) _ hA htel
        intro i
        apply (clip_dist (hR i).1).trans
        rw [hmean, sub_sub_sub_cancel_left, abs_sub_comm]
        exact (abs_sub_le _ ((Q i).avg (f i)) _).trans
          ((add_le_add (hgood i) (bias i)).trans (by linarith))
      rw [failure, if_pos hsuc, zero_mul]
      exact sum_nonneg fun _ _ => sq_nonneg _
    · push_neg at hgood
      obtain ⟨i, hi⟩ := hgood
      have u : (ξ/2)^2 ≤ D i (x i) ^2 :=
        (sq_le_sq.mpr (by rw [abs_of_pos (show 0 < ξ/2 by positivity)]; exact hi.le))
      have v := single_le_sum (f := fun j => D j (x j)^2)
          (fun _ _ => sq_nonneg _) (mem_univ i)
      have hw : failure A ε (answer n f x) ≤ 1 := by unfold failure; split <;> norm_num
      exact (mul_le_of_le_one_left (sq_nonneg _) hw).trans (u.trans v)
  have h := (experiment Q M).avg_le point
  rw [Law.avg_mul _ (fun x => failure A ε (answer n f x))] at h
  have hx : (0:ℝ) < (ξ/2)^2 := by positivity
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  apply (mul_le_mul_right hx).mp
  apply (h.trans (total_mse Q f n hf hM)).trans
  rw [← mul_div_assoc, div_le_iff₀ hm]
  linarith

end AO.Sampling
