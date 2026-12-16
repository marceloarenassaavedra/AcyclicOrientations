import AO.Confidence

/-! Uniform experiments indexed by finite bit tapes. -/
noncomputable section
open scoped Classical
open Finset
namespace AO


structure Trial where
  tape : Type
  [finite : Fintype tape]
  bits : ℕ
  card : Fintype.card tape = 2^bits
  run : tape → ℝ

attribute [instance] Trial.finite

def Trial.constant (a : ℝ) : Trial := ⟨Unit,0,by simp,fun _ => a⟩
def Trial.error (D : Trial) (A ε : ℝ) :=
  (∑ u : D.tape, Sampling.failure A ε (D.run u)) / (Fintype.card D.tape : ℝ)

theorem Trial.constant_ok {a ε : ℝ} (ha : 0 ≤ a) (he : 0 < ε) :
    (Trial.constant a).error a ε = 0 := by
  simp [Trial.error, Trial.constant, Sampling.failure, mul_nonneg he.le ha]

theorem Trial.bad_tapes (D : Trial) (A ε : ℝ) :
    D.error A ε ≤ 1/4 ↔
    4 * (univ.filter fun u : D.tape => ε*A < |D.run u - A|).card ≤ 2^D.bits := by
  have he (u : D.tape) : Sampling.failure A ε (D.run u) =
      if ε*A < |D.run u - A| then (1:ℝ) else 0 := by
    unfold Sampling.failure
    split
    · next h => rw [if_neg (not_lt.mpr h)]
    · next h => rw [if_pos (lt_of_not_ge h)]
  unfold Trial.error
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,D.card,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast Iff.rfl

end AO
