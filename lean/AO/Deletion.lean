import AO.Matroid

/-! Deletion and contraction on restrictions. All subsets use the original
ground-set labels, including after a contraction. -/
noncomputable section
open scoped Classical
open Finset
namespace AO.Rank

variable {E : Type} (M : Rank E) {S : Finset E} {e f : E}

lemma b_empty : M.b ∅ = 1 := by simp [b, M.empty]

lemma b_congr {N : Rank E} (h : ∀ T ⊆ S, M.rk T = N.rk T) : M.b S = N.b S := by
  unfold b
  rw [h S Subset.rfl]
  congr 1
  exact sum_congr rfl fun T hT => by rw [h T (mem_powerset.mp hT)]

private lemma singleton_le_ins (e : E) (S : Finset E) :
    M.rk {e} ≤ M.rk (insert e S) :=
  M.mono (singleton_subset_iff.mpr (mem_insert_self _ _))

/-- Splitting the signed spanning sum according to membership of e. -/
private lemma split_sign (he : e ∉ S) :
    M.b (insert e S) = (if M.rk (insert e S) = M.rk S then M.b S else 0)
      + (-1 : ℝ) ^ (M.rk {e} + 1) * (M.contract e).b S := by
  rw [b, sum_powerset_insert he, mul_add]
  congr 1
  · by_cases hs : M.rk (insert e S) = M.rk S
    · rw [if_pos hs, hs, b]
    rw [if_neg hs]
    have hzero : ∀ T ∈ S.powerset, M.rk T ≠ M.rk (insert e S) := by
      intro T hT
      have hle := M.mono (mem_powerset.mp hT)
      have hle' := M.ins e S
      omega
    rw [sum_eq_zero (fun T ht => if_neg (hzero T ht)), mul_zero]
  · rw [b, mul_sum, mul_sum, mul_sum]
    apply sum_congr rfl
    intro T hT
    have ht : e ∉ T := not_mem_mono (mem_powerset.mp hT) he
    have h1 := M.singleton_le_ins e T
    have h2 := M.singleton_le_ins e S
    have heq : (M.contract e).rk T = (M.contract e).rk S ↔
        M.rk (insert e T) = M.rk (insert e S) := by
      simp only [contract]
      omega
    simp only [card_insert_of_not_mem ht, heq]
    split
    · rw [← pow_add, ← mul_assoc, ← pow_add, ← pow_add]
      congr 1
      simp only [contract]
      omega
    · simp

private lemma ins_loop (hn : M.rk {e} = 0) (T : Finset E) :
    M.rk (insert e T) = M.rk T :=
  M.span (empty_subset T) (by simpa [M.empty] using hn)

lemma b_loop (he : e ∈ S) (hn : M.rk {e} = 0) : M.b S = 0 := by
  have hc : (M.contract e).b (S.erase e) = M.b (S.erase e) := by
    apply b_congr
    intro T _
    simp [contract, hn, M.ins_loop hn T]
  have h := M.split_sign (not_mem_erase e S)
  rw [if_pos (M.ins_loop hn _), insert_erase he, hc, hn] at h
  simpa using h

lemma b_split (he : e ∉ S) (hn : M.rk {e} = 1) (h : M.rk (insert e S) = M.rk S) :
    M.b (insert e S) = M.b S + (M.contract e).b S := by
  rw [M.split_sign he, hn, if_pos h]
  norm_num

private lemma coloop_rank (h : M.rk (insert e S) ≠ M.rk S) {T : Finset E} (ht : T ⊆ S) :
    M.rk (insert e T) = M.rk T + 1 := by
  have hm : M.rk (insert e T) ≠ M.rk T := fun heq => h (M.span ht heq)
  have := M.ins e T
  have := M.step e T
  omega

lemma contract_coloop (h : M.rk (insert e S) ≠ M.rk S) :
    (M.contract e).b S = M.b S := by
  apply b_congr
  intro T hT
  simp [contract, M.coloop_rank h hT, show M.rk {e} = 1 by
    simpa [M.empty] using M.coloop_rank h (empty_subset S)]

lemma b_coloop (he : e ∉ S) (h : M.rk (insert e S) ≠ M.rk S) :
    M.b (insert e S) = M.b S := by
  have hn : M.rk {e} = 1 := by simpa [M.empty] using M.coloop_rank h (empty_subset S)
  rw [M.split_sign he, hn, if_neg h, M.contract_coloop h]
  norm_num

lemma b_free (h : M.rk S = S.card) : M.b S = 1 := by
  induction S using Finset.induction_on with
  | empty => exact M.b_empty
  | @insert x A hx ih =>
    rw [card_insert_of_not_mem hx] at h
    have := M.step x A
    have := M.le_card A
    rw [M.b_coloop hx (by omega)]
    exact ih (by omega)

lemma b_nonneg (S : Finset E) : 0 ≤ M.b S := by
  induction S using Finset.induction_on generalizing M with
  | empty => rw [M.b_empty]; exact zero_le_one
  | @insert x A hx ih =>
    by_cases h : M.rk (insert x A) = M.rk A
    · by_cases hn : M.rk {x} = 0
      · rw [M.b_loop (mem_insert_self _ _) hn]
      have h1 : M.rk {x} = 1 := by
        have ha := M.le_card {x}
        rw [card_singleton] at ha
        omega
      rw [M.b_split hx h1 h]
      exact add_nonneg (ih M) (ih (M.contract x))
    rw [M.b_coloop hx h]
    exact ih M

lemma b_pos (h : M.freeOfLoops S) : 0 < M.b S := by
  induction S using Finset.induction_on with
  | empty => rw [M.b_empty]; exact zero_lt_one
  | @insert x A hx ih =>
    have hp := ih (fun y hy => h y (mem_insert_of_mem hy))
    by_cases hs : M.rk (insert x A) = M.rk A
    · rw [M.b_split hx (h x (mem_insert_self _ _)) hs]
      exact add_pos_of_pos_of_nonneg hp ((M.contract x).b_nonneg A)
    rwa [M.b_coloop hx hs]

lemma b_parallel (he : e ∉ S) (hn : M.rk {e} = 1) (hf : f ∈ S)
    (hnf : M.rk {f} = 1) (hp : M.rk {e,f} = 1) : M.b (insert e S) = M.b S := by
  have hs := M.span (singleton_subset_iff.mpr hf) (hp.trans hnf.symm)
  rw [M.b_split he hn hs, (M.contract e).b_loop hf (by simp [contract, hp, hn]), add_zero]

end AO.Rank
