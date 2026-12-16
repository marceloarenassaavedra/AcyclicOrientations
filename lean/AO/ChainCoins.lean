import AO.ChainArithmetic

/-!
# Exact realization by finite uniform random words

For a sparse transition row, use the first rounded prefix strictly above
the random word. The explicit walk uses fresh blocks of bits at every step.
-/

open Finset
open scoped Classical
noncomputable section

namespace AO.Chain

variable {n q : ℕ} {p : Fin n → ℝ}

def threshold (p : Fin n → ℝ) (q j : ℕ) := ⌊(q:ℝ) * cumulative p j⌋₊

theorem threshold_mono (hp : ∀ i, 0 ≤ p i) (q : ℕ) : Monotone (threshold p q) := by
  intro j k hj
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i.val < j
  · rw [if_pos hi,if_pos (hi.trans_le hj)]
  · rw [if_neg hi]
    split
    · exact hp i
    · exact le_rfl

theorem threshold_end (ht : ∑ i, p i = 1) (q : ℕ) : threshold p q n = q := by
  simp [threshold,cumulative_end,ht]

theorem threshold_cover (ht : ∑ i, p i = 1) (u : Fin q) :
    ∃ j, j < n ∧ u.val < threshold p q (j+1) := by
  have hn : 0 < n := by
    by_contra! h
    have hn : n = 0 := by omega
    subst n
    simp at ht
  refine ⟨n-1,by omega,?_⟩
  rw [Nat.sub_add_cancel hn,threshold_end ht]
  exact u.isLt

def locate (ht : ∑ i, p i = 1) (u : Fin q) : Fin n :=
  ⟨Nat.find (threshold_cover ht u), (Nat.find_spec (threshold_cover ht u)).1⟩

theorem locate_iff (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (u : Fin q) (i : Fin n) :
    locate ht u = i ↔ threshold p q i.val ≤ u.val ∧ u.val < threshold p q (i.val+1) := by
  have h := threshold_cover ht u
  have hhi := (Nat.find_spec h).2
  constructor
  · rintro rfl
    refine ⟨?_,hhi⟩
    change threshold p q (Nat.find h) ≤ u.val
    by_cases hh : Nat.find h = 0
    · simp [hh,threshold,cumulative_zero]
    · have hn := (Nat.find_spec h).1
      have h' := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)] at h'
      exact le_of_not_gt fun hh' => h' ⟨by omega,hh'⟩
  · rintro ⟨hl,hu⟩
    apply Fin.ext
    apply le_antisymm (Nat.find_min' h ⟨i.isLt,hu⟩)
    by_contra! hlt
    exact (not_lt_of_ge hl) (hhi.trans_le (threshold_mono hp q hlt))

private theorem count_prefix {j : ℕ} (hj : j ≤ q) :
    ∑ u : Fin q, (if u.val < j then (1:ℝ) else 0) = j := by
  have he : (range q).filter (fun u => u < j) = range j := by
    ext x
    simp only [mem_filter,mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun u => if u < j then (1:ℝ) else 0),sum_boole,he,card_range]

theorem count_locate (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (q : ℕ) (i : Fin n) :
    (∑ u : Fin q, if locate ht u = i then (1:ℝ) else 0) / q = gridMass p q i := by
  have h₁ := threshold_mono hp q (Nat.le_succ i.val)
  have h₂ := (threshold_mono hp q i.isLt).trans_eq (threshold_end ht q)
  have he (u : Fin q) : (if locate ht u = i then (1:ℝ) else 0) =
    (if u.val < threshold p q (i.val+1) then 1 else 0) -
    (if u.val < threshold p q i.val then 1 else 0) := by
    simp only [locate_iff hp ht]
    by_cases h : u.val < threshold p q i.val
    · simp [h,h.trans_le h₁,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  simp_rw [he]
  rw [sum_sub_distrib,count_prefix h₂,count_prefix (h₁.trans h₂),sub_div]
  rfl

variable {Ω : Type*} [Fintype Ω]

theorem compressed_total {p : Ω → ℝ} (hp : ∀ y, 0 ≤ p y)
    (ht : ∑ y, p y = 1) (e : {y // 0 < p y} ≃ Fin n) :
    ∑ i, compressed p e i = 1 := by
  rw [positive_sum e p (fun y h => le_antisymm (le_of_not_gt h) (hp y))] at ht
  exact ht

def rowWord {p : Ω → ℝ} (hp : ∀ y, 0 ≤ p y)
    (ht : ∑ y, p y = 1) (e : {y // 0 < p y} ≃ Fin n) (u : Fin q) : Ω :=
  (e.symm (locate (compressed_total hp ht e) u)).val

theorem rowWord_law {p : Ω → ℝ} (hp : ∀ y, 0 ≤ p y)
    (ht : ∑ y, p y = 1) (e : {y // 0 < p y} ≃ Fin n) (q : ℕ) (y : Ω) :
    (∑ u : Fin q, if rowWord hp ht e u = y then (1:ℝ) else 0) / q = roundedRow p e q y := by
  by_cases h : 0 < p y
  · rw [roundedRow,dif_pos h]
    have he (u : Fin q) : rowWord hp ht e u = y ↔
        locate (compressed_total hp ht e) u = e ⟨y,h⟩ := by
      rw [← Equiv.symm_apply_eq]
      rw [Subtype.ext_iff]; rfl
    simp only [he]
    exact count_locate (fun i => (e.symm i).property.le) (compressed_total hp ht e) q _
  · have hh (u : Fin q) : rowWord hp ht e u ≠ y := by
      intro hy
      exact h (hy ▸ (show 0 < p (rowWord hp ht e u) from (e.symm _).property))
    simp [hh,roundedRow,h]

/-- A bit block of length b is an equiprobable word in Fin (2^b). -/
def bitWord (b : ℕ) : (Fin b → Bool) ≃ Fin (2^b) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

end AO.Chain

namespace AO.Profiles
open AO.Chain

variable {Ω I Q : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]

/-- The exact output of a site-mixture update may be found by comparing
the uniform integer to two integer quotients. This holds in any ordering
of the sparse row support. -/
theorem rowWord_integer (s : Ω → List ℕ) (hs : ∀ x, good (s x)) {m : ℕ}
    (he : ∀ x, (s x).sum ≤ m) (obs : I → Ω → Q) (x : Ω)
    (hsize : ∀ i, Fintype.card {y // obs i y = obs i x} ≤ m)
    {n b : ℕ} (e : {y // 0 < heat (law s hs) obs x y} ≃ Fin n)
    (u : Fin (2^b)) (i : Fin n) :
    let h := heat_reversible (law s hs) obs
    let d := rowDen s m obs x
    let a := prefixNum s m obs x (fun j => (e.symm j).val)
    rowWord (h.prob x) (h.rows x) e u = (e.symm i).val ↔
      2^b * a i.val / d ≤ u.val ∧ u.val < 2^b * a (i.val+1) / d := by
  intro h d a
  have heq (j : ℕ) : threshold (compressed (heat (law s hs) obs x) e) (2^b) j =
      2^b * a j / d := by
    unfold threshold
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (threshold_spec s hs he obs x hsize e j b).2.2
  rw [rowWord,← Subtype.ext_iff, e.symm.injective.eq_iff,
    locate_iff (p := compressed (heat (law s hs) obs x) e) (fun j => (e.symm j).property.le),heq,heq]

end AO.Profiles
