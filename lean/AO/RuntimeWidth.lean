import AO.RuntimeStage

/-! Intermediate integer widths. Since all site, row, and estimator
sums are of naturals, their partial sums are no larger than the totals.
Partial products of positive factors are bounded in the same way. -/
noncomputable section
open scoped Classical
open Finset AO.Flats AO.Orientation AO.Profiles AO.Algorithm.Arithmetic
namespace AO.Runtime

theorem factorial_width (m : ℕ) : m.factorial ≤ 2^(m^2) := by
  refine (Nat.factorial_le_pow m).trans ?_
  rw [sq,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem profile_width {l : List ℕ} {m : ℕ} (h : good l) (hm : l.sum ≤ m) :
    den l ≤ m.factorial ∧ num l ≤ m.factorial ∧ corrNum l ≤ (l.length+1)*m.factorial ∧
    tickets m l ≤ m.factorial ∧ corrTickets m l ≤ (l.length+1)*m.factorial := by
  have hd := Nat.le_of_dvd (Nat.factorial_pos m) (den_dvd h hm)
  have hq : 0 < m.factorial / den l := by
    have he := Nat.mul_div_cancel' (den_dvd h hm)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at he
    exact (Nat.factorial_pos m).ne he
  have hc := (corrTickets_spec h hm).2
  exact ⟨hd,(ratio_bounds h hm).2.1.trans hd,
    (Nat.le_mul_of_pos_right (corrNum l) hq).trans hc,
    (tickets_spec h hm).2.1,hc⟩

theorem workspace (p r m a : ℕ) :
    digits p r m a + rowBits m (r-1) + 1 ≤ width p r m a ∧
    resultBits p r (restarts p r a) + 1 ≤ width p r m a ∧
    stageBits p r (restarts p r a) + 1 ≤ width p r m a ∧
    probes r m + 1 ≤ width p r m a ∧
    rounds p r m a + restarts p r a + 1 ≤ width p r m a := by
  have hh : stageBits p r (restarts p r a) ≤ resultBits p r (restarts p r a) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold width
  omega

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {r : ℕ}
    (o : Order V E) (x : Flag G r) (hg : Loopless G)

lemma num_le_prefix (j : Fin (support o x).length) :
    sparseNum o x hg j ≤ sparsePrefix o x hg (support o x).length := by
  unfold sparsePrefix
  simp only [Fin.isLt,if_true]
  exact single_le_sum (fun i _ => Nat.zero_le (sparseNum o x hg i)) (mem_univ j)

variable [Nonempty (Fin (r-1))]

/-- All denominator products, row and ticket numerators, and both
threshold endpoints are computed using bounded operands. -/
theorem step_width (p a : ℕ) (i : Fin (r-1)) (j : Fin (support o x).length) (k : ℕ) :
    let m := Fintype.card E
    let b := digits p r m a
    let U := 2^width p r m a
    let d := sparseDen o x hg
    let s := sparseSite o x hg i
    let t := (ticketEval o x hg i j).value
    0 < s ∧ s ≤ baseDen o x hg ∧ baseDen o x hg ≤ d ∧ d < U ∧
    t ≤ s ∧ t * (baseDen o x hg / s) ≤ sparseNum o x hg j ∧
    sparseNum o x hg j ≤ d ∧ sparsePrefix o x hg k ≤ d ∧
    2^b * sparsePrefix o x hg k < U ∧ edge o x hg b k < U ∧ 2^b < U := by
  intro m b U d s t
  letI : Nonempty (Flag G r) := ⟨x⟩
  obtain ⟨hd,hd',hp,ht⟩ := width_bound o x hg k b
  have hb : 0 < baseDen o x hg := Nat.pos_of_mul_pos_right hd
  have hs : s ∣ baseDen o x hg := dvd_prod_of_mem (sparseSite o x hg) (mem_univ i)
  have hs' : 0 < s := Nat.pos_of_dvd_of_pos hs hb
  have hwt := (workspace p r m a).1
  have hsmall : rowBits m (r-1) ≤ width p r m a := by omega
  have he : sparseDen o x hg < U :=
    hd'.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hsmall)
  have he' : 2^b * sparsePrefix o x hg k < U :=
    ht.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_succ_le hwt))
  refine ⟨hs',Nat.le_of_dvd hb hs,Nat.le_mul_of_pos_right _ (Fin.pos i),
    he,?_,?_,?_,hp,he',(Nat.div_le_self _ _).trans_lt he',?_⟩
  · exact single_le_sum (fun z _ => Nat.zero_le
      (siteNum profile m (obs i) x (stateAt o x hg z))) (mem_univ j)
  · exact single_le_sum (fun v _ => Nat.zero_le
      (siteNum profile m (obs v) x (stateAt o x hg j) *
        (baseDen o x hg / sparseSite o x hg v))) (mem_univ i)
  · exact (num_le_prefix o x hg j).trans (width_bound o x hg _ b).2.2.1
  · exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by unfold b; omega)

end AO.Runtime

namespace AO.Runtime

variable {V : Type} [Fintype V] {p n : ℕ} (G : Graph V (Fin p))

/-- This includes the doubled correction sum in the saturating
subtraction, in addition to the clipped ratios and their products. -/
theorem answer_width (hp : 0 < p) (hn : Fintype.card V = n+1) (a m : ℕ) (ha : 0 < a)
    (i : Fin p) (z : (j : Fin p) → Fin (restarts p (n+1) a) → Algorithm.State G n j) :
    let U := 2^width p (n+1) m a
    2*meanNum G i (z i) < U ∧ ratioDen G (restarts p (n+1) a) < U ∧
    ratioNum G i (z i) < U ∧ 0 < resultDen G z ∧ resultDen G z ≤ resultNum G (restarts p (n+1) a) ∧
    resultNum G (restarts p (n+1) a) < U := by
  intro U
  let M := restarts p (n+1) a
  have hM : 0 < M := by unfold M restarts; positivity
  have hh := workspace p (n+1) m a
  have hw : 2^(stageBits p (n+1) M + 1) ≤ U :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hh.2.2.1
  have hw' : 2^stageBits p (n+1) M ≤ U :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_succ_le hh.2.2.1)
  obtain ⟨hu,hd,hr⟩ := stage_bits G hn i (z i)
  obtain ⟨_,hpos,hle,hnum⟩ := result_bits G hM hp hn z
  refine ⟨?_,hd.trans_le hw',hr.trans_le hw',hpos,hle,
    hnum.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_succ_le hh.2.1))⟩
  rw [pow_succ'] at hw
  exact (Nat.mul_lt_mul_of_pos_left hu (by decide : 0 < 2)).trans_le hw

end AO.Runtime
