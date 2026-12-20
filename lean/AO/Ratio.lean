import AO.Statistic
import AO.NbcFlags
import AO.Integration

/-! Estimating the effect of a deletion by observing a single flag.
This includes the case in which the contraction has a loop. -/
noncomputable section
open scoped Classical
open Finset AO.Flats AO.Profiles
namespace AO
variable {E : Type} [Fintype E] {p n : ℕ}

theorem Flats.Contraction.total (c : Contraction E) (J : Minor E) (heq : c.H = J)
    (hr : J.mat.rk J.top = n+1) (hg : Loopless J) :
    (∑ z : Flag J (n+1), weight (profile z) *
      (if z.val (0 : Fin (n+1)).succ = {c.e} then correction (profile z).dropLast else 0))
    = (c.M.contract c.e).b c.S := by
  subst J
  change ∑ z : Flag c.H (n+1), weight (profile z) * c.value z = _
  have hn : c.M.rk {c.e} = 1 := hg _ (mem_insert_self _ _)
  by_cases hk : Loopless c.K
  · have hr' : c.K.mat.rk c.K.top = n := by
      change c.M.rk (insert c.e c.S) = n+1 at hr
      simp only [Contraction.K,Rank.contract,hr,hn,Nat.add_sub_cancel]
    rw [c.weighted_value hk, Nbc.flag_sum c.K hk hr']
    rfl
  unfold Loopless Rank.freeOfLoops at hk
  push_neg at hk
  obtain ⟨f,hf,hf'⟩ := hk
  have hz : (c.M.contract c.e).rk {f} = 0 := by
    have ha := c.K.mat.le_card {f}
    rw [card_singleton] at ha
    change c.K.mat.rk {f} = 0
    omega
  change f ∈ c.S at hf
  rw [(c.M.contract c.e).b_loop hf hz]
  apply sum_eq_zero
  intro z _
  have hne : z.val (0 : Fin (n+1)).succ ≠ {c.e} := by
    intro eq
    have hc := flat_closed hg z (0 : Fin (n+1)).succ
    rw [eq] at hc
    have hsub : ({c.e} : Finset E) ⊆ c.H.top := singleton_subset_iff.mpr (mem_insert_self _ _)
    have hm : f ∈ close c.H {c.e} := by
      refine (mem_close c.H hsub).mpr ⟨mem_insert_of_mem hf,?_⟩
      change c.M.rk (insert f {c.e}) = c.M.rk {c.e}
      change c.M.rk (insert f (insert c.e ∅)) = _
      rw [insert_comm]
      change c.M.rk (insert c.e {f}) = _
      change c.M.rk (insert c.e {f}) - c.M.rk {c.e} = 0 at hz
      have := c.M.mono (show ({c.e} : Finset E) ⊆ insert c.e {f} from
        singleton_subset_iff.mpr (mem_insert_self _ _))
      omega
    have eq' : f = c.e := mem_singleton.mp (hc.le hm)
    exact c.miss (eq' ▸ hf)
  rw [Contraction.value,if_neg hne,mul_zero]

namespace Input
variable (G : Input E p n)
def R (i : Fin p) := G.M.b (G.S (i.val+1)) / G.M.b (G.S i.val)
def target (i : Fin p) := @prob E _ (G.H i) (n+1) (G.states i)

theorem split_count (i : Fin p) :
    G.M.b (G.S i.val) = G.M.b (G.S (i.val+1)) +
      ((G.cut i).M.contract (G.cut i).e).b (G.cut i).S := by
  have he := G.info i
  have hh := G.M.b_split (not_mem_erase (G.label i) (G.S i.val))
    (G.hl _ (mem_univ _)) ((congrArg G.M.rk (insert_erase he.1)).trans he.2.symm)
  rw [insert_erase he.1] at hh
  rw [G.next_eq]
  exact hh

theorem expected (i : Fin p) :
    G.R i = 1 - ∑ z, (G.target i).p z * G.X i z := by
  have ht := (G.cut i).total (G.H i) (G.full i) (n:=n) (G.sizes i.isLt.le).1 (G.loop i.val)
  have ha := Nbc.flag_sum (G.H i) (r:=n+1) (G.loop i.val) (G.sizes i.isLt.le).1
  have hx : ∑ z : G.State i, weight (profile z) * G.X i z =
      ((G.cut i).M.contract (G.cut i).e).b (G.cut i).S := ht
  change G.R i = 1 - ∑ z : G.State i, weight (profile z) /
    (∑ w : G.State i, weight (profile w)) * G.X i z
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div,hx,ha]
  change G.M.b (G.S (i.val+1)) / G.M.b (G.S i.val) = 1 - _ / G.M.b (G.S i.val)
  have hp := G.M.b_pos (G.loop i.val)
  field_simp
  linarith [G.split_count i]

theorem X_bounds (i : Fin p) (z : G.State i) :
    0 ≤ G.X i z ∧ G.X i z ≤ ((n+1:ℕ):ℝ) := by
  have hg : good (profile z).dropLast :=
    fun a ha => profile_good z a ((profile z).dropLast_subset ha)
  have h := correction_bounds hg
  rw [List.length_dropLast,profile_length,Nat.add_sub_cancel] at h
  rw [X]
  split
  · simpa using h
  · exact ⟨le_rfl,Nat.cast_nonneg _⟩

theorem R_bounds (i : Fin p) : 1 / ((n+1:ℕ):ℝ) ≤ G.R i ∧ G.R i ≤ 1 := by
  have he := G.info i
  have hh := G.M.b_bound (not_mem_erase (G.label i) (G.S i.val))
    ((congrArg G.M.rk (insert_erase he.1)).trans he.2.symm)
  rw [insert_erase he.1,he.2,(G.sizes i.isLt.le).1,← G.next_eq i] at hh
  have hp := G.M.b_pos (G.loop i.val)
  rw [R,div_le_div_iff₀ (by positivity) hp,div_le_iff₀ hp,one_mul,mul_comm]
  refine ⟨hh,?_⟩
  exact (le_add_of_nonneg_right (((G.cut i).M.contract (G.cut i).e).b_nonneg _)).trans_eq
    (G.split_count i).symm

theorem product : (∏ i, G.R i) * G.M.b univ = 1 := by
  have h := Sampling.telescope (p:=p) (fun j => G.M.b (G.S j)) (fun i _ => G.M.b_pos (G.loop i))
  refine h.trans (G.M.b_free ?_)
  obtain ⟨ha,hb⟩ := G.sizes (le_refl p)
  have := G.size
  omega

theorem start_bound (i : Fin p) (x : G.State i) :
    1 ≤ ((Fintype.card E : ℝ)^(n+1))^2 * (G.target i).p x := by
  letI := G.states i
  have hm : 1 ≤ Fintype.card E := by rw [G.size]; omega
  apply warm profile profile_good hm profile_length
    (fun y => (profile_sum y).le.trans (card_le_univ _)) _ x
  calc
    _ ≤ ∑ _ : G.State i, (1:ℝ) := by
      refine sum_le_sum fun y _ => ?_
      obtain ⟨h1,h2,_⟩ := ratio_bounds (profile_good y) (profile_sum y).le
      have hd : 0 < (den (profile y):ℝ) := by exact_mod_cast (h1.trans h2)
      rw [weight_ratio,div_le_one hd]
      exact_mod_cast h2
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact_mod_cast Flats.card_le (G.H i) (n+1)
end Input
end AO
