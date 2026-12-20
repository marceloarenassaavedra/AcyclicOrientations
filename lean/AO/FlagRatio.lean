import AO.FlagContract

/-! A bijection of actual matroid flags with the event F₁={e}, and
the pointwise and mean identities for its computable correction. -/
noncomputable section
open scoped Classical
open Finset AO.Profiles
namespace AO.Flats.Contraction

variable {E : Type} [Fintype E] (c : Contraction E) {n : ℕ}

def liftLevels (x : Flag c.K n) : Fin (n+2) → Finset E :=
  Fin.cases ∅ (fun j => c.up (x.val j))

lemma lift_succ (x : Flag c.K n) (j : Fin (n+1)) :
    c.liftLevels x j.succ = c.up (x.val j) := by simp [liftLevels]

lemma lift_first (x : Flag c.K n) :
    c.liftLevels x (0 : Fin (n+1)).succ = {c.e} := by
  rw [lift_succ,x.property.1]
  simp [up]

def raiseFlag (hk : Loopless c.K) (x : Flag c.K n) : Flag c.H (n+1) := by
  refine ⟨c.liftLevels x,rfl,?_,?_⟩
  · change c.liftLevels x (Fin.last n).succ = _
    rw [lift_succ,x.property.2.1]; rfl
  · intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨c.e,Finset.not_mem_empty _,?_⟩
      change c.liftLevels x (0 : Fin (n+1)).succ = close c.H (c.up ∅)
      rw [lift_succ,x.property.1,← c.up_close (empty_subset _),close_empty c.K hk]
    | succ i =>
      obtain ⟨a,ha,he⟩ := x.property.2.2 i
      have hs : insert a (x.val i.castSucc) ⊆ c.S :=
        (subset_close c.K _).trans (he ▸ level_sub x i.succ)
      have hne : a ≠ c.e := fun h => c.miss (hs (h ▸ mem_insert_self _ _))
      refine ⟨a,?_,?_⟩
      · change a ∉ c.liftLevels x i.castSucc.succ
        simp [lift_succ,up,hne,ha]
      · change c.liftLevels x i.succ.succ = close c.H (insert a (c.liftLevels x i.castSucc.succ))
        rw [lift_succ,lift_succ,he,c.up_close hs,up,up,insert_comm]

abbrev First (n : ℕ) := {x : Flag c.H (n+1) // x.val (0 : Fin (n+1)).succ = {c.e}}

lemma mem_levels (x : c.First n) (j : Fin (n+1)) : c.e ∈ x.val.val j.succ := by
  induction j using Fin.induction with
  | zero => rw [x.property]; simp
  | succ i ih => exact (level_lt x.val i.succ).1 ih

def lowerFlag (x : c.First n) : Flag c.K n := by
  refine ⟨fun j => c.down (x.val.val j.succ),?_,?_,?_⟩
  · dsimp only
    rw [x.property]
    simp [down,c.miss]
  · change c.down (x.val.val (Fin.last (n+1))) = _
    rw [x.val.property.2.1]; exact c.down_up (Subset.refl _)
  · intro i
    obtain ⟨b,hb,hb'⟩ := x.val.property.2.2 i.succ
    have hx := c.mem_levels x i.castSucc
    have hne : b ≠ c.e := fun h => hb (h ▸ hx)
    have hs : x.val.val i.succ.succ ⊆ insert c.e c.S := level_sub x.val _
    have hh : insert b (c.down (x.val.val i.castSucc.succ)) ⊆ c.S := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · rw [hb'] at hs
        exact (mem_insert.mp (hs (subset_close _ _ (mem_insert_self _ _)))).resolve_left hne
      · exact (mem_insert.mp (show a ∈ insert c.e c.S from
          level_sub x.val _ (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
    refine ⟨b,fun h => hb (mem_erase.mp h).2,?_⟩
    change c.down (x.val.val i.succ.succ) = close c.K (insert b (c.down (x.val.val i.castSucc.succ)))
    rw [hb',← c.down_up (close_sub c.K hh),c.up_close hh]
    rw [up,insert_comm c.e b,show insert c.e (c.down _) = _ from c.up_down hx]
    rfl

def flagEquiv (hk : Loopless c.K) (n : ℕ) : Flag c.K n ≃ c.First n where
  toFun x := ⟨c.raiseFlag hk x,c.lift_first x⟩
  invFun := c.lowerFlag
  left_inv x := by
    apply Subtype.ext
    funext j
    change c.down (c.liftLevels x j.succ) = _
    rw [lift_succ,c.down_up (level_sub x j)]
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    cases j using Fin.cases with
    | zero => exact x.val.property.1.symm
    | succ j =>
      change c.liftLevels (c.lowerFlag x) j.succ = _
      rw [lift_succ]
      exact c.up_down (c.mem_levels x j)

theorem prof_raise (hk : Loopless c.K) (x : Flag c.K n) :
    profile (c.raiseFlag hk x) = profile x ++ [1] := by
  let z := c.raiseFlag hk x
  have h0 : delta z 0 = 1 := by
    change (c.liftLevels x (0 : Fin (n+1)).succ \ (∅ : Finset E)).card = 1
    rw [lift_first]
    simp
  have hs : (fun i : Fin n => delta z i.succ) = delta x := by
    funext i
    have h := delta_eq z i.succ
    change delta z i.succ + (c.liftLevels x i.castSucc.succ).card =
      (c.liftLevels x i.succ.succ).card at h
    rw [lift_succ,lift_succ,c.up_card (level_sub x _),c.up_card (level_sub x _)] at h
    have := delta_eq x i
    omega
  change (List.ofFn (delta z)).reverse = _
  rw [List.ofFn_succ,h0,hs,List.reverse_cons]
  rfl

/-- Evaluate exactly as in the algorithm. Test the bottom layer and
remove its single increment before multiplying the correction factors. -/
def value (z : Flag c.H (n+1)) : ℝ :=
  if z.val (0 : Fin (n+1)).succ = {c.e} then correction (profile z).dropLast else 0

lemma value_raise (hk : Loopless c.K) (x : Flag c.K n) :
    c.value (c.raiseFlag hk x) = correction (profile x) := by
  have h : (c.raiseFlag hk x).val (0 : Fin (n+1)).succ = {c.e} := c.lift_first x
  rw [value, if_pos h, prof_raise]
  simp

theorem weighted_value (hk : Loopless c.K) (n : ℕ) :
    ∑ z : Flag c.H (n+1), weight (profile z) * c.value z =
      ∑ x : Flag c.K n, weight (profile x) := by
  let f (z : Flag c.H (n+1)) := weight (profile z) * c.value z
  have hs : ∑ z : Flag c.H (n+1), f z = ∑ z : c.First n, f z.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun z : Flag c.H (n+1) =>
      z.val (0 : Fin (n+1)).succ = {c.e}) f]
    rw [sum_eq_zero (s := (univ : Finset {z : Flag c.H (n+1) //
      ¬z.val (0 : Fin (n+1)).succ = {c.e}})) (f := fun z => f z.val),add_zero]
    intro z _
    unfold f
    rw [value, if_neg z.property,mul_zero]
  refine hs.trans ?_
  symm
  apply Fintype.sum_equiv (c.flagEquiv hk n)
  intro x
  change _ = weight (profile (c.raiseFlag hk x)) * c.value (c.raiseFlag hk x)
  rw [value_raise,prof_raise,shift (profile_good x)]

end AO.Flats.Contraction
