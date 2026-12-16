import AO.FlagContract

/-! A bijection of actual graphical flags with the event F₁={e}, and
the pointwise and mean identities for its computable correction. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation AO.Profiles
namespace AO.Flats.Contraction

variable {V E D : Type} [Fintype E] [Fintype D]
  {H : Graph V E} {K : Graph V D} (c : Contraction H K) {n : ℕ}

def liftLevels (x : Flag K n) : Fin (n+2) → Finset E :=
  Fin.cases ∅ (fun j => c.up (x.val j))

omit [Fintype E] in
lemma lift_succ (x : Flag K n) (j : Fin (n+1)) :
    c.liftLevels x j.succ = c.up (x.val j) := by simp [liftLevels]

omit [Fintype E] in
lemma lift_first (x : Flag K n) :
    c.liftLevels x (0 : Fin (n+1)).succ = {c.e} := by
  rw [lift_succ,x.property.1]
  simp [up]

def raiseFlag (hk : Loopless K) (x : Flag K n) : Flag H (n+1) := by
  refine ⟨c.liftLevels x,rfl,?_,?_⟩
  · change c.liftLevels x (Fin.last n).succ = _
    rw [lift_succ,x.property.2.1,up_univ]
  · intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨c.e,Finset.not_mem_empty _,?_⟩
      change c.liftLevels x (0 : Fin (n+1)).succ = close H (c.up ∅)
      rw [lift_succ,x.property.1,← c.up_close,close_empty K hk]
    | succ i =>
      obtain ⟨a,ha,he⟩ := x.property.2.2 i
      refine ⟨c.j a,?_,?_⟩
      · change c.j a ∉ c.liftLevels x i.castSucc.succ
        rwa [lift_succ,c.mem_up]
      · change c.liftLevels x i.succ.succ = close H (insert (c.j a) (c.liftLevels x i.castSucc.succ))
        rw [lift_succ,lift_succ,he,c.up_close,c.up_insert]

abbrev First (n : ℕ) := {x : Flag H (n+1) // x.val (0 : Fin (n+1)).succ = {c.e}}

omit [Fintype D] in
lemma mem_levels (x : c.First n) (j : Fin (n+1)) : c.e ∈ x.val.val j.succ := by
  induction j using Fin.induction with
  | zero => rw [x.property]; simp
  | succ i ih => exact (level_lt x.val i.succ).1 ih

def lowerFlag (x : c.First n) : Flag K n := by
  refine ⟨fun j => c.down (x.val.val j.succ),?_,?_,?_⟩
  · dsimp only
    rw [x.property]
    simp [down,c.miss]
  · change c.down (x.val.val (Fin.last (n+1))) = _
    simp [x.val.property.2.1,down]
  · intro i
    obtain ⟨b,hb,hb'⟩ := x.val.property.2.2 i.succ
    have hx := c.mem_levels x i.castSucc
    rcases c.cover b with rfl | ⟨a,rfl⟩
    · exact False.elim (hb hx)
    refine ⟨a,fun h => hb (mem_filter.mp h).2,?_⟩
    change c.down (x.val.val i.succ.succ) = close K (insert a (c.down (x.val.val i.castSucc.succ)))
    rw [hb',← c.down_up (close K _),c.up_close,c.up_insert,c.up_down hx]
    rfl

def flagEquiv (hk : Loopless K) (n : ℕ) : Flag K n ≃ c.First n where
  toFun x := ⟨c.raiseFlag hk x,c.lift_first x⟩
  invFun := c.lowerFlag
  left_inv x := by
    apply Subtype.ext
    funext j
    change c.down (c.liftLevels x j.succ) = _
    rw [lift_succ,down_up]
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

theorem prof_raise (hk : Loopless K) (x : Flag K n) :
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
    rw [lift_succ,lift_succ,c.up_card,c.up_card] at h
    have := delta_eq x i
    omega
  change (List.ofFn (delta z)).reverse = _
  rw [List.ofFn_succ,h0,hs,List.reverse_cons]
  rfl


/-- Evaluate exactly as in the algorithm. Test the bottom layer and
remove its single increment before multiplying the correction factors. -/
def value (z : Flag H (n+1)) : ℝ :=
  if z.val (0 : Fin (n+1)).succ = {c.e} then correction (profile z).dropLast else 0

lemma value_raise (hk : Loopless K) (x : Flag K n) :
    c.value (c.raiseFlag hk x) = correction (profile x) := by
  have h : (c.raiseFlag hk x).val (0 : Fin (n+1)).succ = {c.e} := c.lift_first x
  rw [value, if_pos h, prof_raise]
  simp

theorem weighted_value (hk : Loopless K) (n : ℕ) :
    ∑ z : Flag H (n+1), weight (profile z) * c.value z =
      ∑ x : Flag K n, weight (profile x) := by
  let f (z : Flag H (n+1)) := weight (profile z) * c.value z
  have hs : ∑ z : Flag H (n+1), f z = ∑ z : c.First n, f z.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun z : Flag H (n+1) =>
      z.val (0 : Fin (n+1)).succ = {c.e}) f]
    rw [sum_eq_zero (s := (univ : Finset {z : Flag H (n+1) //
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

theorem value_bounds (hk : Loopless K) (z : Flag H (n+1)) :
    0 ≤ c.value z ∧ c.value z ≤ ((n+1:ℕ) : ℝ) := by
  by_cases h : z.val (0 : Fin (n+1)).succ = {c.e}
  · obtain ⟨x,hx⟩ := (c.flagEquiv hk n).surjective ⟨z,h⟩
    have he : c.raiseFlag hk x = z := congrArg Subtype.val hx
    rw [← he,value_raise]
    simpa [profile_length] using correction_bounds (profile_good x)
  · rw [value, if_neg h]
    simp
    positivity

theorem value_mean (hk : Loopless K) (n : ℕ) [Nonempty (Flag H (n+1))] :
    ∑ z : Flag H (n+1), (prob H (n+1)).p z * c.value z =
      (∑ x : Flag K n, weight (profile x)) / ∑ z : Flag H (n+1), weight (profile z) := by
  change ∑ z : Flag H (n+1), weight (profile z) /
    (∑ w : Flag H (n+1), weight (profile w)) * c.value z = _
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div,weighted_value c hk n]

end AO.Flats.Contraction
