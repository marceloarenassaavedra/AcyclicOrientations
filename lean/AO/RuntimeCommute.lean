import AO.RuntimeUniform
import AO.DirectTilt

/-! Non-neighboring levels of a graphical flag have independent sets
of completions under uniform resampling. The two mixed rates are constant
across the opposite fibres. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation AO.Flats AO.Chain
namespace AO.Direct

variable {V E : Type} [Fintype E] {G : Graph V E} {r : ℕ}
  {i j : Fin (r-1)} {x y : Flag G r}

def Far (i j : Fin (r-1)) := i.val+1 < j.val ∨ j.val+1 < i.val
lemma Far.symm (h : Far i j) : Far j i := Or.symm h

abbrev Slice (j : Fin (r-1)) (x : Flag G r) := {z : Flag G r // obs j z = obs j x}

private lemma uniform_base {X Y : Type} [Fintype X] (obs' : Fin (r-1) → X → Y)
    (j : Fin (r-1)) (f : X → ℝ) (x : X) :
    plain obs' j f x = (∑ z : {z // obs' j z = obs' j x}, f z.val) /
      (Fintype.card {z // obs' j z = obs' j x} : ℝ) := by
  rw [plain_apply]
  have he := Fintype.sum_subtype_add_sum_subtype (fun z => obs' j z = obs' j x)
    (fun z => if obs' j z = obs' j x then f z else 0)
  rw [← he]
  have hz : (∑ z : {z : X // ¬ obs' j z = obs' j x},
      if obs' j z.val = obs' j x then f z.val else 0) = 0 := sum_eq_zero fun z _ => if_neg z.property
  rw [hz,add_zero]
  congr 1
  · exact sum_congr rfl fun z _ => if_pos z.property
  · rw [Fintype.card_subtype]

private def coreFin {X Y : Type} [Fintype X] (obs' : Fin (r-1) → X → Y) (j : Fin (r-1)) (x : X) :
    Fintype {z : X // obs' j z = obs' j x} := inferInstance

private lemma uniform_explicit {X Y : Type} [Fintype X] (obs' : Fin (r-1) → X → Y)
    (j : Fin (r-1)) (f : X → ℝ) (x : X) (hfin : Fintype {z // obs' j z = obs' j x}) :
    letI := hfin
    plain obs' j f x = (∑ z : {z // obs' j z = obs' j x}, f z.val) /
      (Fintype.card {z // obs' j z = obs' j x} : ℝ) := by
  have e : hfin = coreFin obs' j x := Subsingleton.elim _ _
  subst hfin
  exact uniform_base obs' j f x

lemma uniform_slice (j : Fin (r-1)) (f : Flag G r → ℝ) (x : Flag G r) :
    plain obs j f x = (∑ z : Slice j x, f z.val) / (Fintype.card (Slice j x) : ℝ) :=
  uniform_explicit obs j f x (inferInstanceAs (Fintype (Slice j x)))

def splice (h : Far i j) (hy : obs i y = obs i x) (z : Slice j x) : Slice j y := by
  let F (k : Fin (r+1)) := if k.val = j.val+1 then z.val.val k else y.val k
  have rest (k : Fin (r+1)) (hk : k.val ≠ j.val+1) : F k = y.val k := if_neg hk
  have near (k : Fin (r+1)) (hk : j.val ≤ k.val) (hk' : k.val ≤ j.val+2) :
      F k = z.val.val k := by
    by_cases ht : k.val = j.val+1
    · exact if_pos ht
    rw [rest k ht,obs_eq hy _ (by unfold Far at h; omega),obs_eq z.property _ ht]
  have hv : Valid G F := by
    refine ⟨(rest _ (by simp)).trans y.property.1,
      (rest _ (by simp; omega)).trans y.property.2.1,?_⟩
    intro k
    by_cases hk : k.val = j.val ∨ k.val = j.val+1
    · rw [near _ (by simp;omega) (by simp;omega),near _ (by simp;omega) (by simp;omega)]
      exact z.val.property.2.2 k
    · rw [rest _ (by simp;omega),rest _ (by simp;omega)]
      exact y.property.2.2 k
  refine ⟨⟨F,hv⟩,?_⟩
  funext k
  simp only [obs]
  split
  · rfl
  next hk => exact rest _ hk

lemma splice_inverse (h : Far i j) (hy : obs i y = obs i x) (z : Slice j x) :
    splice h hy.symm (splice h hy z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change (if k.val = j.val+1 then (if k.val = j.val+1 then z.val.val k else y.val k)
    else x.val k) = z.val.val k
  by_cases hk : k.val = j.val+1
  · rw [if_pos hk,if_pos hk]
  · rw [if_neg hk]
    exact (obs_eq z.property _ hk).symm

def square (h : Far i j) (hy : obs i y = obs i x) : Slice j x ≃ Slice j y :=
  ⟨splice h hy,splice h hy.symm,splice_inverse h hy,splice_inverse h hy.symm⟩

lemma square_symm (h : Far i j) (y : Slice i x) (z : Slice j x) :
    (square h y.property z).val = (square h.symm z.property y).val := by
  apply Subtype.ext
  funext k
  change (if k.val = j.val+1 then z.val.val k else y.val.val k) =
    (if k.val = i.val+1 then y.val.val k else z.val.val k)
  unfold Far at h
  by_cases hk : k.val = j.val+1
  · rw [if_pos hk,if_neg (by omega)]
  · rw [if_neg hk]
    split
    · rfl
    next hk' => rw [obs_eq y.property k hk',obs_eq z.property k hk]

lemma slice_sum (h : Far i j) (y : Slice i x) (f : Flag G r → ℝ) :
    plain obs j f y.val = (∑ z : Slice j x, f (square h y.property z).val) /
      (Fintype.card (Slice j x) : ℝ) := by
  rw [uniform_slice,← (square h y.property).sum_comp (fun z => f z.val),
    Fintype.card_congr (square h y.property)]

theorem commutation (h : Far i j) (f : Flag G r → ℝ) :
    plain obs i (plain obs j f) = plain obs j (plain obs i f) := by
  funext z
  rw [uniform_slice,uniform_slice j]
  simp_rw [fun y : Slice i z => slice_sum h y f,fun y : Slice j z => slice_sum h.symm y f]
  simp_rw [← sum_div, div_div]
  rw [sum_comm, mul_comm]
  simp_rw [square_symm h]

lemma far_rate (h : Far i j) (hy : obs i x = obs i y) : rate j x = rate j y := by
  unfold Far at h
  rw [rate,rate,delta,delta,
    obs_eq hy (left j).succ (by simp [left]; omega),
    obs_eq hy (left j).castSucc (by simp [left]; omega),
    obs_eq hy (right j).succ (by simp [right]; omega),
    obs_eq hy (right j).castSucc (by simp [right]; omega)]
  rfl

variable [Nonempty (Flag G r)]
theorem tilted_weighted (G : Graph V E) (r : ℕ) [Nonempty (Flag G r)] :
    Weighted (TiltLaw G r) obs rate (plain obs) :=
  plain_weighted _ _ _ rate_pos (fun i _ _ h => rate_const i h)

theorem far_nonneg (i j : Fin (r-1)) (h : i.val + 1 < j.val) (f : Flag G r → ℝ) :
    0 ≤ pair (TiltLaw G r) (diff rate (plain obs) i f) (diff rate (plain obs) j f) :=
  (tilted_weighted G r).nonadjacent (fun _ _ => far_rate (i:=i) (j:=j) (.inl h))
    (fun _ _ => far_rate (i:=j) (j:=i) (.inr h)) f (commutation (.inl h) f)

end AO.Direct
