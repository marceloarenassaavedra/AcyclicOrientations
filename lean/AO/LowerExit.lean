import AO.LowerFlag

/-! An update can leave a given side only via one exceptional
completion in the second fibre or one in the third. -/
noncomputable section
open scoped Classical
open Finset AO.Chain
namespace AO.Lower

variable {K : Type} [Field K] (c : Bool) (p : H K) (d : Dir K) (i : Bool)

lemma fibre_one (f : Flag K) (h : obs 0 f = obs 0 (inside c p d i)) :
    zone c f := by
  obtain ⟨⟨x,y,z⟩,hx,hz⟩ := f
  simp [obs,inside] at h
  obtain ⟨rfl,rfl⟩ := h
  rcases x with a|u <;> simp [pl] at hx <;> subst_vars
  · exact inside_zone _ p d true
  · exact inside_zone c _ d false

lemma fibre_two_first (f : Flag K) (h : obs 1 f = obs 1 (inside c p d true)) :
    zone c f := by
  obtain ⟨⟨x,y,z⟩,hx,hz⟩ := f
  simp [obs,inside,first] at h
  obtain ⟨rfl,rfl⟩ := h
  rcases y with _|⟨l|⟨a,u⟩⟩ <;> simp [pl,lt] at hx hz
  obtain ⟨_,hu⟩ := hz
  subst a
  have hd : through u d = through p d := Prod.ext rfl hu
  obtain ⟨j,hj⟩ := inside_zone c u d true
  refine ⟨j, hj.trans ?_⟩
  apply Subtype.ext
  simp [inside,hd,first]

lemma fibre_two_second (f : Flag K) (h : obs 1 f = obs 1 (inside c p d false))
    (hn : ¬zone c f) : f = side c p d := by
  obtain ⟨⟨x,y,z⟩,hx,hz⟩ := f
  simp [obs,inside,first] at h
  obtain ⟨rfl,rfl⟩ := h
  rcases y with _|⟨l|⟨a,u⟩⟩ <;> simp [pl,lt] at hx hz
  · subst l; rfl
  obtain ⟨rfl,hu⟩ := hz
  subst u
  exact (hn (inside_zone _ p d false)).elim

lemma fibre_three (f : Flag K) (h : obs 2 f = obs 2 (inside c p d i))
    (hn : ¬zone c f) : f = top c p i := by
  obtain ⟨⟨x,y,z⟩,hx,hz⟩ := f
  simp [obs,inside] at h
  obtain ⟨rfl,rfl⟩ := h
  rcases z with _|⟨u|⟨a,l⟩⟩ <;> simp [lt] at hz
  · subst u; rfl
  obtain ⟨rfl,hu⟩ := hz
  apply False.elim
  apply hn
  refine ⟨((p,l.1),i),Subtype.ext ?_⟩
  have ht : through p l.1 = l := Prod.ext rfl hu
  simp [sample,inside,ht]

variable [Fintype K]

lemma second_bound :
    escape (site (law K) (obs 1)) (zone c) (inside c p d false) ≤
      1 / (((q K : ℝ)+2)/2) := by
  apply (unique_exit (law K) (zone c) (obs 1) (fibre_two_second c p d)).trans
  apply site_bound (law K) (obs 1) (fun _ : Unit => inside c p d false)
    (fun _ _ _ => Subsingleton.elim _ _) _ _ (by positivity) (fun i => rfl)
  · rw [Fintype.card_unit,Nat.cast_one,one_mul,mass_side]
  · intro _
    simp [inside,side]
  · intro _; rfl

lemma third_bound :
    escape (site (law K) (obs 2)) (zone c) (inside c p d i) ≤
      1 / (2 * (q K : ℝ)) := by
  have hn := q2 (K := K)
  have hp : 0 < q K := by omega
  apply (unique_exit (law K) (zone c) (obs 2) (fibre_three c p d i)).trans
  refine site_bound (law K) (obs 2) (fun v : Dir K => inside c p v i) ?_ ?_ ?_
    (by positivity) (fun j => mass_inside c p j d i i) (mass_top c p d i)
  · intro j k h
    have h' := congrArg Subtype.val h
    simp [inside,through] at h'
    exact h'.1
  · intro _
    simp [inside,top]
  · intro _; rfl

lemma paired_exit :
    (q K : ℝ) * (escape (walk K) (zone c) (inside c p d false) +
      escape (walk K) (zone c) (inside c p d true)) < 1 := by
  rw [walk,escape_heat,escape_heat,
    no_exit (law K) (zone c) (obs 0) (fibre_one c p d false),
    no_exit (law K) (zone c) (obs 0) (fibre_one c p d true),
    no_exit (law K) (zone c) (obs 1) (fibre_two_first c p d)]
  have hq : (0:ℝ) < q K := by exact_mod_cast (show 0 < q K from lt_of_lt_of_le (by decide) q2)
  have he := (le_div_iff₀ (by positivity)).mp (second_bound c p d)
  have ht i := (le_div_iff₀ (by positivity)).mp (third_bound c p d i)
  have he' : (q K : ℝ) * escape (site (law K) (obs 1)) (zone c) (inside c p d false) < 2 := by
    by_contra! h
    have hp := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) h) hq.le
    nlinarith only [hp,h,he]
  linarith only [he',ht false,ht true]

end AO.Lower
