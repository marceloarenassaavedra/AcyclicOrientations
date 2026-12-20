import AO.LowerExit

/-! A rank-four family for which the time to reach total variation
distance 1/4 cannot be bounded in terms of rank alone. -/
noncomputable section
open scoped Classical
open Finset AO.Chain
namespace AO.Lower
variable {K : Type} [Field K] [Fintype K]

lemma sum_zone (c : Bool) (f : Flag K → ℝ) :
    (∑ x, if zone c x then f x else 0) =
     ∑ j : Index K, (f (inside c j.1 j.2 false) + f (inside c j.1 j.2 true)) := by
  let X := univ.image (sample (K := K) c)
  have h : X = univ.filter (zone c) := by
    ext x
    simp [X,zone]
  rw [←sum_filter,←h]
  unfold X
  rw [sum_image (inj_sample c).injOn,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  simp [sample,add_comm]

lemma flow_lt (c : Bool) :
    2 * (q K:ℝ) * flow (law K) (walk K) (zone c) < vol (law K) (zone c) := by
  rw [flow,vol,sum_zone,sum_zone,mul_sum]
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro j _
  rw [mass_inside c j.1 j.2 j.2 true false]
  have h := mul_lt_mul_of_pos_left (paired_exit c j.1 j.2)
    ((law K).pos (inside c j.1 j.2 false))
  linarith only [h]

theorem lower (K : Type) [Field K] [Fintype K] :
    ¬Gap (law K) (walk K) (q K) ∧
    ∀ t : ℕ, 2*t ≤ q K → ∃ x, 1/4 < tv (law K) (Chain.dist (walk K) x t) := by
  have hs : ∃ c, vol (law K) (zone c) ≤ 1/2 := by
    rcases small_side (law K) (zone false) (zone true) zones_disjoint with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨c,h⟩ := hs
  exact obstruction (zone c) (heat_reversible _ _)
    ⟨_, inside_zone c (0,0) none false⟩ h (flow_lt c)

end AO.Lower
