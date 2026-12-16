import AO.DiscreteWeights

/-! Adjacent site interaction after summing over the choices of all
the fixed flats. This is the local-to-global step for the finite estimate. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation AO.Flats AO.Flats.Graphic AO.Direct AO.Chain
namespace AO.Discrete
variable {V E : Type} [Fintype E] {G : Graph V E} {n : ℕ}
  (i j : Fin (n-1))

def masked (w : Flag G n) (k : Fin (n+1)) :=
  if k.val = i.val+1 ∨ k.val = j.val+1 then ∅ else w.val k

theorem sum_by_pairs (f : Flag G n → ℝ)
    (h : ∀ z, 0 ≤ ∑ w : Graphic.pair z i j, f w.val) :
    0 ≤ ∑ z, f z := by
  rw [← Fintype.sum_fiberwise (masked i j)]
  apply sum_nonneg
  intro b _
  by_cases hb : ∃ z : Flag G n, masked i j z = b
  · obtain ⟨z,rfl⟩ := hb
    have he (w : Flag G n) : (∀ k : Fin (n+1), k.val ≠ i.val+1 →
        k.val ≠ j.val+1 → w.val k = z.val k) ↔ masked i j w = masked i j z := by
      constructor
      · intro he
        funext k
        by_cases ht : k.val = i.val+1 ∨ k.val = j.val+1
        · simp [masked,ht]
        · simp only [masked,if_neg ht]
          exact he k (not_or.mp ht).1 (not_or.mp ht).2
      · intro he k hi hj
        simpa [masked,hi,hj] using congrFun he k
    exact (h z).trans_eq (Fintype.sum_equiv (Equiv.subtypeEquivRight he) _ _ (fun _ => rfl))
  · letI : IsEmpty {w : Flag G n // masked i j w = b} := ⟨fun w => hb ⟨w.val,w.property⟩⟩
    rw [sum_of_isEmpty]

theorem weight_psd (hg : Loopless G) (hi : j.val = i.val+1) (f : Flag G n → ℝ) :
    0 ≤ ∑ x, Direct.weight x * localTerm i j x
      (f x - plain obs i f x) (f x - plain obs j f x) := by
  apply sum_by_pairs i j
  intro z
  simp_rw [local_eq z i j hi]
  rw [← mul_sum]
  exact mul_nonneg (outside_pos z i j).le (local_psd z i j hg hi f)

theorem adjacent [Nonempty (Flag G n)] (hg : Loopless G) (f : Flag G n → ℝ)
    (hi : i.val+1 = j.val) :
    0 ≤ 2 * Chain.pair (TiltLaw G n) (diff rate (plain obs) i f) (diff rate (plain obs) j f) +
      ∑ x, (TiltLaw G n).p x * (rightShare i x * (diff rate (plain obs) i f x)^2 +
        leftShare j x * (diff rate (plain obs) j f x)^2) := by
  have hd : 0 < ∑ x : Flag G n, Direct.weight x :=
    sum_pos (fun x _ => Direct.weight_pos x) univ_nonempty
  refine le_trans (div_nonneg (weight_psd i j hg hi.symm f) hd.le) (le_of_eq ?_)
  rw [Chain.pair,mul_sum,← sum_add_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro x _
  simp only [TiltLaw,Chain.normalize,diff,localTerm]
  ring

end AO.Discrete
