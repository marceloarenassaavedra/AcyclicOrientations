import AO.DiscretePSD
import AO.GraphicPair
import AO.RuntimeUniform

/-! Transfer of the finite quadratic form to the two missing flats.
The plain averages are over the full flag space, with one rank omitted. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation AO.Flats AO.Flats.Graphic
namespace AO.Discrete

lemma restricted_sum {Ω : Type} [Fintype Ω] (P : Ω → Prop) [DecidablePred P]
    (f : Ω → ℝ) (h : ∀ x, ¬ P x → f x = 0) :
    ∑ x : {x // P x}, f x.val = ∑ x, f x := by
  rw [← Fintype.sum_subtype_add_sum_subtype P f]
  rw [sum_eq_zero (s := (univ : Finset {x // ¬ P x})) (f := fun x => f x.val)
    (fun x _ => h x.val x.property),add_zero]

lemma plain_zero {Ω J D : Type} [Fintype Ω] [DecidableEq D] (obs : J → Ω → D)
    (k : J) (f : Ω → ℝ) (x : Ω) :
    ∑ y, (if obs k y = obs k x then f y - Chain.plain obs k f y else 0) = 0 := by
  have hh := Chain.plain_sum obs k f (fun y => if obs k y = obs k x then 1 else 0)
    (fun y z h => by dsimp; rw [h])
  simp only [ite_mul,one_mul,zero_mul] at hh
  rw [← sub_eq_zero] at hh
  rw [← sum_sub_distrib] at hh
  refine Eq.trans ?_ (neg_eq_zero.mpr hh)
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro y _
  split <;> ring

variable {V E : Type} [Fintype E] {G : Graph V E} {n : ℕ}
  (z : Flag G n) (i j : Fin (n-1))

theorem cell_plain_zero {B : Type} (k : Fin (n-1)) (hk : k = i ∨ k = j)
    (cell : Graphic.pair z i j → B)
    (h : ∀ w w', obs k w.val = obs k w'.val ↔ cell w = cell w')
    (f : Flag G n → ℝ) (v : B) :
    ∑ w : Graphic.pair z i j, (if cell w = v then
      f w.val - Chain.plain obs k f w.val else 0) = 0 := by
  by_cases hv : ∃ w, cell w = v
  · obtain ⟨w,rfl⟩ := hv
    let g (y : Flag G n) := if obs k y = obs k w.val then f y - Chain.plain obs k f y else 0
    refine Eq.trans ?_ (show ∑ y, g y = 0 from ?_)
    · refine Eq.trans ?_ (restricted_sum (fun y : Flag G n => ∀ l : Fin (n+1),
        l.val ≠ i.val+1 → l.val ≠ j.val+1 → y.val l = z.val l) g ?_)
      · apply sum_congr rfl
        intro t _
        exact if_congr (h t w).symm rfl rfl
      · intro y hn
        refine if_neg (fun he => hn ?_)
        intro l hi hj
        exact (obs_eq he l (by rcases hk with rfl|rfl <;> assumption)).trans (w.property l hi hj)
    · have he := plain_zero obs k f w.val
      exact he
  · exact sum_eq_zero fun w _ => if_neg (fun he => hv ⟨w,he⟩)

theorem local_psd (hg : Loopless G) (hi : j.val = i.val+1) (f : Flag G n → ℝ) :
    0 ≤ ∑ w : Graphic.pair z i j,
      Q (a z i j (point z i j hi w)) (b z i j (line z i j hi w)) (c z i j)
        (f w.val - Chain.plain obs i f w.val) (f w.val - Chain.plain obs j f w.val) := by
  letI := X_nonempty z i j hi
  have hb (y : Y z i j) : 0 < b z i j y := by
    obtain ⟨x,hx,hy⟩ := y.property.1
    have hh := wt_lt hx.sub hy.lt
    exact (a_pos z i j ⟨x,hx,hy.sub.trans y.property.2⟩).trans hh
  exact (inc z i j hg).fibre_psd (weights z i j hg hi) (fun y => (onLine z i j hg y).symm)
    (sum_a z i j hg hi).symm hb (bij z i j hg hi)
    (fun w => f w.val) (fun w => Chain.plain obs j f w.val) (fun w => Chain.plain obs i f w.val)
    (fun w v h => Chain.plain_fibre obs j f ((bij_obs_second z i j hg hi w v).mpr h))
    (fun w v h => Chain.plain_fibre obs i f ((bij_obs_first z i j hg hi w v).mpr h))
    (cell_plain_zero z i j j (.inr rfl) _ (bij_obs_second z i j hg hi) f)
    (cell_plain_zero z i j i (.inl rfl) _ (bij_obs_first z i j hg hi) f)

end AO.Discrete
