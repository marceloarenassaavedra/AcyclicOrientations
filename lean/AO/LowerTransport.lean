import AO.LowerMix
import AO.Flats

/-! Transport the lower bound through a weight- and fibre-preserving
bijection to the flag space used for the upper bound. -/

open scoped Classical
open AO.Chain Finset
noncomputable section
namespace AO.Lower

section Transfer
variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']
  (e : Ω ≃ Ω') {μ : Law Ω} {ν : Law Ω'} {P : Ω → Ω → ℝ} {Q : Ω' → Ω' → ℝ}
  (hμ : ∀ x, ν.p (e x) = μ.p x) (hP : ∀ x y, Q (e x) (e y) = P x y)

include hμ hP in
theorem gap_transfer {B : ℝ} (h : Gap ν Q B) : Gap μ P B := by
  intro f hf
  let g := fun z => f (e.symm z)
  have hg : mean ν g = 0 := by
    rw [mean,←e.sum_comp]
    simpa only [g,e.symm_apply_apply,hμ] using hf
  have ha (x : Ω) : act Q g (e x) = act P f x := by
    rw [act,←e.sum_comp]
    simp only [g,e.symm_apply_apply,hP,act]
  have hp (u : Ω' → ℝ) : pair ν g u = pair μ f (fun x => u (e x)) := by
    rw [pair,←e.sum_comp]
    simp only [g,e.symm_apply_apply,hμ,pair]
  have hi := h g hg
  rw [hp,hp] at hi
  simp only [ha] at hi
  simpa only [g,e.symm_apply_apply] using hi

include hμ hP in
theorem tv_transfer (x : Ω) (t : ℕ) :
    tv ν (Chain.dist Q (e x) t) = tv μ (Chain.dist P x t) := by
  have ht (y : Ω) : Chain.dist Q (e x) t (e y) = Chain.dist P x t y := by
    induction t generalizing y with
    | zero => simp [Chain.dist]
    | succ t ih =>
      rw [Chain.dist,forward,←e.sum_comp]
      simp only [Chain.dist,forward,ih,hP]
  rw [tv,←e.sum_comp]
  simp only [ht,hμ,tv]

end Transfer

theorem rank_lower {K E : Type} [Field K] [Fintype K] [Fintype E] {G : Minor E}
    [Nonempty (Flats.Flag G 4)] (e : Flag K ≃ Flats.Flag G 4)
    (hw : ∀ f, Profiles.weight (Flats.profile (e f)) = weight f)
    (ho : ∀ i : Fin 3, ∀ f g, Flats.obs i (e f) = Flats.obs i (e g) ↔ obs i f = obs i g) :
    let μ := Flats.prob G 4
    let P := heat μ Flats.obs
    ¬Gap μ P (q K) ∧ ∀ t : ℕ, 2*t ≤ q K → ∃ x, 1/4 < tv μ (Chain.dist P x t) := by
  intro μ P
  have hμ (f : Flag K) : μ.p (e f) = (law K).p f := by
    simp only [μ,Flats.prob,Profiles.law,law,normalize,hw]
    rw [←e.sum_comp]
    simp only [hw]
  have hP (f g : Flag K) : P (e f) (e g) = walk K f g := by
    unfold P walk heat
    apply congrArg (· / (Fintype.card (Fin 3) : ℝ))
    apply sum_congr rfl
    intro i _
    have hm : mass μ (Flats.obs i) (Flats.obs i (e f)) =
        mass (law K) (obs i) (obs i f) := by
      rw [mass,←e.sum_comp]
      simp only [mass,ho,hμ]
      exact sum_congr rfl fun x _ => by by_cases h : obs i x = obs i f <;> simp [h]
    simp only [site,hm,ho,hμ]
    by_cases h : obs i g = obs i f <;> simp [h]
  obtain ⟨hg,hm⟩ := lower K
  refine ⟨fun h => hg (gap_transfer e hμ hP h),?_⟩
  intro t ht
  obtain ⟨x,hx⟩ := hm t ht
  exact ⟨e x,by rwa [tv_transfer e hμ hP x t]⟩

end AO.Lower
