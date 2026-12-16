import AO.DiscreteLink
import Mathlib.Data.Fintype.Prod
import AO.Chain

/-! Summing the rank-three form over an arbitrary finite fibre. -/
noncomputable section
open scoped Classical
open Finset AO.Discrete
namespace AO.Analysis.Incidence
variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]
  (I : Incidence X Y) {a : X → ℝ} {b : Y → ℝ} {c : ℝ}

theorem discrete_psd [Nonempty X] (ha : I.Weights a) (hb : ∀ y, b y = I.onLine a y)
    (hc : c = ∑ x, a x) (hp : ∀ y, 0 < b y) (f : X → Y → ℝ) (s : X → ℝ) (t : Y → ℝ)
    (hs : ∀ x, ∑ y, I.N x y * (f x y - s x) = 0)
    (ht : ∀ y, ∑ x, I.N x y * (f x y - t y) = 0) :
    0 ≤ I.aggregate (fun x y => Q (a x) (b y) c (f x y - t y) (f x y - s x)) := by
  let r := (∑ x, s x) / (Fintype.card X : ℝ)
  have hsz : ∑ x, (s x - r) = 0 := by
    have h0 : (Fintype.card X : ℝ) ≠ 0 := by positivity
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    unfold r
    rw [mul_div_cancel₀ _ h0,sub_self]
  have h := I.discrete_squares ha hb hc hp (fun x y => f x y - r)
    (fun x => s x - r) (fun y => t y - r)
    (fun x => by simpa only [sub_sub_sub_cancel_right] using hs x)
    (fun y => by simpa only [sub_sub_sub_cancel_right] using ht y) hsz
  simp only [sub_sub_sub_cancel_right] at h
  rw [h]
  have hc' : 0 < c := hc.symm ▸ ha.total
  apply add_nonneg _ (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hc'.le)
  apply I.agg_pos
  intro x y hxy
  have ha' := ha.pos x
  have hb' := hp y
  have hd : 0 < b y - a x := sub_pos.mpr (by rw [hb]; exact ha.strict x y hxy)
  have hD : 0 < c - a x := sub_pos.mpr (by rw [hc]; exact ha.nontrivial x)
  unfold residual
  positivity

abbrev Edges := {p : X × Y // I.N p.1 p.2 = 1}

lemma agg_equiv (e : W ≃ I.Edges) (f : X → Y → ℝ) :
    I.aggregate f = ∑ w, f (e w).val.1 (e w).val.2 := by
  let g (p : X × Y) := f p.1 p.2
  have h : I.aggregate f = ∑ p : X × Y, if I.N p.1 p.2 = 1 then g p else 0 := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rcases I.binary x y with hx|hx <;> simp [hx,g]
  rw [h,← Fintype.sum_subtype_add_sum_subtype (fun p : X × Y => I.N p.1 p.2 = 1)]
  have hz : ∑ p : {p : X × Y // ¬I.N p.1 p.2 = 1},
      (if I.N p.val.1 p.val.2 = 1 then g p.val else 0) = 0 :=
    sum_eq_zero fun p _ => if_neg p.property
  rw [hz,add_zero]
  refine Eq.trans ?_ (e.sum_comp (fun p => g p.val)).symm
  exact sum_congr rfl fun p _ => if_pos p.property

omit [Fintype W] in
private lemma descend {A : Type} (p : W → A) (f : W → ℝ)
    (h : ∀ w w', p w = p w' → f w = f w') : ∃ g : A → ℝ, ∀ w, g (p w) = f w := by
  refine ⟨fun x => if hx : ∃ w, p w = x then f hx.choose else 0, ?_⟩
  intro w
  have hw : ∃ v, p v = p w := ⟨w,rfl⟩
  dsimp only
  rw [dif_pos hw]
  exact h _ _ hw.choose_spec

theorem fibre_psd [Nonempty X] (ha : I.Weights a) (hb : ∀ y, b y = I.onLine a y)
    (hc : c = ∑ x, a x) (hp : ∀ y, 0 < b y) (e : W ≃ I.Edges)
    (f s t : W → ℝ)
    (hs : ∀ w w', (e w).val.1 = (e w').val.1 → s w = s w')
    (ht : ∀ w w', (e w).val.2 = (e w').val.2 → t w = t w')
    (hrow : ∀ x, ∑ w, (if (e w).val.1 = x then f w - s w else 0) = 0)
    (hcol : ∀ y, ∑ w, (if (e w).val.2 = y then f w - t w else 0) = 0) :
    0 ≤ ∑ w, Q (a (e w).val.1) (b (e w).val.2) c (f w - t w) (f w - s w) := by
  obtain ⟨S,hS⟩ := descend (fun w => (e w).val.1) s hs
  obtain ⟨T,hT⟩ := descend (fun w => (e w).val.2) t ht
  obtain ⟨F,hF⟩ := descend (fun w => (e w).val) f
    (fun w v h => congrArg f (e.injective (Subtype.ext h)))
  have hr (x : X) : ∑ y, I.N x y * (F (x,y) - S x) = 0 := by
    have hh := I.agg_equiv e (fun u v => if u = x then F (u,v) - S u else 0)
    simp only [hS,Prod.mk.eta,hF] at hh
    rw [hrow] at hh
    unfold aggregate at hh
    rw [sum_comm] at hh
    simpa [mul_ite] using hh
  have hq (y : Y) : ∑ x, I.N x y * (F (x,y) - T y) = 0 := by
    have hh := I.agg_equiv e (fun u v => if v = y then F (u,v) - T v else 0)
    simp only [hT,Prod.mk.eta,hF] at hh
    rw [hcol] at hh
    simpa [aggregate,mul_ite] using hh
  have h := I.discrete_psd ha hb hc hp (fun x y => F (x,y)) S T hr hq
  rw [I.agg_equiv e] at h
  simpa only [Prod.mk.eta,hF,hS,hT] using h

end AO.Analysis.Incidence
