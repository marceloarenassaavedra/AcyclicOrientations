import AO.Analysis
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.GCongr

/-! A finite rank-three estimate. Here s and t are the unweighted means
on rows and columns. No regularity or continuous Poincaré estimate is used. -/
noncomputable section
open Finset
namespace AO.Discrete

def Q (a b c u v : ℝ) : ℝ :=
  (c-b)/(b*(b-a))*u^2 + a/((c-a)*(b-a))*v^2 + 2/(b-a)*u*v

def residual (a b c f s t : ℝ) : ℝ :=
  (c + (b-a)) / (c * b * (c-a) * (b-a)) * (c*f - (c-a)*t - b*s)^2

set_option maxHeartbeats 800000 in
theorem complete_square {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (f s t : ℝ) :
    Q a b c (f-t) (f-s) =
      residual a b c f s t + 2*t/b * (f-t) + 2*s/(c-a) * (f-s) +
      (((c-b)/(c-a) * s^2 + a/b * t^2 - 2*t*s) / c) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hd := sub_pos.mpr hab
  have hD := sub_pos.mpr (hab.trans hbc)
  unfold Q residual
  field_simp
  ring

end AO.Discrete

namespace AO.Analysis.Incidence
open AO.Discrete
variable {X Y : Type} [Fintype X] [Fintype Y] (I : Incidence X Y)
variable {a : X → ℝ} {b : Y → ℝ} {c : ℝ}

def aggregate (f : X → Y → ℝ) : ℝ := ∑ x, ∑ y, I.N x y * f x y

lemma agg_add (f g : X → Y → ℝ) :
    I.aggregate (fun x y => f x y + g x y) = I.aggregate f + I.aggregate g := by
  simp [aggregate,mul_add,sum_add_distrib]

lemma agg_sub (f g : X → Y → ℝ) :
    I.aggregate (fun x y => f x y - g x y) = I.aggregate f - I.aggregate g := by
  simp [aggregate,mul_sub,sum_sub_distrib]

lemma agg_const (k : ℝ) (f : X → Y → ℝ) :
    I.aggregate (fun x y => k * f x y) = k * I.aggregate f := by
  simp only [aggregate,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma agg_div (f : X → Y → ℝ) (k : ℝ) :
    I.aggregate (fun x y => f x y / k) = I.aggregate f / k := by
  simp only [aggregate,← mul_div_assoc,← sum_div]

lemma agg_congr {f g : X → Y → ℝ} (h : ∀ x y, I.N x y = 1 → f x y = g x y) :
    I.aggregate f = I.aggregate g := by
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rcases I.binary x y with hh|hh
  · simp [hh]
  · rw [h x y hh]

lemma agg_mono {f g : X → Y → ℝ} (h : ∀ x y, I.N x y = 1 → f x y ≤ g x y) :
    I.aggregate f ≤ I.aggregate g := by
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  rcases I.binary x y with hh|hh
  · simp [hh]
  · rw [hh,one_mul,one_mul]
    exact h x y hh

lemma agg_pos {f : X → Y → ℝ} (h : ∀ x y, I.N x y = 1 → 0 ≤ f x y) :
    0 ≤ I.aggregate f := by
  have := I.agg_mono (f := fun _ _ => 0) h
  simpa [aggregate] using this

lemma agg_schur (ha : I.Weights a) (hb : ∀ y, b y = I.onLine a y)
    (hc : c = ∑ x, a x) (hp : ∀ y, 0 < b y) (s : X → ℝ) (t : Y → ℝ) :
    I.aggregate (fun x y => (c-b y)/(c-a x) * (s x)^2 +
        a x/b y * (t y)^2 - 2*t y*s x) =
    (∑ y, (t y - I.onLine s y)^2) - (∑ x, s x)^2 := by
  rw [← I.schur, I.agg_sub,I.agg_add, sum_sub_distrib, add_sub_assoc]
  have hrow (x : X) : (∑ y, I.N x y * ((c-b y)/(c-a x) * (s x)^2)) =
      (I.degree x - 1) * (s x)^2 := by
    simp only [← mul_assoc, ← mul_div_assoc, ← sum_mul, ← sum_div,hb,hc]
    rw [I.degree_weight, mul_div_cancel_right₀ _ (sub_pos.mpr (ha.nontrivial x)).ne']
  have hcol (y : Y) : (∑ x, I.N x y * (a x/b y * (t y)^2)) = (t y)^2 := by
    simp only [← mul_assoc,← mul_div_assoc,← sum_mul,← sum_div]
    rw [show (∑ x, I.N x y * a x) = b y from (hb y).symm,div_self (hp y).ne', one_mul]
  have hcross (y : Y) : (∑ x, I.N x y * (2*t y*s x)) = 2*t y*I.onLine s y := by
    simp only [onLine,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold aggregate
  rw [sum_comm (f := fun x y => I.N x y * (a x/b y * (t y)^2)),
      sum_comm (f := fun x y => I.N x y * (2*t y*s x))]
  simp_rw [hrow,hcol,hcross]

theorem discrete_squares (ha : I.Weights a) (hb : ∀ y, b y = I.onLine a y)
    (hc : c = ∑ x, a x) (hp : ∀ y, 0 < b y) (f : X → Y → ℝ) (s : X → ℝ) (t : Y → ℝ)
    (hs : ∀ x, ∑ y, I.N x y * (f x y - s x) = 0)
    (ht : ∀ y, ∑ x, I.N x y * (f x y - t y) = 0) (hz : ∑ x, s x = 0) :
    I.aggregate (fun x y => Q (a x) (b y) c (f x y - t y) (f x y - s x)) =
    I.aggregate (fun x y => residual (a x) (b y) c (f x y) (s x) (t y)) +
      (∑ y, (t y - I.onLine s y)^2)/c := by
  have hrow : I.aggregate (fun x y => 2*s x/(c-a x) * (f x y - s x)) = 0 := by
    unfold aggregate
    apply sum_eq_zero
    intro x _
    simp_rw [mul_left_comm (I.N x _) (2*s x/(c-a x)),← mul_sum,hs,mul_zero]
  have hcol : I.aggregate (fun x y => 2*t y/b y * (f x y - t y)) = 0 := by
    unfold aggregate
    rw [sum_comm]
    apply sum_eq_zero
    intro y _
    simp_rw [mul_left_comm (I.N _ y) (2*t y/b y),← mul_sum,ht,mul_zero]
  refine (I.agg_congr (f := fun x y => Q (a x) (b y) c (f x y - t y) (f x y - s x))
    (g := fun x y => residual (a x) (b y) c (f x y) (s x) (t y) +
      2*t y/b y*(f x y - t y) + 2*s x/(c-a x)*(f x y - s x) +
      ((c-b y)/(c-a x) * (s x)^2 + a x/b y * (t y)^2 - 2*t y*s x)/c)
    (fun x y h => complete_square (ha.pos x) (by rw [hb]; exact ha.strict x y h)
      (by rw [hb,hc]; exact ha.proper y) _ _ _)).trans ?_
  rw [I.agg_add,I.agg_add,I.agg_add,hrow,hcol,I.agg_div,I.agg_schur ha hb hc hp,
    hz, zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero,add_zero]

end AO.Analysis.Incidence
