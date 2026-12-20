import AO.ChainMix
import Mathlib.Data.Fintype.BigOperators

/-! A stationary-flow obstruction to worst-start mixing of a finite chain. -/
noncomputable section
open scoped Classical
open Finset AO.Chain

namespace AO.Lower
variable {Ω : Type} [Fintype Ω] (μ : Law Ω) (K : Ω → Ω → ℝ) (S : Ω → Prop)

def vol := ∑ x, if S x then μ.p x else 0
def escape (x : Ω) := ∑ y, if S y then 0 else K x y
def flow := ∑ x, if S x then μ.p x * escape K S x else 0
def tv (p : Ω → ℝ) := (∑ y, |p y - μ.p y|)/2

theorem vol_pos (h : ∃ x, S x) : 0 < vol μ S := by
  obtain ⟨x,hx⟩ := h
  refine sum_pos' (fun y _ => ?_) ⟨x,mem_univ _,?_⟩
  · split
    · exact (μ.pos _).le
    · exact le_rfl
  · simpa [hx] using μ.pos x

theorem small_side (T : Ω → Prop) (h : ∀ x, S x → ¬T x) :
    vol μ S ≤ 1/2 ∨ vol μ T ≤ 1/2 := by
  have hsum : vol μ S + vol μ T ≤ 1 := by
    rw [vol,vol,←sum_add_distrib,←μ.total]
    apply sum_le_sum
    intro x _
    by_cases hx : S x
    · simp [hx,h x hx]
    · by_cases ht : T x <;> simp [hx,ht,(μ.pos x).le]
  by_contra! hno
  linarith [hno.1,hno.2]

def evolve (t : ℕ) (y : Ω) := ∑ x, if S x then μ.p x * Chain.dist K x t y else 0

lemma evolve_zero (y : Ω) : evolve μ K S 0 y = if S y then μ.p y else 0 := by
  unfold evolve
  rw [sum_eq_single y]
  · simp [Chain.dist]
  · intro x _ h
    simp [Chain.dist,Ne.symm h]
  · simp

lemma evolve_succ (t : ℕ) (y : Ω) :
    evolve μ K S (t+1) y = ∑ z, evolve μ K S t z * K z y := by
  unfold evolve
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hs : S x <;> simp [hs,Chain.dist,forward,mul_sum,mul_assoc]

variable {μ K}

lemma evolve_le (hr : Reversible μ K) (t : ℕ) (y : Ω) : evolve μ K S t y ≤ μ.p y := by
  induction t generalizing y with
  | zero =>
    rw [evolve_zero]
    split
    · exact le_rfl
    · exact (μ.pos _).le
  | succ t ih =>
    rw [evolve_succ]
    calc
      _ ≤ ∑ x, μ.p y * K y x := by
        apply sum_le_sum
        intro x _
        rw [hr.balance]
        exact mul_le_mul_of_nonneg_right (ih x) (hr.prob x y)
      _ = _ := by rw [←mul_sum,hr.rows,mul_one]

lemma ite_sum (p : Prop) [Decidable p] (f : Ω → ℝ) :
    (if p then ∑ x, f x else 0) = ∑ x, if p then f x else 0 := by
  by_cases h : p <;> simp [h]

lemma survive (hr : Reversible μ K) (t : ℕ) :
    vol μ S - (t : ℝ) * flow μ K S ≤ ∑ y, if S y then evolve μ K S t y else 0 := by
  induction t with
  | zero => simp [evolve_zero,vol]; exact sum_le_sum fun x _ => by split <;> simp_all
  | succ t ih =>
    have hi : (∑ y, if S y then evolve μ K S t y else 0) - flow μ K S ≤
        (∑ y, if S y then evolve μ K S (t+1) y else 0) := by
      simp only [evolve_succ,flow,←sum_sub_distrib,ite_sum]
      rw [sum_comm (f := fun y z => if S y then evolve μ K S t z * K z y else 0)]
      apply sum_le_sum
      intro x _
      have he : 0 ≤ evolve μ K S t x := by
        apply sum_nonneg
        intro y _
        split
        · exact mul_nonneg (μ.pos _).le (dist_prob hr.prob y t _)
        · exact le_rfl
      by_cases hx : S x
      · have h : (∑ y, if S y then evolve μ K S t x * K x y else 0) +
            evolve μ K S t x * escape K S x = evolve μ K S t x := by
          simp only [escape,mul_sum,←sum_add_distrib]
          conv_rhs => rw [←mul_one (evolve μ K S t x), ←hr.rows x, mul_sum]
          exact sum_congr rfl fun y _ => by split <;> simp
        rw [if_pos hx,if_pos hx]
        have hn : 0 ≤ escape K S x := sum_nonneg fun y _ => by
          split
          · exact le_rfl
          · exact hr.prob _ _
        linarith only [h,mul_le_mul_of_nonneg_right (evolve_le S hr t x) hn]
      · rw [if_neg hx,if_neg hx,sub_zero]
        apply sum_nonneg
        intro y _
        split
        · exact mul_nonneg he (hr.prob _ _)
        · exact le_rfl
    push_cast
    linarith

lemma tv_event (p : Ω → ℝ) (h : ∑ y, p y = 1) :
    (∑ x, if S x then p x else 0) ≤ vol μ S + tv μ p := by
  have hu : 2 * ((∑ x, if S x then p x else 0) - vol μ S) ≤
      ∑ x, (|p x - μ.p x| + (p x - μ.p x)) := by
    rw [vol,←sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    split
    · linarith [le_abs_self (p i - μ.p i)]
    · linarith [neg_le_abs (p i - μ.p i)]
  rw [sum_add_distrib,sum_sub_distrib,h,μ.total] at hu
  unfold tv
  linarith

theorem slow (hr : Reversible μ K) (hs : vol μ S ≤ 1/2)
    {t : ℕ} (h : (t : ℝ) * flow μ K S < vol μ S / 4) :
    ∃ x, 1/4 < tv μ (Chain.dist K x t) := by
  by_contra! hno
  have hp : (∑ y, if S y then evolve μ K S t y else 0) ≤ vol μ S * (3/4) := by
    simp only [evolve,ite_sum]
    rw [sum_comm,vol,sum_mul]
    apply sum_le_sum
    intro x _
    by_cases hx : S x
    · simp only [if_pos hx]
      have he := tv_event S (μ := μ) _ (dist_total hr.rows x t)
      convert mul_le_mul_of_nonneg_left (show
        (∑ y, if S y then Chain.dist K x t y else 0) ≤ 3/4 by
          linarith [hno x]) (μ.pos x).le using 1
      simp [mul_sum,mul_ite]
    · simp [hx]
  linarith [survive S hr t]

theorem bad_gap (hr : Reversible μ K) (hs : vol μ S ≤ 1/2) (hp : 0 < vol μ S)
    {b : ℝ} (h : 2 * b * flow μ K S < vol μ S) : ¬Gap μ K b := by
  intro hg
  let f := fun x => (if S x then (1:ℝ) else 0) - vol μ S
  have hm : mean μ f = 0 := by
    simp [mean,f,mul_sub,mul_ite,sum_sub_distrib,←sum_mul,μ.total,vol]
  have hv : pair μ f f = vol μ S - vol μ S ^ 2 := by
    calc
      _ = (∑ x, if S x then μ.p x else 0) * (1 - 2 * vol μ S) +
          (∑ x, μ.p x) * vol μ S ^ 2 := by
        rw [pair,sum_mul,sum_mul,←sum_add_distrib]
        exact sum_congr rfl fun i _ => by unfold f; split <;> ring
      _ = _ := by rw [μ.total]; unfold vol; ring
  have he : pair μ f f - pair μ f (act K f) = flow μ K S := by
    have h0 : mean μ (act K f) = 0 := (hr.stationary f).trans hm
    have hid (x : Ω) : act K f x = 1 - escape K S x - vol μ S := by
      calc
        _ = (∑ y, K x y) - escape K S x - (∑ y, K x y) * vol μ S := by
          rw [act,escape,sum_mul,←sum_sub_distrib,←sum_sub_distrib]
          exact sum_congr rfl fun y _ => by unfold f; split <;> ring
        _ = _ := by rw [hr.rows,one_mul]
    calc
      _ = flow μ K S + vol μ S * (mean μ (act K f) - mean μ f) := by
        rw [pair,pair,flow,mean,mean,←sum_sub_distrib,←sum_sub_distrib,mul_sum,←sum_add_distrib]
        exact sum_congr rfl fun x _ => by rw [hid]; unfold f; split <;> ring
      _ = _ := by rw [h0,hm]; ring
  have hg' := hg _ hm
  rw [he,hv] at hg'
  nlinarith

lemma obstruction (hr : Reversible μ K) (hn : ∃ x, S x)
    (hs : vol μ S ≤ 1/2) {n : ℕ}
    (he : 2 * (n:ℝ) * flow μ K S < vol μ S) :
    ¬Gap μ K n ∧ ∀ t : ℕ, 2*t ≤ n → ∃ x, 1/4 < tv μ (Chain.dist K x t) := by
  have hv := vol_pos μ S hn
  refine ⟨bad_gap S hr hs hv he,?_⟩
  intro t ht
  apply slow S hr hs
  have hf : 0 ≤ flow μ K S := sum_nonneg fun _ _ => by
    split
    · apply mul_nonneg (μ.pos _).le
      apply sum_nonneg
      intro z _
      split
      · exact le_rfl
      · exact hr.prob _ _
    · exact le_rfl
  linarith only [he,mul_le_mul_of_nonneg_right (show 2 * (t:ℝ) ≤ n by exact_mod_cast ht) hf]

variable (μ) {Q : Type} (o : Ω → Q)

lemma no_exit {x : Ω} (h : ∀ y, o y = o x → S y) :
    escape (site μ o) S x = 0 := by
  apply sum_eq_zero
  intro y _
  by_cases he : o y = o x
  · simp [h y he]
  · simp [site,he]

lemma unique_exit {x y : Ω} (h : ∀ z, o z = o x → ¬S z → z = y) :
    escape (site μ o) S x ≤ site μ o x y := by
  unfold escape
  rw [sum_eq_single y]
  · split
    · exact (site_reversible μ o).prob _ _
    · exact le_rfl
  · intro z _ hz
    split
    · rfl
    next hn =>
      have hne : o z ≠ o x := fun e => hz (h z e hn)
      simp [site,hne]
  · simp

lemma site_bound {I : Type} [Fintype I] {x y : Ω} (g : I → Ω)
    (hi : Function.Injective g) (hne : ∀ i, g i ≠ y)
    (ho : ∀ i, o (g i) = o x) {a b : ℝ} (hb : 0 < b)
    (hw : ∀ i, μ.p (g i) = a)
    (hc : (b-1) * μ.p y ≤ Fintype.card I * a) :
    site μ o x y ≤ 1/b := by
  by_cases he : o y = o x
  · rw [site,if_pos he,div_le_div_iff₀ (mass_pos μ o x) hb,one_mul]
    let F z := if o z = o x then μ.p z else 0
    have hsum : (∑ z ∈ insert y (univ.image g), F z) ≤ mass μ o (o x) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      unfold F
      split
      · exact (μ.pos _).le
      · exact le_rfl
    have hnot : y ∉ univ.image g := by simp [hne]
    rw [sum_insert hnot,sum_image hi.injOn] at hsum
    simp [F,he,ho,hw] at hsum
    linarith
  · simp [site,he,hb.le]

lemma escape_heat (o : Fin 3 → Ω → Q) (x : Ω) :
    escape (heat μ o) S x =
      (escape (site μ (o 0)) S x + escape (site μ (o 1)) S x +
       escape (site μ (o 2)) S x)/3 := by
  simp only [escape,heat,Fintype.card_fin,Nat.cast_ofNat,Fin.sum_univ_succ,
    Finset.sum_empty, Finset.univ_eq_empty, add_zero,←sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro z _
  split <;> simp; ring

end AO.Lower
