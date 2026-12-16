import AO.ChainWarm
import AO.ChainRound

/-!
# Integer arithmetic for the finite heat bath

The normalizing constant of the full set of flags cancels. Each site only
uses a sum on its own fibre. The common denominator of a whole row is
bounded by a power of two with exponent polynomial in m and the site count.
-/

open Finset
open scoped Classical
noncomputable section

namespace AO.Profiles

theorem den_dvd {xs : List ℕ} {m : ℕ} (h : good xs) (he : xs.sum ≤ m) :
    den xs ∣ m.factorial := by
  induction xs generalizing m with
  | nil => simp [den]
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := good_cons.mp h
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial he)
    rw [List.sum_cons,den,show a + xs.sum = (a + xs.sum - 1) + 1 by omega,
      Nat.factorial_succ]
    exact Nat.mul_dvd_mul_left _ (ih hx (by omega))

def tickets (m : ℕ) (xs : List ℕ) := num xs * (m.factorial / den xs)

theorem tickets_spec {xs : List ℕ} {m : ℕ} (h : good xs) (he : xs.sum ≤ m) :
    0 < tickets m xs ∧ tickets m xs ≤ m.factorial ∧
    weight xs = (tickets m xs : ℝ) / m.factorial := by
  obtain ⟨hlo,hle,_⟩ := ratio_bounds h he
  have eq := Nat.mul_div_cancel' (den_dvd h he)
  have hp : 0 < m.factorial / den xs := Nat.pos_of_ne_zero (fun hn => by
    rw [hn,mul_zero] at eq
    exact (Nat.factorial_pos m).ne eq)
  rw [tickets,weight_ratio]
  refine ⟨Nat.mul_pos hlo hp,(Nat.mul_le_mul_right _ hle).trans_eq eq,?_⟩
  have hp' : (0:ℝ) < den xs := by exact_mod_cast (hlo.trans hle : 1 ≤ den xs)
  have hm : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [div_eq_div_iff hp'.ne' hm.ne']
  exact_mod_cast (by rw [mul_assoc, mul_comm (m.factorial / den xs), eq] :
    num xs * m.factorial = num xs * (m.factorial / den xs) * den xs)

variable {Ω I Q : Type} [Fintype Ω]

def siteNum (s : Ω → List ℕ) (m : ℕ) (o : Ω → Q) (x y : Ω) : ℕ :=
  if o y = o x then tickets m (s y) else 0

def siteDen (s : Ω → List ℕ) (m : ℕ) (o : Ω → Q) (x : Ω) : ℕ :=
  ∑ y : {y // o y = o x}, tickets m (s y)

theorem siteDen_sum (s : Ω → List ℕ) (m : ℕ) (o : Ω → Q) (x : Ω) :
    siteDen s m o x = ∑ y, siteNum s m o x y := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y => o y = o x) (siteNum s m o x)]
  have hzero : ∑ y : {y // ¬o y = o x}, siteNum s m o x y = 0 :=
    sum_eq_zero fun y _ => if_neg y.property
  rw [hzero,add_zero]
  exact sum_congr rfl fun y _ => (if_pos y.property).symm

theorem siteDen_spec (s : Ω → List ℕ) (hs : ∀ x, good (s x)) {m : ℕ}
    (he : ∀ x, (s x).sum ≤ m) (o : Ω → Q) (x : Ω)
    (hsize : Fintype.card {y // o y = o x} ≤ m) :
    0 < siteDen s m o x ∧ siteDen s m o x ≤ m * m.factorial := by
  letI : Nonempty {y // o y = o x} := ⟨⟨x,rfl⟩⟩
  refine ⟨sum_pos (fun y _ => (tickets_spec (hs y) (he y)).1) univ_nonempty,?_⟩
  calc
    _ ≤ ∑ _ : {y // o y = o x}, m.factorial :=
      sum_le_sum fun y _ => (tickets_spec (hs y) (he y)).2.1
    _ ≤ _ := by rw [sum_const,card_univ,smul_eq_mul]; exact Nat.mul_le_mul_right _ hsize

theorem site_ratio [Nonempty Ω] (s : Ω → List ℕ) (hs : ∀ x, good (s x)) {m : ℕ}
    (he : ∀ x, (s x).sum ≤ m) (o : Ω → Q) (x y : Ω) :
    Chain.site (law s hs) o x y = (siteNum s m o x y:ℝ) / siteDen s m o x := by
  let d := (m.factorial:ℝ) * (∑ z, weight (s z))
  have hd : 0 < d := mul_pos (by exact_mod_cast Nat.factorial_pos m)
    (sum_pos (fun z _ => weight_pos (hs z)) univ_nonempty)
  have hp (z : Ω) : (if o z = o x then (law s hs).p z else 0) =
      (siteNum s m o x z:ℝ) / d := by
    by_cases h : o z = o x
    · rw [if_pos h, siteNum,if_pos h]
      change weight (s z) / (∑ z, weight (s z)) = _
      rw [(tickets_spec (hs z) (he z)).2.2, div_div]
    · simp [h,siteNum]
  unfold Chain.site Chain.mass
  simp_rw [hp]
  rw [← sum_div, div_div_div_cancel_right₀ hd.ne', siteDen_sum, Nat.cast_sum]

variable [Fintype I]

def prodDen (s : Ω → List ℕ) (m : ℕ) (obs : I → Ω → Q) (x : Ω) :=
  ∏ i, siteDen s m (obs i) x

def rowDen (s : Ω → List ℕ) (m : ℕ) (obs : I → Ω → Q) (x : Ω) :=
  prodDen s m obs x * Fintype.card I

def rowNum (s : Ω → List ℕ) (m : ℕ) (obs : I → Ω → Q) (x y : Ω) :=
  ∑ i, siteNum s m (obs i) x y * (prodDen s m obs x / siteDen s m (obs i) x)

def rowBits (m k : ℕ) := (m * (m+1) + 1) * k

theorem prodDen_spec (s : Ω → List ℕ) (hs : ∀ x, good (s x)) {m : ℕ}
    (he : ∀ x, (s x).sum ≤ m) (obs : I → Ω → Q) (x : Ω)
    (hsize : ∀ i, Fintype.card {y // obs i y = obs i x} ≤ m) :
    0 < prodDen s m obs x ∧ prodDen s m obs x ≤ (m * m.factorial)^Fintype.card I := by
  have hd i := siteDen_spec s hs he (obs i) x (hsize i)
  refine ⟨prod_pos (fun i _ => (hd i).1),?_⟩
  simpa using prod_le_prod (s := univ) (fun i _ => Nat.zero_le (siteDen s m (obs i) x))
    (fun i _ => (hd i).2)

theorem rowDen_spec [Nonempty I] (s : Ω → List ℕ) (hs : ∀ x, good (s x)) {m : ℕ}
    (he : ∀ x, (s x).sum ≤ m) (obs : I → Ω → Q) (x : Ω)
    (hsize : ∀ i, Fintype.card {y // obs i y = obs i x} ≤ m) :
    0 < rowDen s m obs x ∧ rowDen s m obs x < 2^rowBits m (Fintype.card I) := by
  obtain ⟨hlo,hhi⟩ := prodDen_spec s hs he obs x hsize
  refine ⟨Nat.mul_pos hlo Fintype.card_pos,?_⟩
  have hm : m * m.factorial ≤ (2:ℕ)^(m * (m+1)) := by
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    rw [pow_succ']
    exact Nat.mul_le_mul_left m (Nat.factorial_le_pow m)
  have hh := hhi.trans (Nat.pow_le_pow_left hm _)
  rw [rowBits,add_mul,one_mul,pow_add, pow_mul (2:ℕ)]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self hlo)
    (Nat.mul_le_mul_right _ hh)

theorem heat_ratio [Nonempty Ω] (s : Ω → List ℕ) (hs : ∀ x, good (s x)) {m : ℕ}
    (he : ∀ x, (s x).sum ≤ m) (obs : I → Ω → Q) (x : Ω)
    (hsize : ∀ i, Fintype.card {y // obs i y = obs i x} ≤ m) (y : Ω) :
    Chain.heat (law s hs) obs x y = (rowNum s m obs x y : ℝ) / rowDen s m obs x := by
  have hd := prodDen_spec s hs he obs x hsize
  rw [Chain.heat, rowDen, rowNum, Nat.cast_mul, div_mul_eq_div_div,Nat.cast_sum]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [site_ratio s hs he]
  have hs' := (siteDen_spec s hs he (obs i) x (hsize i)).1
  have hdv : siteDen s m (obs i) x ∣ prodDen s m obs x :=
    dvd_prod_of_mem (fun j => siteDen s m (obs j) x) (mem_univ i)
  have hn : 0 < (siteDen s m (obs i) x:ℝ) := by exact_mod_cast hs'
  have hp : 0 < (prodDen s m obs x:ℝ) := by exact_mod_cast hd.1
  rw [div_eq_div_iff hn.ne' hp.ne']
  exact_mod_cast (by rw [mul_assoc, Nat.div_mul_cancel hdv] :
      siteNum s m (obs i) x y * prodDen s m obs x =
      siteNum s m (obs i) x y * (prodDen s m obs x / siteDen s m (obs i) x) *
        siteDen s m (obs i) x)

/-- Prefix numerator when the row is stored as a sparse array. -/
def prefixNum {n : ℕ} (s : Ω → List ℕ) (m : ℕ) (obs : I → Ω → Q) (x : Ω)
    (a : Fin n → Ω) (j : ℕ) :=
  ∑ i : Fin n, if i.val < j then rowNum s m obs x (a i) else 0

/-- Every threshold on the uniform b-bit grid is computed by integer
division. Even the unreduced dividend has at most b + rowBits bits. -/
theorem threshold_spec [Nonempty Ω] [Nonempty I] (s : Ω → List ℕ)
    (hs : ∀ x, good (s x)) {m : ℕ} (he : ∀ x, (s x).sum ≤ m)
    (obs : I → Ω → Q) (x : Ω) (hsize : ∀ i, Fintype.card {y // obs i y = obs i x} ≤ m)
    {n : ℕ} (e : {y // 0 < Chain.heat (law s hs) obs x y} ≃ Fin n) (j b : ℕ) :
    let u := prefixNum s m obs x (fun i => (e.symm i).val) j
    let d := rowDen s m obs x
    let p := Chain.compressed (Chain.heat (law s hs) obs x) e
    u ≤ d ∧ 2^b * u < 2^(b + rowBits m (Fintype.card I)) ∧
    ⌊(2:ℝ)^b * Chain.cumulative p j⌋₊ = 2^b * u / d := by
  intro u d p
  obtain ⟨hd,hbit⟩ : 0 < d ∧ d < 2^rowBits m (Fintype.card I) :=
    rowDen_spec s hs he obs x hsize
  have hp := Chain.heat_reversible (law s hs) obs
  have heq : Chain.cumulative p j = (u:ℝ) / d := by
    dsimp [u,p,Chain.cumulative,Chain.compressed,prefixNum]
    rw [Nat.cast_sum,sum_div]
    refine sum_congr rfl fun i _ => ?_
    split
    · exact heat_ratio s hs he obs x hsize _
    · simp
  have htot : ∑ i, p i = 1 := by
    rw [← hp.rows x]
    exact (Chain.positive_sum e _ fun y h => le_antisymm (le_of_not_gt h) (hp.prob x y)).symm
  have hle : Chain.cumulative p j ≤ 1 := by
    rw [← htot]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    · exact hp.prob x _
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [heq,div_le_iff₀ hd',one_mul] at hle
  have hu : u ≤ d := by exact_mod_cast hle
  refine ⟨hu,?_,?_⟩
  · rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hu hbit) (by positivity)
  · rw [heq, ← mul_div_assoc, ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow,
      ← Nat.cast_mul, Nat.floor_div_eq_div]

end AO.Profiles
