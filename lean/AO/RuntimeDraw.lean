import AO.RuntimeStep
import AO.Frequency
import AO.Integration

/-! Probability law of integer walks in the local enumeration order.
The estimates use inverse accuracy a ≥ 1 as a natural-number parameter,
and all budgets below are integer expressions. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation AO.Flats AO.Chain
namespace AO.Runtime

def restarts (p r a : ℕ) := 16*p*r^2*(8*p*a)^2
def inverseTol (p r a : ℕ) := 16*p*r*a
def factor (m r : ℕ) := 16 * m^3 * (r-1)
def rounds (p r m a : ℕ) := factor m r * (r*m + inverseTol p r a)
def digits (p r m a : ℕ) := (r-1)*m*rounds p r m a*inverseTol p r a

variable {p r m a : ℕ}

lemma inverse_pos (hp : 0 < p) (hr : 2 ≤ r) (ha : 0 < a) : 0 < inverseTol p r a := by
  show 0 < 16*p*r*a
  have hr' : 0 < r := by omega
  positivity

lemma factor_gt (hm : 1 ≤ m) (hr : 2 ≤ r) : (1:ℝ) < factor m r := by
  have hh : 1 ≤ r-1 := by omega
  have h : 1 < 16 * m^3 * (r-1) := by
    have h0 : 16 ≤ 16 * m^3 := Nat.le_mul_of_pos_right _ (by positivity)
    exact lt_of_lt_of_le (by omega : 1 < 16 * m^3) (Nat.le_mul_of_pos_right _ hh)
  exact_mod_cast h

lemma rounds_spec (hp : 0 < p) (hm : 1 ≤ m) (hr : 2 ≤ r) (ha : 0 < a) :
    0 < rounds p r m a ∧
    (factor m r : ℝ) * (Real.log ((m:ℝ)^r) + Real.log (1 / (inverseTol p r a : ℝ)⁻¹)) ≤
      rounds p r m a := by
  have hi := inverse_pos hp hr ha
  have hf : 0 < factor m r := by
    exact_mod_cast (zero_lt_one.trans (factor_gt hm hr))
  refine ⟨Nat.mul_pos hf (by omega),?_⟩
  rw [rounds,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Real.log_pow,one_div,inv_inv]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  · exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)

lemma digits_spec (hp : 0 < p) (hr : 2 ≤ r) (ha : 0 < a) (m : ℕ) :
    ((r-1:ℕ):ℝ) * m * rounds p r m a ≤
      (inverseTol p r a : ℝ)⁻¹ * 2^digits p r m a := by
  have hi : (0:ℝ) < inverseTol p r a := by exact_mod_cast inverse_pos hp hr ha
  rw [le_inv_mul_iff₀ hi,mul_comm]
  exact_mod_cast (Nat.lt_two_pow_self (n := digits p r m a)).le

lemma restart_eq (hp : 0 < p) (ha : 0 < a) (r : ℕ) :
    restarts p r a = Estimator.draws p r (a:ℝ)⁻¹ := by
  have hh : 16 * (p:ℝ) * (r:ℝ)^2 / Estimator.precision p (a:ℝ)⁻¹ ^ 2 =
      (restarts p r a : ℝ) := by
    unfold restarts Estimator.precision
    push_cast
    field_simp
    exact Or.inl (mul_comm _ _)
  rw [Estimator.draws,hh,Nat.ceil_natCast]

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
  (o : Order V E) (hg : Loopless G)

def walk (b : ℕ) (start : Flag G r) : (t : ℕ) → (Fin t → Fin b → Bool) → Flag G r
  | 0, _ => start
  | t+1, u => step o (walk b start t (Fin.tail u)) hg (bitWord b (u 0))

variable [Nonempty (Flag G r)] [Nonempty (Fin (r-1))]

def matrix (b : ℕ) (x y : Flag G r) :=
  roundedRow (heat (prob G r) obs x) (index o x hg (prob G r)) (2^b) y

local instance (priority := high) decFlag : DecidableEq (Flag G r) := fun x y => Classical.propDecidable (x = y)

lemma step_law (b : ℕ) (x y : Flag G r) :
    (∑ u : Fin b → Bool, if step o x hg (bitWord b u) = y then (1:ℝ) else 0) / (2:ℝ)^b =
      matrix o hg b x y := by
  simp_rw [step_eq]
  unfold oracle
  let K := heat_reversible (prob G r) obs
  rw [(bitWord b).sum_comp (fun u => if rowWord (K.prob x) (K.rows x)
    (index o x hg (prob G r)) u = y then (1:ℝ) else 0)]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    rowWord_law (K.prob x) (K.rows x) (index o x hg (prob G r)) (2^b) y

lemma walk_law (b : ℕ) (start : Flag G r) (t : ℕ) (y : Flag G r) :
    (∑ u : Fin t → Fin b → Bool, if walk o hg b start t u = y then (1:ℝ) else 0) /
      (2:ℝ)^(b*t) = Chain.dist (matrix o hg b) start t y := by
  induction t generalizing y with
  | zero => by_cases h : start = y <;> simp [walk,Chain.dist,h,eq_comm]
  | succ t ih =>
    let e := Fin.consEquiv (fun _ : Fin (t+1) => Fin b → Bool)
    rw [← e.sum_comp,Fintype.sum_prod_type,sum_comm,Nat.mul_succ,add_comm (b*t),pow_add,
      ← div_div]
    have he (u : Fin b → Bool) (v : Fin t → Fin b → Bool) :
        walk o hg b start (t+1) (e (u,v)) = step o (walk o hg b start t v) hg (bitWord b u) := by
      change walk o hg b start (t+1) (Fin.cons (α := fun _ => Fin b → Bool) u v) = _
      rw [walk,Fin.tail_cons,Fin.cons_zero]
    simp only [he]
    rw [sum_div]
    simp_rw [step_law]
    rw [Chain.dist,forward]
    simp_rw [← ih]
    simp only [div_mul_eq_mul_div,← sum_div,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    simp

lemma rows (b : ℕ) (x : Flag G r) : ∑ y, matrix o hg b x y = 1 := by
  have h := heat_reversible (prob G r) obs
  exact roundedRow_total _ (h.prob x) (h.rows x) (by positivity)

omit [Nonempty (Fin (r-1))] in
lemma prob_nonneg (b : ℕ) (x y : Flag G r) : 0 ≤ matrix o hg b x y := by
  unfold matrix roundedRow
  split
  · exact gridMass_nonneg (fun j => ((index o x hg (prob G r)).symm j).property.le) _ _
  · exact le_rfl

def law (b : ℕ) (start : Flag G r) (t : ℕ) : Sampling.Law (Flag G r) :=
  ⟨Chain.dist (matrix o hg b) start t,dist_prob (prob_nonneg o hg b) start t,
    dist_total (rows o hg b) start t⟩

theorem walk_freq (b : ℕ) (start : Flag G r) (t : ℕ) (y : Flag G r) :
    Sampling.freq (walk o hg b start t) y = (law o hg b start t).mass y := by
  unfold Sampling.freq
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  exact walk_law o hg b start t y

lemma precision (hp : 0 < p) (hr : 2 ≤ r) (ha : 0 < a) (hm : 1 ≤ Fintype.card E)
    (start : Flag G r) (hw : 1 ≤ (((Fintype.card E : ℝ)^r)^2) * (prob G r).p start)
    (hgap : Gap (prob G r) (heat (prob G r) obs) (factor (Fintype.card E) r)) :
    (∑ y, |(law o hg (digits p r (Fintype.card E) a) start
      (rounds p r (Fintype.card E) a)).mass y - (prob G r).p y|) ≤
      Estimator.precision p (a:ℝ)⁻¹ / r := by
  let m := Fintype.card E
  let T := rounds p r m a
  let b := digits p r m a
  have hd : 0 < (inverseTol p r a : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast inverse_pos hp hr ha)
  obtain ⟨ht,hT⟩ := rounds_spec hp hm hr ha
  have hs := digits_spec hp hr ha m
  have hc : ∀ x : Flag G r, ∑ y, |matrix o hg b x y - heat (prob G r) obs x y| ≤
      (inverseTol p r a : ℝ)⁻¹ / T := by
    intro x
    refine (roundedRow_error (index o x hg (prob G r))
      ((heat_reversible _ _).prob x) (by positivity : 0 < (2:ℕ)^b)).trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (show (0:ℝ) < T by exact_mod_cast ht)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (support_length o x hg))
      (Nat.cast_nonneg _)).trans (by rw [Nat.cast_mul]; exact hs)
  have aux := budget (prob G r) obs start (by positivity : (0:ℝ) < (Fintype.card E : ℝ)^r)
    (factor_gt hm hr) hw hgap hd ht hT (prob_nonneg o hg b) (rows o hg b) hc
  refine aux.trans (le_of_eq ?_)
  unfold Estimator.precision inverseTol
  push_cast
  field_simp
  ring

end AO.Runtime
