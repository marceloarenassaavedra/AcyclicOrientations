import AO.Flats

/-! A concave perturbation of the cumulative cardinalities, used only
for the spectral estimate. The sampler still uses the original law. -/
open Finset AO.Orientation AO.Flats AO.Chain
open scoped Classical
noncomputable section
namespace AO.Direct

def eps (m : ℝ) := 1/(4*m^2)
def adj (m t : ℝ) := t - eps m * t^2
def β (m p a d : ℝ) := a * adj m (p+a+d) / ((a+d)*adj m (p+a))
def γ (m p a d : ℝ) := d * adj m p / ((a+d)*adj m (p+a))
def speed (m p a d : ℝ) := adj m (p+a) / (a*d)

theorem eps_pos {m : ℝ} (hm : 0 < m) : 0 < eps m := by
  unfold eps; positivity

theorem adj_factor (m t : ℝ) : adj m t = t * (1 - eps m * t) := by
  unfold adj; ring

theorem small {m t : ℝ} (hm : 1 ≤ m) (ht : t ≤ m) : eps m * t ≤ 1 / 4 := by
  have hp : 0 < m := zero_lt_one.trans_le hm
  rw [eps, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

theorem adj_pos {m t : ℝ} (ht : 1 ≤ t) (hm : t ≤ m) : 0 < adj m t := by
  rw [adj_factor]
  exact mul_pos (by linarith) (by linarith [small (ht.trans hm) hm])

theorem adj_nonneg {m t : ℝ} (hm : 1 ≤ m) (ht : 0 ≤ t) (htm : t ≤ m) :
    0 ≤ adj m t := by
  rw [adj_factor]
  exact mul_nonneg ht (by linarith [small hm htm])

theorem adj_le (m t : ℝ) : adj m t ≤ t := by
  unfold adj eps
  exact sub_le_self _ (by positivity)

theorem surplus {m p a d : ℝ} (ha : 0 < a) (hd : 0 < d) (h : 0 < adj m (p+a)) :
    (1 - β m p a d - γ m p a d) * speed m p a d = eps m := by
  have h0 := add_pos ha hd
  unfold β γ speed
  field_simp
  unfold adj
  ring

variable {V E : Type} [Fintype E] {G : Graph V E} {r : ℕ}

def tiltTerm (x : Flag G r) (i : Fin r) :=
  (delta x i : ℝ) / adj (Fintype.card E) (x.val i.succ).card
def weight (x : Flag G r) := ∏ i, tiltTerm x i
def rate (i : Fin (r-1)) (x : Flag G r) :=
  adj (Fintype.card E) (x.val (left i).succ).card /
    ((delta x (left i) : ℝ) * (delta x (right i) : ℝ))
def rightShare (i : Fin (r-1)) (x : Flag G r) :=
  β (Fintype.card E) (x.val (left i).castSucc).card (delta x (left i)) (delta x (right i))
def leftShare (i : Fin (r-1)) (x : Flag G r) :=
  γ (Fintype.card E) (x.val (left i).castSucc).card (delta x (left i)) (delta x (right i))

theorem card_pos (x : Flag G r) (i : Fin r) : (1:ℝ) ≤ (x.val i.succ).card := by
  exact_mod_cast (show 1 ≤ (x.val i.succ).card from
    (Nat.zero_le _).trans_lt (card_lt_card (level_lt x i)))

theorem adj_card (x : Flag G r) (i : Fin r) :
    0 < adj (Fintype.card E) (x.val i.succ).card :=
  adj_pos (card_pos x i) (Nat.cast_le.mpr (card_le_univ _))

theorem weight_pos (x : Flag G r) : 0 < weight x :=
  Finset.prod_pos fun i _ => div_pos (by exact_mod_cast delta_pos x i) (adj_card x i)

def TiltLaw (G : Graph V E) (r : ℕ) [Nonempty (Flag G r)] : Law (Flag G r) :=
  normalize weight weight_pos

theorem rate_pos (i : Fin (r-1)) (x : Flag G r) : 0 < rate i x := by
  have := delta_pos x (left i)
  have := delta_pos x (right i)
  exact div_pos (adj_card _ _) (by positivity)

theorem rate_le (i : Fin (r-1)) (x : Flag G r) : rate i x ≤ Fintype.card E := by
  apply le_trans (div_le_self (adj_card _ _).le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (delta_pos x (left i)))
      (by exact_mod_cast (delta_pos x (right i)))))
  exact (adj_le _ _).trans (Nat.cast_le.mpr (card_le_univ _))

theorem size_add (x : Flag G r) (i : Fin r) :
    ((x.val i.castSucc).card : ℝ) + delta x i = (x.val i.succ).card := by
  rw [add_comm]
  exact_mod_cast delta_eq x i

theorem rate_speed (i : Fin (r-1)) (x : Flag G r) :
    rate i x = speed (Fintype.card E) (x.val (left i).castSucc).card
      (delta x (left i)) (delta x (right i)) := by
  unfold speed; rw [size_add]; rfl

theorem rate_surplus (i : Fin (r-1)) (x : Flag G r) :
    (1 - rightShare i x - leftShare i x) * rate i x = eps (Fintype.card E) := by
  rw [rate_speed]
  exact surplus (by exact_mod_cast delta_pos x (left i))
    (by exact_mod_cast delta_pos x (right i)) (by rw [size_add]; exact adj_card x _)

theorem rate_factor (i : Fin (r-1)) (x : Flag G r) :
    weight x * rate i x =
    (∏ j ∈ (univ.erase (left i)).erase (right i), tiltTerm x j) /
      adj (Fintype.card E) (x.val (right i).succ).card := by
  have h : right i ∈ univ.erase (left i) := by simp [right,left]
  rw [weight, ← Finset.mul_prod_erase univ (tiltTerm x) (mem_univ (left i)),
    ← Finset.mul_prod_erase _ (tiltTerm x) h]
  have hp := adj_card x (left i)
  have hp' := adj_card x (right i)
  have ha : 0 < (delta x (left i) : ℝ) := by exact_mod_cast delta_pos x _
  have hd : 0 < (delta x (right i) : ℝ) := by exact_mod_cast delta_pos x _
  have alg (a d p q z : ℝ) (ha : 0 < a) (hd : 0 < d) (hp : 0 < p) (hq : 0 < q) :
      a/p * (d/q * z) * (p/(a*d)) = z/q := by field_simp; ring
  exact alg _ _ _ _ _ ha hd hp hp'

theorem rate_const [Nonempty (Flag G r)] (i : Fin (r-1)) {y x : Flag G r}
    (h : obs i y = obs i x) :
    (TiltLaw G r).p y * rate i y = (TiltLaw G r).p x * rate i x := by
  simp only [TiltLaw, normalize,div_mul_eq_mul_div,rate_factor]
  have hr := obs_eq h (right i).succ (by simp [right])
  rw [hr]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hj
  have hr : j.val ≠ i.val+1 := fun h' => hj.1 (Fin.ext h')
  have hl : j.val ≠ i.val := fun h' => hj.2 (Fin.ext h')
  rw [tiltTerm,tiltTerm,delta,delta,obs_eq h j.succ (by simpa using hl),obs_eq h j.castSucc hr]

end AO.Direct
