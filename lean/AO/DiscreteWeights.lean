import AO.DiscreteFibre
import AO.DirectTilt

/-! On a two-rank fibre all factors outside the three affected
increments are constant. The two internal tilted denominators cancel. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation AO.Flats AO.Flats.Graphic AO.Direct
namespace AO.Discrete

lemma cancel {a d e A B : ℝ} (ha : 0 < a) (hd : 0 < d) (he : 0 < e)
    (hA : 0 < A) (hB : 0 < B) (u v : ℝ) :
    a/A * (d/B * e) * (a*B / ((a+d)*A) * (A/(a*d)*u)^2 +
      e*A / ((d+e)*B) * (B/(d*e)*v)^2 + 2 * (A/(a*d)*u) * (B/(d*e)*v)) =
      Q a (a+d) (a+d+e) u v := by
  have had := add_pos ha hd
  have hde := add_pos hd he
  unfold Q
  rw [add_sub_cancel_left,add_sub_cancel_left,
    show a+d+e-a = d+e from by ring]
  field_simp
  ring

variable {V E : Type} [Fintype E] {G : Graph V E} {n : ℕ}
  (z : Flag G n) (i j : Fin (n-1)) (hi : j.val = i.val+1)

def outside (z : Flag G n) (i j : Fin (n-1)) :=
  (∏ k ∈ ((univ.erase (left i)).erase (right i)).erase (right j), tiltTerm z k) /
    adj (Fintype.card E) (z.val (right j).succ).card

lemma outside_pos : 0 < outside z i j := by
  refine div_pos (prod_pos fun k _ => ?_) (adj_card _ _)
  exact div_pos (by exact_mod_cast delta_pos z k) (adj_card _ _)

include hi in
lemma outside_eq (w : Graphic.pair z i j) : outside w.val i j = outside z i j := by
  have he := high_eq z i j hi w
  unfold high at he
  unfold outside
  rw [he]
  congr 1
  apply prod_congr rfl
  intro k hk
  simp only [mem_erase,mem_univ,and_true] at hk
  have h₁ : k.val ≠ i.val := fun h => hk.2.2 (Fin.ext h)
  have h₂ : k.val ≠ i.val + 1 := fun h => hk.2.1 (Fin.ext h)
  have h₃ : k.val ≠ j.val + 1 := fun h => hk.1 (Fin.ext h)
  have h₄ : k.val ≠ j.val := by omega
  rw [tiltTerm,tiltTerm,delta,delta,w.property k.succ (by simpa using h₁)
    (by simpa using h₄),w.property k.castSucc h₂ h₃]

include hi in
lemma tilt_factor :
    Direct.weight z = outside z i j *
      (tiltTerm z (left i) * (tiltTerm z (right i) * (delta z (right j):ℝ))) := by
  have h₁ : right i ∈ univ.erase (left i) := by simp [right,left]
  have h₂ : right j ∈ (univ.erase (left i)).erase (right i) := by
    simp [right,left,hi]
    omega
  rw [Direct.weight, ← mul_prod_erase univ _ (mem_univ (left i)),
    ← mul_prod_erase _ _ h₁, ← mul_prod_erase _ _ h₂]
  unfold outside tiltTerm
  ring

def localTerm (i j : Fin (n-1)) (x : Flag G n) (u v : ℝ) :=
  rightShare i x * (rate i x * u)^2 + leftShare j x * (rate j x * v)^2 +
  2 * (rate i x * u) * (rate j x * v)

include hi in
lemma cancel_flag (u v : ℝ) :
    Direct.weight z * localTerm i j z u v = outside z i j *
      Q (delta z (left i)) ((delta z (left i) : ℝ) + delta z (right i))
      ((delta z (left i) : ℝ) + delta z (right i) + delta z (right j)) u v := by
  rw [tilt_factor z i j hi, mul_assoc]
  have hri : right i = left j := Fin.ext hi.symm
  have hli : (left j).castSucc = (left i).succ := Fin.ext hi
  have hd : (right i).castSucc = (left i).succ := rfl
  have he : ((z.val (left i).castSucc).card:ℝ) + delta z (left i) + delta z (right i) =
      (z.val (right i).succ).card := by rw [size_add,← hd,size_add]
  unfold tiltTerm localTerm rightShare leftShare β γ rate
  rw [he,size_add,size_add,hli,← hri]
  exact congrArg (outside z i j * ·)
    (cancel (by exact_mod_cast delta_pos z (left i)) (by exact_mod_cast delta_pos z (right i))
      (by exact_mod_cast delta_pos z (right j)) (adj_card z (left i)) (adj_card z (right i)) u v)

omit [Fintype E] in
private lemma size_diff {L M U : Finset E} (h : L ⊆ M) (h' : M ⊆ U) :
    ((M \ L).card:ℝ) + (U \ M).card = (U \ L).card := by
  have h₁ := card_sdiff_add_card_eq_card h
  have h₂ := card_sdiff_add_card_eq_card h'
  have h₃ := card_sdiff_add_card_eq_card (h.trans h')
  exact_mod_cast (show (M \ L).card + (U \ M).card = (U \ L).card by omega)

include hi in
lemma local_eq (w : Graphic.pair z i j) (u v : ℝ) :
    Direct.weight w.val * localTerm i j w.val u v =
      outside z i j * Q (a z i j (point z i j hi w)) (b z i j (line z i j hi w)) (c z i j) u v := by
  rw [cancel_flag _ i j hi,outside_eq z i j hi]
  have h₁ : (delta w.val (left i) : ℝ) = a z i j (point z i j hi w) := by
    change ((mid w.val i \ low w.val i).card:ℝ) = (mid w.val i \ low z i).card
    rw [low_eq z i j hi w]
  have h₂ : (delta w.val (left i) : ℝ) + delta w.val (right i) = b z i j (line z i j hi w) := by
    change ((mid w.val i \ low w.val i).card:ℝ) + (high w.val i \ mid w.val i).card =
      (mid w.val j \ low z i).card
    rw [← low_eq z i j hi w,high_mid _ _ _ hi]
    exact size_diff (low_mid _ _).sub (mid_mid _ _ _ hi).sub
  have h₃ : b z i j (line z i j hi w) + delta w.val (right j) = c z i j := by
    change ((mid w.val j \ low z i).card:ℝ) + (high w.val j \ mid w.val j).card =
      (high z j \ low z i).card
    rw [← low_eq z i j hi w,← high_eq z i j hi w]
    exact size_diff ((low_mid _ _).sub.trans (mid_mid _ _ _ hi).sub) (mid_high _ _).sub
  rw [h₂,h₃,h₁]

end AO.Discrete
