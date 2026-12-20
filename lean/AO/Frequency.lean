import AO.Confidence

/-! Exact probabilities on a uniformly chosen finite input, including
dependent products of input spaces. -/
open Finset
open scoped Classical
noncomputable section
namespace AO.Sampling

variable {A X : Type} [Fintype A]

def freq (w : A → X) (x : X) :=
  (∑ a, if w a = x then (1:ℝ) else 0) / (Fintype.card A : ℝ)

theorem avg_freq [Fintype X] (w : A → X) (Q : Law X)
    (h : ∀ x, freq w x = Q.mass x) (f : X → ℝ) :
    (∑ a, f (w a)) / (Fintype.card A : ℝ) = Q.avg f := by
  unfold Law.avg
  simp_rw [← h]
  simp only [freq,div_mul_eq_mul_div,← sum_div,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

variable {I : Type} [Fintype I] [DecidableEq I] {B Y : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Fintype (Y i)]

theorem freq_pi (w : ∀ i, B i → Y i) (Q : ∀ i, Law (Y i))
    (h : ∀ i x, freq (w i) x = (Q i).mass x) (x : ∀ i, Y i) :
    freq (fun a : ∀ i, B i => fun i => w i (a i)) x = (Law.independent Q).mass x := by
  change _ = ∏ i, (Q i).mass (x i)
  simp_rw [← h, freq]
  rw [prod_div_distrib,Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases e : (fun i => w i (a i)) = x
  · rw [if_pos e]
    symm
    exact prod_eq_one (fun i _ => if_pos (congrFun e i))
  · rw [if_neg e]
    simp only [funext_iff, not_forall] at e
    obtain ⟨j,he⟩ := e
    exact (prod_eq_zero (mem_univ j) (if_neg he)).symm

theorem freq_restarts (w : ∀ i, B i → Y i) (Q : ∀ i, Law (Y i))
    (h : ∀ i x, freq (w i) x = (Q i).mass x)
    (M : ℕ) (x : ∀ i, Fin M → Y i) :
    freq (fun a : ∀ i, Fin M → B i => fun i j => w i (a i j)) x =
    (Law.independent (T := fun i => Fin M → Y i) (fun i => (Q i).iid M)).mass x := by
  apply freq_pi (B := fun i => Fin M → B i) (Y := fun i => Fin M → Y i)
    (fun i a j => w i (a j)) (fun i => (Q i).iid M)
  intro i
  exact freq_pi (B := fun _ : Fin M => B i) (Y := fun _ : Fin M => Y i)
    (fun _ => w i) (fun _ => Q i) (fun _ => h i)

end AO.Sampling
