import AO.Sampling

/-! A profile records the layer sizes of a flag
in *reverse* order. Lists of profiles retain multiplicities. In particular two
distinct flags can have the same profile. -/
open Finset
noncomputable section
namespace AO.Profiles
def weight : List ℕ → ℝ
  | [] => 1
  | a :: xs => (a : ℝ) / ↑(a + xs.sum) * weight xs

def good (xs : List ℕ) : Prop := ∀ a ∈ xs, 0 < a

theorem good_cons {a : ℕ} {xs : List ℕ} : good (a :: xs) ↔ 0 < a ∧ good xs := by
  simp [good]

theorem size_lower {xs : List ℕ} (h : good xs) : xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := good_cons.mp h
    simp only [List.length_cons, List.sum_cons]
    have := ih hx
    omega

theorem weight_pos {xs : List ℕ} (hx : good xs) : 0 < weight xs := by
  induction xs with
  | nil => simp [weight]
  | cons a xs ih =>
    obtain ⟨ha,hy⟩ := good_cons.mp hx
    rw [weight]
    exact mul_pos (div_pos (by positivity) (by positivity)) (ih hy)

end AO.Profiles
