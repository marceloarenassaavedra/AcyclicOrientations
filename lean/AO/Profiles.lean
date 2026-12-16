import AO.Sampling

/-! A profile records the layer sizes of a flag
in *reverse* order. Lists of profiles retain multiplicities. In particular two
different shuffles that yield the same list are counted twice. -/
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

def shuffle : List ℕ → List ℕ → List (List ℕ)
  | [], ys => [ys]
  | x::xs, [] => [x::xs]
  | x::xs, y::ys => ((shuffle xs (y::ys)).map (x :: ·)) ++
      ((shuffle (x::xs) ys).map (y :: ·))
termination_by xs ys => xs.length + ys.length

theorem shuffle_data {xs ys z : List ℕ} (hx : good xs) (hy : good ys)
    (hz : z ∈ shuffle xs ys) :
    good z ∧ z.sum = xs.sum + ys.sum ∧ z.length = xs.length + ys.length := by
  induction xs generalizing ys z with
  | nil => simp [shuffle] at hz; subst z; simp [hy]
  | cons x xs ih =>
    induction ys generalizing z with
    | nil => simp [shuffle] at hz; subst z; simp [hx]
    | cons y ys jh =>
      rw [shuffle, List.mem_append, List.mem_map, List.mem_map] at hz
      rcases hz with ⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩
      · obtain ⟨h,hs,hl⟩ := ih (good_cons.mp hx).2 hy hw
        refine ⟨good_cons.mpr ⟨(good_cons.mp hx).1,h⟩, ?_, ?_⟩
        all_goals simp only [List.sum_cons, List.length_cons] at *; omega
      · obtain ⟨h,hs,hl⟩ := jh (good_cons.mp hy).2 hw
        refine ⟨good_cons.mpr ⟨(good_cons.mp hy).1,h⟩, ?_, ?_⟩
        all_goals simp only [List.sum_cons, List.length_cons] at *; omega

def Z (l : List (List ℕ)) : ℝ := (l.map weight).sum

theorem Z_join {l : List (List ℕ)} {N : ℕ} (h : ∀ z ∈ l, z.sum = N) (a : ℕ) :
    Z (l.map (a :: ·)) = (a : ℝ) / ↑(a + N) * Z l := by
  unfold Z
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro z hz
  simp [Function.comp, weight, h z hz]

theorem Z_append (l k : List (List ℕ)) : Z (l++k) = Z l + Z k := by
  simp [Z]

theorem shuffle_weight {xs ys : List ℕ} (hx : good xs) (hy : good ys) :
    Z (shuffle xs ys) = weight xs * weight ys := by
  induction xs generalizing ys with
  | nil => simp [Z, shuffle, weight]
  | cons x xs ih =>
    induction ys with
    | nil => simp [Z, shuffle, weight]
    | cons y ys jh =>
      have hx' := good_cons.mp hx
      have hy' := good_cons.mp hy
      rw [shuffle, Z_append, Z_join (fun z hz => (shuffle_data hx'.2 hy hz).2.1),
        Z_join (fun z hz => (shuffle_data hx hy'.2 hz).2.1), ih hx'.2 hy, jh hy'.2]
      simp only [List.sum_cons, weight, Nat.cast_add]
      have px : 0 < (x:ℝ) := by exact_mod_cast hx'.1
      have py : 0 < (y:ℝ) := by exact_mod_cast hy'.1
      have n₁ := Nat.cast_nonneg (α := ℝ) xs.sum
      have n₂ := Nat.cast_nonneg (α := ℝ) ys.sum
      rw [show (y:ℝ) + (x + (xs.sum : ℝ) + ys.sum) = x + (xs.sum + (y + (ys.sum : ℝ))) by ring]
      generalize (xs.sum : ℝ) = A at *
      generalize (ys.sum : ℝ) = B at *
      have d₁ : (x : ℝ) + A ≠ 0 := by linarith
      have d₂ : (y : ℝ) + B ≠ 0 := by linarith
      have d₃ : (x : ℝ) + (A + (y + B)) ≠ 0 := by linarith
      field_simp
      ring

def interleave (l k : List (List ℕ)) := l.flatMap fun x => k.flatMap (shuffle x)

theorem Z_flat {α : Type} (l : List α) (f : α → List (List ℕ)) :
    Z (l.flatMap f) = (l.map (fun x => Z (f x))).sum := by
  induction l with
  | nil => simp [Z]
  | cons a l ih => rw [List.flatMap_cons, Z_append, ih, List.map_cons, List.sum_cons]

theorem interleave_weight (l k : List (List ℕ)) (hl : ∀ x ∈ l, good x)
    (hk : ∀ y ∈ k, good y) : Z (interleave l k) = Z l * Z k := by
  unfold interleave
  rw [Z_flat]
  have h (x : List ℕ) (hx : x ∈ l) :
      Z (k.flatMap (shuffle x)) = weight x * Z k := by
    rw [Z_flat]
    unfold Z
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    exact fun y hy => shuffle_weight (hl x hx) (hk y hy)
  rw [List.map_congr_left h]
  exact List.sum_map_mul_right _ _ _

end AO.Profiles

