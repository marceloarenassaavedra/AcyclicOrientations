import AO.Average
import AO.Profiles
import Mathlib.Data.Set.Card

/-! Recursion at the last cut of a flag. The index of a profile in the
resulting list distinguishes different choices of cuts and shuffles. -/
noncomputable section
open scoped Classical
namespace AO.Profiles
open AO.Orientation Finset
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

def lastStep (a : ℕ) (l k : List (List ℕ)) :=
  if a = 0 then [] else (interleave l k).map (a :: ·)

def pick (x : V) (S : Set V) (hs : S.Nonempty) : V :=
  if h : (S \ {x}).Nonempty then h.choose else hs.choose

omit [Fintype V] in
lemma pick_mem (x : V) (S : Set V) (hs : S.Nonempty) : pick x S hs ∈ S := by
  unfold pick
  split
  · next h => exact h.choose_spec.1
  · exact hs.choose_spec

variable (avoid : V)

def profiles (avoid : V) : ℕ → Set V → V → List (List ℕ)
  | 0, S, u => if S = {u} then [[]] else []
  | d+1, S, u =>
    if edgeCount G S = 0 then (if S = {u} then [[]] else [])
    else (univ : Finset (Piece S u)).toList.flatMap fun W =>
      lastStep (crossCount G S W.val) (profiles avoid d (S \ W.val) u)
        (profiles avoid d W.val (pick avoid _ W.property.2.1))

variable {S : Set V} {u : V}

lemma base_profile (n : ℕ) (he : edgeCount G S = 0) :
    profiles G avoid n S u = if S = {u} then [[]] else [] := by
  cases n <;> simp [profiles, he]

lemma profiles_ok (d : ℕ) (hu : u ∈ S) (he : edgeCount G S ≤ d)
    {xs : List ℕ} (hx : xs ∈ profiles G avoid d S u) :
    good xs ∧ xs.sum = edgeCount G S ∧ xs.length+1 = S.ncard := by
  induction d generalizing S u xs with
  | zero =>
    rw [base_profile G avoid 0 (Nat.eq_zero_of_le_zero he)] at hx
    split at hx
    · next h =>
      subst S
      simp at hx
      subst xs
      simp [good, Nat.eq_zero_of_le_zero he]
    · simp at hx
  | succ d ih =>
    by_cases hb : edgeCount G S = 0
    · rw [base_profile G avoid _ hb] at hx
      split at hx
      · next h =>
        subst S
        simp at hx
        subst xs
        simp [good,hb]
      · simp at hx
    rw [profiles, if_neg hb, List.mem_flatMap] at hx
    obtain ⟨W,_,hw⟩ := hx
    unfold lastStep at hw
    split at hw
    · simp at hw
    next hc =>
      rw [List.mem_map] at hw
      obtain ⟨z,hz,rfl⟩ := hw
      unfold interleave at hz
      rw [List.mem_flatMap] at hz
      obtain ⟨x,hx,hz⟩ := hz
      rw [List.mem_flatMap] at hz
      obtain ⟨y,hy,hz⟩ := hz
      have hs := edgeCount_split G W.property.1
      obtain ⟨gx,sx,lx⟩ := ih (S := S \ W.val) (u := u)
        ⟨hu,W.property.2.2⟩ (by omega) hx
      obtain ⟨gy,sy,ly⟩ := ih (S := W.val) (pick_mem avoid _ W.property.2.1) (by omega) hy
      obtain ⟨gz,sz,lz⟩ := shuffle_data gx gy hz
      refine ⟨good_cons.mpr ⟨Nat.pos_of_ne_zero hc,gz⟩, ?_, ?_⟩
      · rw [List.sum_cons, sz, sx, sy, ← hs]
      · rw [List.length_cons, lz]
        have card := Set.ncard_diff_add_ncard_of_subset W.property.1
        omega

lemma lastStep_total (l k : List (List ℕ)) (a b c : ℕ)
    (hl : ∀ x ∈ l, good x ∧ x.sum = b)
    (hk : ∀ y ∈ k, good y ∧ y.sum = c) :
    Z (lastStep a l k) = a / (↑(a + (b+c)) : ℝ) * Z l * Z k := by
  by_cases ha : a = 0
  · simp [lastStep,ha,Z]
  have hw : ∀ z ∈ interleave l k, z.sum = b+c := by
    intro z hz
    unfold interleave at hz
    rw [List.mem_flatMap] at hz
    obtain ⟨x,hx,hz⟩ := hz
    rw [List.mem_flatMap] at hz
    obtain ⟨y,hy,hz⟩ := hz
    rw [(shuffle_data (hl x hx).1 (hk y hy).1 hz).2.1, (hl x hx).2, (hk y hy).2]
  rw [lastStep, if_neg ha, Z_join hw, interleave_weight l k
    (fun x hx => (hl x hx).1) (fun y hy => (hk y hy).1), mul_assoc]

theorem profiles_unfold (d : ℕ) (hu : u ∈ S)
    (hs : 0 < edgeCount G S) (he : edgeCount G S ≤ d+1) :
    Z (profiles G avoid (d+1) S u) =
      ∑ W : Piece S u, ((crossCount G S W.val : ℝ) / edgeCount G S) *
        Z (profiles G avoid d (S \ W.val) u) *
        Z (profiles G avoid d W.val (pick avoid _ W.property.2.1)) := by
  rw [profiles, if_neg hs.ne', Z_flat, ← List.sum_toFinset _ (nodup_toList _),
    toList_toFinset]
  apply sum_congr rfl
  intro W _
  by_cases hc : crossCount G S W.val = 0
  · simp [lastStep,hc,Z]
  have h := edgeCount_split G W.property.1
  rw [h]
  apply lastStep_total
  · intro x hx
    have t := profiles_ok G avoid d (S := S \ W.val) (u := u)
      ⟨hu,W.property.2.2⟩ (by omega) hx
    exact ⟨t.1,t.2.1⟩
  · intro y hy
    have t := profiles_ok G avoid d (S := W.val) (pick_mem avoid _ W.property.2.1) (by omega) hy
    exact ⟨t.1,t.2.1⟩


theorem total (hG : Loopless G) (d : ℕ) (hu : u ∈ S) (he : edgeCount G S ≤ d) :
    Z (profiles G avoid d S u) = (AO.Orientation.Z G S u : ℝ) := by
  by_cases h0 : edgeCount G S = 0
  · rw [base_profile G avoid _ h0, Z_zero_edges G h0]
    by_cases h : S = {u} <;> simp [Z, h, weight]
  induction d generalizing S u with
  | zero => omega
  | succ d ih =>
    rw [profiles_unfold G avoid d hu (Nat.pos_of_ne_zero h0) he,
      average_cut G hG hu (Nat.pos_of_ne_zero h0)]
    apply sum_congr rfl
    intro W _
    by_cases hc : crossCount G S W.val = 0
    · simp [hc]
    have h := edgeCount_split G W.property.1
    have lower {D : Set V} {a : V} (ha : a ∈ D) (hd : edgeCount G D ≤ d) :
        Z (profiles G avoid d D a) = (AO.Orientation.Z G D a : ℝ) := by
      by_cases hb : edgeCount G D = 0
      · rw [base_profile G avoid _ hb, Z_zero_edges G hb]
        by_cases eq : D = {a} <;> simp [Z, eq, weight]
      exact ih ha hd hb
    rw [lower (D := S \ W.val) (a := u) ⟨hu,W.property.2.2⟩ (by omega),
      lower (pick_mem avoid W.val W.property.2.1) (by omega),
      root_independent G (pick_mem avoid W.val W.property.2.1) W.property.2.1.choose_spec]

lemma Z_get (l : List (List ℕ)) : ∑ i, weight (l.get i) = Z l := by
  have h := @List.sum_ofFn ℝ _ _ (fun i => weight (l.get i))
  rw [← h]
  unfold Z
  exact congrArg List.sum (by
    conv => rhs; rw [← List.ofFn_get l, List.map_ofFn]
    rfl)

def states (S : Set V) (u : V) := profiles G avoid (edgeCount G S) S u

theorem normalized_cone (hG : Loopless G) (av : Option V) :
    (∑ i, weight ((states (cone G) av Set.univ none).get i)) = (count G : ℝ) := by
  rw [Z_get, states, total _ _ (loopless_cone G hG) _ (Set.mem_univ _) le_rfl,
    cone_identity]

end AO.Profiles

