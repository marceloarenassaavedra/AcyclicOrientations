import AO.FlagRatio
import AO.Integration

/-! The finite algorithm on actual graphical flags. The two sum formulas
are proved by AO.Algorithm.totals in AO.Result.
The starting-law bound uses only the sizes of the layers. -/
noncomputable section
open scoped Classical
open AO.Orientation AO.Profiles AO.Sampling AO.Flats AO.Estimator
namespace AO.Algorithm

variable {p n : ℕ} {V : Type} [Fintype V] (G : Graph V (Fin p))

abbrev H (i : Fin p) := cone (insertEdge (B G i) (G.tail i) (G.head i))
abbrev K (i : Fin p) := contract (cone (B G i)) (some (G.tail i)) (some (G.head i))
abbrev φ (i : Fin p) := coneContract (B G i) (G.tail i) (G.head i)

abbrev State (n : ℕ) (i : Fin p) := Flag (H G i) (n+1)
abbrev Reduced (n : ℕ) (i : Fin p) := Flag (K G i) n
def size (_G : Graph V (Fin p)) (i : Fin p) := Fintype.card (Option (Fin (p - (i.val+1))) ⊕ V)

lemma size_eq (i : Fin p) : size G i = Fintype.card V + (p - i.val) := by
  simp [size]
  omega

structure Totals (n : ℕ) : Prop where
  full : ∀ i, ∑ z : State G n i, weight (profile z) =
    (count (insertEdge (B G i) (G.tail i) (G.head i)) : ℝ)
  reduced : ∀ i, ∑ z : Reduced G n i, weight (profile z) =
    (count (contract (B G i) (G.tail i) (G.head i)) : ℝ)

variable (hg : Simple G) (h : Totals G n)

include hg in
theorem pos_count (i : Fin p) :
    0 < (count (insertEdge (B G i) (G.tail i) (G.head i)) : ℝ) := by
  exact_mod_cast count_pos _ (loopless_insert _ (B_loopless G hg.1 i) (hg.1 i))

include hg h in
lemma inhabited (i : Fin p) : Nonempty (State G n i) := by
  by_contra hn
  letI : IsEmpty (State G n i) := ⟨fun x => hn ⟨x⟩⟩
  have hz : ∑ z : State G n i, weight (profile z) = 0 := Finset.sum_of_isEmpty _
  exact (pos_count G hg i).ne (hz.symm.trans (h.full i))

def π (hg : Simple G) (h : Totals G n) (i : Fin p) : Chain.Law (State G n i) :=
  letI := inhabited G hg h i
  prob (H G i) (n+1)

def X (n : ℕ) (i : Fin p) : State G n i → ℝ := (φ G i).value

include hg h in
theorem expected (i : Fin p) :
    R G i = 1 - ∑ z, (π G hg h i).p z * X G n i z := by
  letI := inhabited G hg h i
  have hx := (φ G i).value_mean (loopless_ccone _ (contract_B_loopless G hg i)) n
  rw [h.reduced i,h.full i] at hx
  have hx' : ∑ z, (π G hg h i).p z * X G n i z =
    (count (contract (B G i) (G.tail i) (G.head i)) : ℝ) /
      count (insertEdge (B G i) (G.tail i) (G.head i)) := hx
  rw [hx',R]
  have := pos_count G hg i
  field_simp
  rw [deletion_contraction _ (hg.1 i), Nat.cast_add]
  ring

include hg h in
theorem start_bound (hn : Fintype.card V = n+1) (i : Fin p) (x : State G n i) :
    1 ≤ ((size G i : ℝ)^(n+1))^2 * (π G hg h i).p x := by
  letI := inhabited G hg h i
  have hm : 1 ≤ size G i := by rw [size_eq]; omega
  apply warm profile profile_good hm profile_length (fun y => (profile_sum y).le) _ x
  rw [h.full i]
  have hle : count (insertEdge (B G i) (G.tail i) (G.head i)) ≤ size G i ^ (n+1) := by
    refine (count_bound _).trans ?_
    rw [hn,size_eq,hn]
    exact Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  exact_mod_cast hle

end AO.Algorithm
