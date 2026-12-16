import AO.Orientation
import AO.Estimation

/-!
# The actual deletion sequence and telescoping identity

Edge labels can be enumerated in any order without changing the count.
At stage i we delete the original edge i, leaving only edges strictly
larger than i in the residual graph B.
-/
noncomputable section
open Classical
namespace AO.Orientation

variable {V E J : Type*}

def Simple (G : Graph V E) : Prop :=
  Loopless G ∧ ∀ e f, (G.tail e = G.tail f ∧ G.head e = G.head f) ∨
    (G.tail e = G.head f ∧ G.head e = G.tail f) → e = f

def reindex (G : Graph V E) (ι : J ≃ E) : Graph V J := ⟨G.tail ∘ ι, G.head ∘ ι⟩

theorem count_reindex [Fintype E] [Fintype J] (G : Graph V E) (ι : J ≃ E) :
    count (reindex G ι) = count G := by
  symm
  unfold count
  refine Fintype.sum_equiv (ι.symm.arrowCongr (Equiv.refl Bool)) _ _ ?_
  intro s
  apply if_congr _ rfl rfl
  change Ranked G s ↔ Ranked (reindex G ι) (fun j => s (ι j))
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,fun j => h (ι j)⟩
  · rintro ⟨f,h⟩
    refine ⟨f,fun e => ?_⟩
    obtain ⟨j,rfl⟩ := ι.surjective e
    exact h j

theorem simple_reindex (G : Graph V E) (ι : J ≃ E) (h : Simple G) :
    Simple (reindex G ι) :=
  ⟨fun j => h.1 (ι j), fun e f hf => ι.injective (h.2 (ι e) (ι f) hf)⟩

theorem count_no_edges (G : Graph V E) [Fintype E] [IsEmpty E] : count G = 1 := by
  have rank (s : E → Bool) : Ranked G s := ⟨fun _ => 0,fun e => isEmptyElim e⟩
  simp [count,rank,Fintype.card_fun]

variable {p : ℕ} (G : Graph V (Fin p))

def offset (j : ℕ) (k : Fin (p - j)) : Fin p := ⟨j+k.val, by omega⟩

def suffix (j : ℕ) : Graph V (Fin (p-j)) :=
  ⟨G.tail ∘ offset j, G.head ∘ offset j⟩

def B (i : Fin p) := suffix G (i.val+1)
def a (j : ℕ) := count (suffix G j)

theorem a_zero : a G 0 = count G := by
  have eq : suffix G 0 = G := by
    cases G with
    | mk t h =>
      have key : offset (p := p) 0 = id := by
        funext k
        apply Fin.ext
        exact Nat.zero_add _
      simp [suffix,key]
  unfold a
  rw [eq]

theorem a_end : a G p = 1 := by
  letI : IsEmpty (Fin (p-p)) := ⟨fun z => by have := z.isLt; omega⟩
  exact count_no_edges (suffix G p)

theorem suffix_loopless (h : Loopless G) (j : ℕ) :
    Loopless (suffix G j) := fun k => h (offset j k)

theorem B_loopless (h : Loopless G) (i : Fin p) :
    Loopless (B G i) := suffix_loopless G h _

theorem contract_B_loopless (h : Simple G) (i : Fin p) :
    Loopless (contract (B G i) (G.tail i) (G.head i)) := by
  intro k
  let e := offset (p := p) (i.val+1) k
  have ne : e ≠ i := by
    intro e_eq
    have he : i.val+1+k.val = i.val := congrArg Fin.val e_eq
    omega
  change merge (G.tail i) (G.head i) (G.tail e) ≠
      merge (G.tail i) (G.head i) (G.head e)
  unfold merge
  split_ifs with ht hh
  · exact fun _ => h.1 e (ht.trans hh.symm)
  · exact fun hEq => ne (h.2 e i (.inl ⟨ht,hEq.symm⟩))
  · exact fun hEq => ne (h.2 e i (.inr ⟨hEq,by assumption⟩))
  · exact h.1 e

def stageEquiv (i : Fin p) : Option (Fin (p - (i.val+1))) ≃ Fin (p - i.val) where
  toFun
    | none => ⟨0,by omega⟩
    | some k => ⟨k.val+1,by omega⟩
  invFun k := if h : k.val = 0 then none else some ⟨k.val-1,by omega⟩
  left_inv k := by
    cases k with
    | none => simp
    | some k => simp
  right_inv k := by
    dsimp
    by_cases hz : k.val = 0
    · rw [dif_pos hz]
      apply Fin.ext
      exact Eq.symm hz
    · rw [dif_neg hz]
      apply Fin.ext
      dsimp
      omega

theorem count_stage (i : Fin p) :
    count (insertEdge (B G i) (G.tail i) (G.head i)) = a G i.val := by
  have eq : insertEdge (B G i) (G.tail i) (G.head i) =
      reindex (suffix G i.val) (stageEquiv i) := by
    unfold insertEdge B reindex suffix
    congr 1
    · funext e
      cases e with
      | none => rfl
      | some k =>
        simp only [Option.elim_some,Function.comp_apply]
        apply congrArg G.tail
        apply Fin.ext
        change i.val+1+k.val = i.val+(k.val+1)
        omega
    · funext e
      cases e with
      | none => rfl
      | some k =>
        simp only [Option.elim_some,Function.comp_apply]
        apply congrArg G.head
        apply Fin.ext
        change i.val+1+k.val = i.val+(k.val+1)
        omega
  rw [eq,count_reindex]
  rfl

def R (i : Fin p) : ℝ :=
  (count (B G i) : ℝ) / count (insertEdge (B G i) (G.tail i) (G.head i))

theorem R_mem [Fintype V] (h : Loopless G) (i : Fin p) :
    1/2 ≤ R G i ∧ R G i ≤ 1 :=
  deletion_ratio _ (B_loopless G h i) (h i)

theorem R_prod [Fintype V] (h : Loopless G) :
    (∏ i, R G i) * (count G : ℝ) = 1 := by
  have pos (i : ℕ) (_ : i ≤ p) : 0 < (a G i : ℝ) := by
    exact_mod_cast count_pos (suffix G i) (suffix_loopless G h i)
  have htel := AO.Sampling.telescope (fun j => (a G j : ℝ)) pos
  simp only [a_zero,a_end,Nat.cast_one] at htel
  simp only [R,count_stage]
  exact htel

end AO.Orientation
