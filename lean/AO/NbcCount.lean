import AO.Matroid
import AO.NbcCancel

/-!
# The signed spanning-set formula

The ground set of the restriction is S. A witness e for T is a label
spanned by the elements of T larger than e. Toggling the largest witness
pairs off all spanning sets that contain a broken circuit.
-/
noncomputable section
open scoped Classical
open Finset
namespace AO.Rank
variable {E : Type} (M : Rank E) (o : E → ℕ)

def circuit (C : Finset E) : Prop :=
  M.rk C < C.card ∧ ∀ A ⊂ C, M.rk A = A.card

def broken (S T : Finset E) : Prop :=
  ∃ C ⊆ S, M.circuit C ∧ ∃ e ∈ C, (∀ x ∈ C, o e ≤ o x) ∧ C.erase e ⊆ T

def nbc (S : Finset E) (order : E → ℕ) : ℕ :=
  (S.powerset.filter fun T => M.rk T = M.rk S ∧ M.rk T = T.card ∧ ¬ M.broken order S T).card

def witness (T : Finset E) (e : E) : Prop :=
  let A := T.filter fun x => o e < o x
  M.rk (insert e A) = M.rk A

private lemma independent_of_essential (A : Finset E)
    (ha : ∀ x ∈ A, M.rk (A.erase x) ≠ M.rk A) :
    ∀ B ⊆ A, M.rk B = B.card := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro _; exact M.empty
  | @insert x B hx ih =>
    intro hs
    obtain ⟨hxa, hb⟩ := insert_subset_iff.mp hs
    have hne : M.rk (insert x B) ≠ M.rk B := by
      intro h
      have hi := M.span (subset_erase.mpr ⟨hb,hx⟩) h
      rw [insert_erase hxa] at hi
      exact ha x hxa hi.symm
    rw [card_insert_of_not_mem hx, ← ih hb]
    have := M.ins x B
    have := M.step x B
    omega

private lemma minimal_spanning {A : Finset E} {e : E} (he : e ∉ A)
    (h : M.rk (insert e A) = M.rk A) :
    ∃ I ⊆ A, M.circuit (insert e I) := by
  let D := A.powerset.filter fun I => M.rk (insert e I) = M.rk I
  obtain ⟨I,hI,hmin⟩ := D.exists_min_image card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨hi,heq⟩ := mem_filter.mp hI
  have his := mem_powerset.mp hi
  have hei : e ∉ I := fun h => he (his h)
  have hsmall : ∀ J ⊂ I, M.rk (insert e J) ≠ M.rk J := by
    intro J hJ hJ'
    exact (not_le_of_gt (card_lt_card hJ)) (hmin J
      (mem_filter.mpr ⟨mem_powerset.mpr (hJ.1.trans his),hJ'⟩))
  have hind : ∀ J ⊆ I, M.rk J = J.card := by
    apply M.independent_of_essential
    intro x hx hx'
    apply hsmall _ (erase_ssubset hx)
    exact le_antisymm ((M.mono (insert_subset_insert e (erase_subset x I))).trans_eq
      (heq.trans hx'.symm)) (M.ins _ _)
  refine ⟨I,his,?_,?_⟩
  · rw [heq,hind I (Subset.refl _),card_insert_of_not_mem hei]
    exact Nat.lt_succ_self _
  intro B hB
  by_cases heb : e ∈ B
  · let J := B.erase e
    have hj : J ⊂ I := by
      refine ⟨(erase_subset_erase e hB.1).trans (erase_insert_subset _ _),?_⟩
      exact fun hs => hB.2 (insert_subset heb (hs.trans (erase_subset _ _)))
    have heq' : M.rk (insert e J) = M.rk J + 1 := by
      have := hsmall J hj
      have := M.step e J
      have := M.ins e J
      omega
    have hb : B = insert e J := (insert_erase heb).symm
    rw [hb,heq',hind J hj.1,card_insert_of_not_mem (not_mem_erase e B)]
  · apply hind
    intro x hx
    exact (mem_insert.mp (hB.1 hx)).resolve_left (fun he' => heb (he' ▸ hx))

theorem broken_iff (ho : Function.Injective o) {S T : Finset E} (hs : T ⊆ S) :
    M.broken o S T ↔ ∃ e ∈ S, M.witness o T e := by
  constructor
  · rintro ⟨C,hc,⟨hr,hi⟩,e,he,hmin,hct⟩
    have heq : M.rk (insert e (C.erase e)) = M.rk (C.erase e) := by
      rw [insert_erase he]
      have := hi _ (erase_ssubset he)
      have := card_erase_add_one he
      have := M.mono (erase_subset e C)
      omega
    refine ⟨e,hc he,M.span ?_ heq⟩
    intro x hx
    obtain ⟨hne,hx'⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨hct hx, lt_of_le_of_ne (hmin x hx') (fun h => hne (ho h.symm))⟩
  · rintro ⟨e,he,hw⟩
    let A := T.filter fun x => o e < o x
    have hea : e ∉ A := by simp [A]
    obtain ⟨I,hi,hc⟩ := M.minimal_spanning hea hw
    refine ⟨insert e I,insert_subset he (hi.trans ((filter_subset _ T).trans hs)),hc,e,
      mem_insert_self _ _,?_,(erase_insert_subset _ _).trans (hi.trans (filter_subset _ _))⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact le_rfl
    exact (mem_filter.mp (hi hx)).2.le

private lemma indep_of_no_witness (ho : Function.Injective o) {T : Finset E}
    (h : ∀ e ∈ T, ¬ M.witness o T e) : M.rk T = T.card := by
  revert h
  refine Finset.strongInductionOn T ?_
  · intro T ih h
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact M.empty
    obtain ⟨e,he,hl⟩ := T.exists_min_image o hn
    have heq : (T.filter fun x => o e < o x) = T.erase e := by
      ext x
      rw [mem_erase,mem_filter]
      exact ⟨fun hx => ⟨fun hh => hx.2.ne (congrArg o hh.symm),hx.1⟩,
        fun hx => ⟨hx.2, lt_of_le_of_ne (hl x hx.2) (fun hh => hx.1 (ho hh.symm))⟩⟩
    have hi := ih _ (erase_ssubset he) (by
      intro f hf hf'
      exact h f (mem_erase.mp hf).2 (M.span (filter_subset_filter _ (erase_subset e T)) hf'))
    have hne := h e he
    simp only [witness, heq, insert_erase he] at hne
    have hu := M.step e (T.erase e)
    rw [insert_erase he] at hu
    have := card_erase_add_one he
    have := M.mono (erase_subset e T)
    omega

private def kept (S U T : Finset E) :=
  M.rk T = M.rk S ∧ ∀ e ∈ U, ¬ M.witness o T e

private lemma witness_insert {x e : E} (hle : o e ≤ o x) (T : Finset E) :
    M.witness o (insert e T) x ↔ M.witness o T x := by
  simp only [witness,filter_insert,if_neg (not_lt_of_ge hle)]

private lemma discard (S U : Finset E) (hU : U ⊆ S) :
    (∑ T ∈ S.powerset.filter (M.kept o S U), (-1 : ℝ)^T.card) =
      ∑ T ∈ S.powerset, if M.rk T = M.rk S then (-1 : ℝ)^T.card else 0 := by
  revert hU
  refine Finset.strongInductionOn U ?_
  intro U ih hU
  rcases U.eq_empty_or_nonempty with rfl|hn
  · simp [kept,sum_filter]
  obtain ⟨e,he,hl⟩ := U.exists_min_image o hn
  let Q := M.kept o S (U.erase e)
  let W := fun T => M.witness o T e
  have hsplit := sum_filter_add_sum_filter_not (S.powerset.filter Q) W
    (fun T => (-1 : ℝ)^T.card)
  rw [filter_filter,filter_filter] at hsplit
  have hcancel : (∑ T ∈ S.powerset.filter (fun T => Q T ∧ W T), (-1 : ℝ)^T.card) = 0 := by
    apply Nbc.toggle (hU he)
    intro T
    have heq : W (insert e T) ↔ W T := M.witness_insert o le_rfl T
    rw [heq]
    apply and_congr_left
    intro hw
    have ht : M.rk (insert e T) = M.rk T := M.span (filter_subset _ T) hw
    unfold Q kept
    rw [ht]
    refine and_congr_right fun _ => ?_
    exact forall_congr' fun x => forall_congr' fun hx =>
      not_congr (M.witness_insert o (hl x (mem_erase.mp hx).2) T)
  have hp : (fun T => Q T ∧ ¬ W T) = M.kept o S U := by
    funext T
    apply propext
    refine ⟨fun h => ⟨h.1.1,?_⟩,fun h =>
      ⟨⟨h.1, fun x hx => h.2 x (mem_erase.mp hx).2⟩,h.2 e he⟩⟩
    intro x hx
    by_cases hxe : x = e
    · exact hxe.symm ▸ h.2
    exact h.1.2 x (mem_erase.mpr ⟨hxe,hx⟩)
  have hf : S.powerset.filter (fun T => Q T ∧ ¬ W T) = S.powerset.filter (M.kept o S U) := by
    ext T
    rw [mem_filter,mem_filter]
    exact and_congr_right fun _ => iff_of_eq (congrFun hp T)
  rw [hcancel,zero_add,hf] at hsplit
  exact hsplit.trans (ih _ (erase_ssubset he) ((erase_subset e U).trans hU))

/-- The number of NBC bases of any restriction, for every linear order. -/
theorem b_eq_nbc (S : Finset E) (order : E → ℕ) (ho : Function.Injective order) :
    M.b S = (M.nbc S order : ℝ) := by
  let D := S.powerset.filter (M.kept order S S)
  have hc : M.nbc S order = D.card := by
    unfold nbc D
    apply congrArg card
    ext T
    rw [mem_filter,mem_filter]
    refine and_congr_right fun hs => ?_
    rw [M.broken_iff order ho (mem_powerset.mp hs)]
    simp only [kept,not_exists,not_and]
    refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h =>
      ⟨h.1,M.indep_of_no_witness order ho (fun e he => h.2 e (mem_powerset.mp hs he)),h.2⟩⟩
  rw [b,← M.discard order S S (Subset.refl _),mul_sum,hc,show (D.card : ℝ) = ∑ _x ∈ D, (1 : ℝ) by simp]
  apply sum_congr rfl
  intro T ht
  have h := mem_filter.mp ht
  have hi := M.indep_of_no_witness order ho (fun e he => h.2.2 e (mem_powerset.mp h.1 he))
  rw [← h.2.1,hi,← mul_pow]
  simp

end AO.Rank
