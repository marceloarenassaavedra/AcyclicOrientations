import AO.NbcRecursion

/-!
# Flags and NBC bases

A flag ending at a flat S of positive rank consists of a flag ending
at a hyperplane H of S and the last jump from H to S. The sum of
flag weights thus obeys the signed count recurrence.
-/
noncomputable section
open scoped Classical
open Finset AO.Flats
namespace AO.Nbc

variable {E : Type} [Fintype E] (G : Minor E) {n : ℕ}

private abbrev Path (E : Type) (n : ℕ) := Fin (n+1) → Finset E

private def paths (S : Finset E) (n : ℕ) : Finset (Path E n) :=
  univ.filter fun F => F 0 = ∅ ∧ F (Fin.last n) = S ∧
    ∀ i : Fin n, ∃ e : E, e ∉ F i.castSucc ∧ F i.succ = close G (insert e (F i.castSucc))

private lemma path_iff {S : Finset E} {F : Path E n} : F ∈ paths G S n ↔
    F 0 = ∅ ∧ F (Fin.last n) = S ∧
    ∀ i : Fin n, ∃ e : E, e ∉ F i.castSucc ∧ F i.succ = close G (insert e (F i.castSucc)) := by
  simp only [paths,mem_filter,mem_univ,true_and]

private def mass (F : Path E n) : ℝ :=
  ∏ i : Fin n, ((F i.succ \ F i.castSucc).card : ℝ) / (F i.succ).card

private def penult (F : Path E (n+1)) := F (Fin.last n).castSucc

private lemma penult_below {S : Finset E} (hg : Loopless G) (hs : S ⊆ G.top)
    (F : Path E (n+1)) (hF : F ∈ paths G S (n+1)) : penult F ∈ below G S := by
  obtain ⟨h0,ht,hstep⟩ := (path_iff G).mp hF
  have hclosed : ∀ j, close G (F j) = F j := by
    intro j
    cases j using Fin.cases with
    | zero => rw [h0,close_empty G hg]
    | succ i => rw [(hstep i).choose_spec.2,close_idem]
  obtain ⟨e,hn,heq⟩ := hstep (Fin.last n)
  rw [Fin.succ_last,ht] at heq
  have ha : insert e (penult F) ⊆ S := (subset_close G _).trans heq.ge
  obtain ⟨he,hp⟩ := insert_subset_iff.mp ha
  refine (mem_below G).mpr ⟨hp,hclosed _,?_⟩
  exact (congrArg G.mat.rk heq).trans ((rk_close G _).trans
    (jump G (hp.trans hs) (hs he) (by rwa [hclosed])))

private def extend (S : Finset E) (F : Path E n) : Path E (n+1) :=
  Fin.snoc (α := fun _ => Finset E) F S

private def cut (F : Path E (n+1)) : Path E n := fun i => F i.castSucc

private lemma split {S H : Finset E} (hs : S ⊆ G.top) (hc : close G S = S)
    (hh : H ∈ below G S) (n : ℕ) :
    (∑ F ∈ (paths G S (n+1)).filter (fun F => penult F = H), mass F) =
      ((S \ H).card : ℝ) / S.card * ∑ F ∈ paths G H n, mass F := by
  obtain ⟨hsub,hcl,hr⟩ := (mem_below G).mp hh
  have hne : ¬ S ⊆ H := by
    intro h
    have := G.mat.mono h
    omega
  obtain ⟨e,hes,heh⟩ := not_subset.mp hne
  have heq : close G (insert e H) = S :=
    spans_flat G hs hc (insert_subset hes hsub)
      ((jump G (hsub.trans hs) (hs hes) (by rwa [hcl])).trans hr.symm)
  rw [mul_sum]
  refine sum_bij' (fun F _ => cut F) (fun F _ => extend S F) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨hF,hpen⟩ := mem_filter.mp hF
    obtain ⟨h0,_,hstep⟩ := (path_iff G).mp hF
    refine (path_iff G).mpr ⟨h0,hpen,fun i => ?_⟩
    simpa only [cut,Fin.succ_castSucc] using hstep i.castSucc
  · intro F hF
    obtain ⟨h0,ht,hstep⟩ := (path_iff G).mp hF
    apply mem_filter.mpr
    constructor
    · refine (path_iff G).mpr ⟨?_,?_,?_⟩
      · change extend S F (0 : Fin (n+1)).castSucc = ∅
        simp only [extend,Fin.snoc_castSucc,h0]
      · simp only [extend,Fin.snoc_last]
      intro i
      cases i using Fin.lastCases with
      | last =>
        simp only [Fin.succ_last,extend,Fin.snoc_last,Fin.snoc_castSucc,ht]
        exact ⟨e,heh,heq.symm⟩
      | cast i =>
        simp only [extend,Fin.succ_castSucc,Fin.snoc_castSucc]
        exact hstep i
    · simp only [penult,extend,Fin.snoc_castSucc,ht]
  · intro F hF
    funext j
    cases j using Fin.lastCases with
    | last => simp only [extend,Fin.snoc_last,((path_iff G).mp (mem_filter.mp hF).1).2.1]
    | cast i => simp only [extend,Fin.snoc_castSucc]; rfl
  · intro F _
    funext i
    simp only [cut,extend,Fin.snoc_castSucc]
  · intro F hF
    obtain ⟨hf,hpen⟩ := mem_filter.mp hF
    have ht := ((path_iff G).mp hf).2.1
    unfold penult at hpen
    rw [mass,Fin.prod_univ_castSucc,Fin.succ_last,ht,hpen,mul_comm]
    simp only [mass,cut,Fin.succ_castSucc]

private theorem total (hg : Loopless G) {S : Finset E} (hs : S ⊆ G.top)
    (hc : close G S = S) (hr : G.mat.rk S = n) :
    ∑ F ∈ paths G S n, mass F = G.mat.b S := by
  induction n generalizing S with
  | zero =>
    have hS := (spans_flat G hs hc (empty_subset S) (G.mat.empty.trans hr.symm)).symm.trans
      (close_empty G hg)
    subst S
    have hpaths : paths G ∅ 0 = {fun _ => ∅} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨(path_iff G).mpr ⟨rfl,rfl,fun i => Fin.elim0 i⟩,?_⟩
      intro F hF
      funext i
      rw [show i = 0 from Fin.ext (by simp)]
      exact ((path_iff G).mp hF).1
    simp [hpaths,mass,Rank.b,G.mat.empty]
  | succ n ih =>
    have hn : S.Nonempty := by
      apply card_pos.mp
      have := G.mat.le_card S
      omega
    rw [← sum_fiberwise_of_maps_to (penult_below G hg hs (n := n)),recurrence G hs hc hn]
    apply sum_congr rfl
    intro H hH
    obtain ⟨ht,hcl,hr'⟩ := (mem_below G).mp hH
    rw [split G hs hc hH n,ih (ht.trans hs) hcl (by omega)]

/-- The normalizer of the flag law is the signed spanning-set count. -/
theorem flag_sum {r : ℕ} (hg : Loopless G) (hr : G.mat.rk G.top = r) :
    (∑ x : Flag G r, Profiles.weight (profile x)) = G.mat.b G.top := by
  have hc := Subset.antisymm (close_sub G (Subset.refl _)) (subset_close G G.top)
  rw [← total G hg (Subset.refl _) hc hr,
    sum_subtype (p := Valid G) _ (fun F => path_iff G) mass]
  exact sum_congr rfl fun x _ => profile_weight x

end AO.Nbc
