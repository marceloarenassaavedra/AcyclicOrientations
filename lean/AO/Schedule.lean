import AO.DeletionBound
import AO.DeletionGreedy
import AO.SamplerScan
import AO.FlagRatio

/-! Deterministic preparation by scans of the input enumeration. -/
noncomputable section
open scoped Classical
open Finset AO.Flats
namespace AO
variable {E : Type} [Fintype E]

namespace Sampler.Order
variable (o : Order E)

private lemma found (A : Finset E) (h : A.Nonempty) :
    o.elements.filter (fun e => decide (e ∈ A)) ≠ [] := by
  obtain ⟨e,he⟩ := h
  exact List.ne_nil_of_mem (a := e) (by simp [o.ec,he])

def pick (A : Finset E) (h : A.Nonempty) := (o.elements.filter (fun e => decide (e ∈ A))).head (o.found A h)

theorem picked (A : Finset E) (h : A.Nonempty) : o.pick A h ∈ A := by
  exact of_decide_eq_true (List.mem_filter.mp (List.head_mem (o.found A h))).2

def grow (G : Minor E) : ℕ → Finset E
  | 0 => ∅
  | k+1 =>
    let A := grow G k
    if h : (G.top \ A).Nonempty then close G (insert (o.pick _ h) A) else A

theorem grow_spec (G : Minor E) (hg : Loopless G) (k : ℕ) (hk : k ≤ G.mat.rk G.top) :
    o.grow G k ⊆ G.top ∧ close G (o.grow G k) = o.grow G k ∧ G.mat.rk (o.grow G k) = k := by
  induction k with
  | zero => simpa only [grow] using And.intro (empty_subset G.top) ⟨close_empty G hg,G.mat.empty⟩
  | succ k ih =>
    obtain ⟨ha,hc,hr⟩ := ih (by omega)
    have hn : (G.top \ o.grow G k).Nonempty :=
      sdiff_nonempty.mpr (fun hs => by have := G.mat.mono hs; omega)
    let e := o.pick _ hn
    have he := mem_sdiff.mp (o.picked _ hn)
    have hh : G.mat.rk (insert e (o.grow G k)) ≠ G.mat.rk (o.grow G k) := by
      intro h
      exact he.2 (hc.le ((mem_close G ha).mpr ⟨he.1,h⟩))
    rw [grow,dif_pos hn]
    refine ⟨close_sub _ (insert_subset he.1 ha),close_idem _ _,?_⟩
    rw [rk_close]
    change G.mat.rk (insert e (o.grow G k)) = k+1
    have := G.mat.ins e (o.grow G k)
    have := G.mat.step e (o.grow G k)
    omega

def initial (G : Minor E) (hg : Loopless G) {r : ℕ} (hr : G.mat.rk G.top = r) : Flag G r := by
  refine ⟨fun i => o.grow G i.val,rfl,?_,?_⟩
  · obtain ⟨ha,hc,ht⟩ := o.grow_spec G hg r hr.ge
    refine Subset.antisymm ha ?_
    intro e he
    have h := G.mat.mono (insert_subset he ha)
    have h' := G.mat.ins e (o.grow G r)
    change e ∈ o.grow G r
    exact hc ▸ (mem_close G ha).mpr ⟨he,by omega⟩
  intro i
  have ht := (o.grow_spec G hg i.val (by omega)).2.2
  have hn : (G.top \ o.grow G i.val).Nonempty :=
    sdiff_nonempty.mpr (fun hs => by have := G.mat.mono hs; omega)
  refine ⟨o.pick _ hn,(mem_sdiff.mp (o.picked _ hn)).2,?_⟩
  change o.grow G (i.val+1) = _
  rw [grow,dif_pos hn]
  rfl
end Sampler.Order

namespace Rank
variable (M : Rank E)
omit [Fintype E] in
theorem low_rank {S : Finset E} (h : M.freeOfLoops S) (hr : M.rk S ≤ 1) : M.b S = 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hfree : M.rk S = S.card
    · exact M.b_free hfree
    obtain ⟨e,he,he'⟩ := M.exists_redundant (lt_of_le_of_ne (M.le_card S) hfree)
    have hh : M.rk (insert e (S.erase e)) = M.rk (S.erase e) := by rw [insert_erase he,he']
    have hb := M.b_bound (not_mem_erase _ _) hh
    have hs := M.b_split (not_mem_erase _ _) (h e he) hh
    have hl := ih _ (erase_ssubset he) (fun x hx => h x (mem_erase.mp hx).2) (he'.le.trans hr)
    rw [insert_erase he,hl,he',mul_one] at hb
    rw [insert_erase he,hl] at hs
    have hu : (M.rk S:ℝ) ≤ 1 := by exact_mod_cast hr
    linarith [(M.contract e).b_nonneg (S.erase e)]

def eligible (A : Finset E) := A.filter (fun e => M.rk (A.erase e) = M.rk A)
def remaining (o : Sampler.Order E) : ℕ → Finset E
  | 0 => univ
  | k+1 =>
    let A := remaining o k
    if h : (M.eligible A).Nonempty then A.erase (o.pick _ h) else A

omit [Fintype E] in
theorem can_delete {A : Finset E} (h : M.rk A < A.card) : (M.eligible A).Nonempty := by
  obtain ⟨e,he,ht⟩ := M.exists_redundant h
  exact ⟨e,mem_filter.mpr ⟨he,ht⟩⟩

theorem remaining_spec (o : Sampler.Order E) (k : ℕ) (hk : k + M.rk univ ≤ Fintype.card E) :
    M.rk (M.remaining o k) = M.rk univ ∧ (M.remaining o k).card + k = Fintype.card E := by
  induction k with
  | zero => simp [remaining]
  | succ k ih =>
    obtain ⟨h,h'⟩ := ih (by omega)
    have hn := M.can_delete (A := M.remaining o k) (by omega)
    have he := mem_filter.mp (o.picked _ hn)
    rw [remaining,dif_pos hn,he.2,h,card_erase_of_mem he.1]
    omega
end Rank

structure Input (E : Type) [Fintype E] (p n : ℕ) where
  M : Rank E
  o : Sampler.Order E
  hl : M.freeOfLoops univ
  hr : M.rk univ = n+1
  size : Fintype.card E = n+1+p
  sites : 2 ≤ n+1

namespace Input
variable {p n : ℕ} (G : Input E p n)

abbrev S (k : ℕ) := G.M.remaining G.o k
theorem sizes {k : ℕ} (h : k ≤ p) :
    G.M.rk (G.S k) = n+1 ∧ (G.S k).card + k = Fintype.card E :=
  have hs := G.size
  have hr := G.hr
  have hc := G.M.remaining_spec G.o k (by omega)
  ⟨hc.1.trans G.hr,hc.2⟩

def H (i : Fin p) : Minor E := ⟨G.M,G.S i.val⟩
abbrev State (i : Fin p) := Flag (G.H i) (n+1)
theorem loop (k : ℕ) : G.M.freeOfLoops (G.S k) := fun e _ => G.hl e (mem_univ _)
def start (i : Fin p) : G.State i :=
  G.o.initial (G.H i) (G.loop i.val) (G.sizes i.isLt.le).1
instance states (i : Fin p) : Nonempty (G.State i) := ⟨G.start i⟩

theorem can (i : Fin p) : (G.M.eligible (G.S i.val)).Nonempty := by
  apply G.M.can_delete
  obtain ⟨ha,hb⟩ := G.sizes i.isLt.le
  have := G.size
  omega
def label (i : Fin p) := G.o.pick _ (G.can i)
theorem info (i : Fin p) : G.label i ∈ G.S i.val ∧
    G.M.rk ((G.S i.val).erase (G.label i)) = G.M.rk (G.S i.val) :=
  mem_filter.mp (G.o.picked _ (G.can i))
theorem next_eq (i : Fin p) : G.S (i.val+1) = (G.S i.val).erase (G.label i) := by
  unfold S
  rw [Rank.remaining,dif_pos (G.can i)]
  rfl

def cut (i : Fin p) : Contraction E :=
  ⟨G.M, (G.S i.val).erase (G.label i), G.label i, not_mem_erase _ _⟩

theorem full (i : Fin p) : (G.cut i).H = G.H i := by
  simp only [cut,Contraction.H,insert_erase (G.info i).1,H]

end Input
end AO
