import AO.RuntimeScan

/-! Sparse integer evaluation of one dyadically rounded heat-bath step.
The only array of states needed at run time is the list of local completions.
The existential order of all flags never occurs in 'step'. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation AO.Flats AO.Chain AO.Profiles
namespace AO.Runtime

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {r : ℕ}
  (o : Order V E) (x : Flag G r) (hg : Loopless G)

def sparseSite (i : Fin (r-1)) : ℕ :=
  ∑ j, siteNum profile (Fintype.card E) (obs i) x (stateAt o x hg j)

def baseDen : ℕ := ∏ i, sparseSite o x hg i

def sparseNum (a : Fin (support o x).length) : ℕ :=
  ∑ i, siteNum profile (Fintype.card E) (obs i) x (stateAt o x hg a) *
    (baseDen o x hg / sparseSite o x hg i)

def sparsePrefix (n : ℕ) : ℕ :=
  ∑ j : Fin (support o x).length, if j.val < n then sparseNum o x hg j else 0

def sparseDen : ℕ := baseDen o x hg * (r-1)

def edge (b j : ℕ) : ℕ := 2^b * sparsePrefix o x hg j / sparseDen o x hg

def hit {b : ℕ} (u : Fin (2^b)) (j : Fin (support o x).length) :=
  edge o x hg b j.val ≤ u.val ∧ u.val < edge o x hg b (j.val+1)

def chooseIndex {b : ℕ} (u : Fin (2^b)) :=
  ∑ j : Fin (support o x).length, if hit o x hg u j then j.val else 0

def step {b : ℕ} (u : Fin (2^b)) : Flag G r :=
  let k := chooseIndex o x hg u
  if hk : k < (support o x).length then stateAt o x hg ⟨k,hk⟩ else x

lemma site_eq (i : Fin (r-1)) :
    sparseSite o x hg i = siteDen profile (Fintype.card E) (obs i) x := by
  letI : Nonempty (Flag G r) := ⟨x⟩
  let μ := prob G r
  let f := siteNum profile (Fintype.card E) (obs i) x
  let e := index o x hg μ
  have hz : ∑ y : {y // ¬ 0 < heat μ obs x y}, f y.val = 0 := by
    refine sum_eq_zero (fun y _ => ?_)
    have hn : obs i y.val ≠ obs i x := fun h =>
      y.property ((heat_candidates x _ μ).mpr (mem_biUnion.mpr
        ⟨i,mem_univ _,(candidate_mem _ _ _).mpr h⟩))
    exact if_neg hn
  rw [siteDen_sum, ← Fintype.sum_subtype_add_sum_subtype (fun y => 0 < heat μ obs x y) f,
    hz,add_zero]
  exact e.symm.sum_comp (fun y => f y.val)

lemma base_eq :
    baseDen o x hg = prodDen profile (Fintype.card E) obs x := by
  unfold baseDen prodDen
  simp_rw [site_eq]

lemma num_eq (i : Fin (support o x).length) :
    sparseNum o x hg i = rowNum profile (Fintype.card E) obs x (stateAt o x hg i) := by
  unfold sparseNum rowNum
  simp_rw [site_eq,base_eq]

lemma den_eq :
    sparseDen o x hg = rowDen profile (Fintype.card E) obs x := by
  rw [sparseDen,base_eq,rowDen,Fintype.card_fin]

lemma prefix_eq (j : ℕ) :
    sparsePrefix o x hg j =
    prefixNum profile (Fintype.card E) obs x (stateAt o x hg) j := by
  unfold sparsePrefix prefixNum
  simp_rw [num_eq]

private theorem fibre_n {Ω I Q : Type} [Fintype Ω] (m : ℕ) (obs : I → Ω → Q)
    (x : Ω) (h : ∀ i, Nat.card {y // obs i y = obs i x} ≤ m) (i : I) :
    Fintype.card {y // obs i y = obs i x} ≤ m := by
  rw [← Nat.card_eq_fintype_card]
  exact h i

omit [Fintype V] in
lemma fibre_size (x : Flag G r) (i : Fin (r-1)) :
    Nat.card {y : Flag G r // obs i y = obs i x} ≤ Fintype.card E := by
  rw [Nat.card_eq_fintype_card]
  exact card_fibre i x

variable [Nonempty (Fin (r-1))] [Nonempty (Flag G r)]

omit [Nonempty (Fin (r-1))] in
def oracle {b : ℕ} (u : Fin (2^b)) : Flag G r :=
  let h := heat_reversible (prob G r) obs
  rowWord (h.prob x) (h.rows x) (index o x hg (prob G r)) u

lemma oracle_iff {b : ℕ} (u : Fin (2^b)) (j : Fin (support o x).length) :
    oracle o x hg u = stateAt o x hg j ↔ hit o x hg u j := by
  unfold hit edge
  rw [prefix_eq,prefix_eq,den_eq]
  exact rowWord_integer profile profile_good (fun y => (profile_sum y).le) obs x
    (fibre_n _ _ _ (fibre_size x)) (index o x hg (prob G r)) u j

lemma width_bound (j b : ℕ) :
    let m := Fintype.card E
    0 < sparseDen o x hg ∧ sparseDen o x hg < 2^rowBits m (r-1) ∧
    sparsePrefix o x hg j ≤ sparseDen o x hg ∧
    2^b * sparsePrefix o x hg j < 2^(b + rowBits m (r-1)) := by
  intro m
  have hs := fibre_n _ _ _ (fibre_size x)
  have hd := rowDen_spec profile profile_good (fun y => (profile_sum y).le) obs x hs
  have ht := threshold_spec profile profile_good (fun y => (profile_sum y).le) obs x hs
    (index o x hg (prob G r)) j b
  rw [Fintype.card_fin] at hd
  simp only [Fintype.card_fin,index_eq] at ht
  rw [den_eq,prefix_eq]
  exact ⟨hd.1,hd.2,ht.1,ht.2.1⟩

theorem step_eq {b : ℕ} (u : Fin (2^b)) : step o x hg u = oracle o x hg u := by
  let μ := prob G r
  let e := index o x hg μ
  let h := heat_reversible μ obs
  let j := locate (compressed_total (h.prob x) (h.rows x) e) u
  have ho : oracle o x hg u = stateAt o x hg j := rfl
  have iff' (k : Fin (support o x).length) : hit o x hg u k ↔ j = k := by
    rw [← oracle_iff,ho,← index_eq o x hg μ,← index_eq o x hg μ,
      ← Subtype.ext_iff,e.symm.injective.eq_iff]
  have hchoose : chooseIndex o x hg u = j.val := by
    simp only [chooseIndex,iff',Fintype.sum_ite_eq]
  unfold step
  dsimp only
  simp only [hchoose,dif_pos j.isLt,Fin.eta,ho]

end AO.Runtime
