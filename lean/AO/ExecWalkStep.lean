import AO.ExecWalkScan

/-! Computing the integer row probabilities and thresholds locally. -/
open Finset AO.Orientation AO.Runtime
namespace AO.Exec

variable {V E : Type} [Fintype E] [DecidableEq E] {r : ℕ}

def ticket (i : Fin (r-1)) (x y : Arr E r) : ℕ :=
  if obs i y = obs i x then Profiles.tickets (Fintype.card E) (profile y) else 0

variable (x : Arr E r) (l : List (Arr E r))

def siteTotal (i : Fin (r-1)) : ℕ :=
  ∑ j, ticket i x (l.get j)

def base : ℕ := ∏ i, siteTotal x l i

def numerator (a : Fin l.length) : ℕ :=
  ∑ i, ticket i x (l.get a) * (base x l / siteTotal x l i)

def accumulated (n : ℕ) : ℕ :=
  ∑ j : Fin l.length, if j.val < n then numerator x l j else 0

def boundary (b j : ℕ) : ℕ := 2^b * accumulated x l j / (base x l * (r-1))

def index {b : ℕ} (u : Fin (2^b)) :=
  ∑ j : Fin l.length,
    if boundary x l b j.val ≤ u.val ∧ u.val < boundary x l b (j.val+1) then j.val else 0

def select {b : ℕ} (u : Fin (2^b)) : Arr E r :=
  let k := index x l u
  if hk : k < l.length then l.get ⟨k,hk⟩ else x

lemma ticket_eq {G : Graph V E} (i : Fin (r-1)) (x y : Flats.Flag G r) :
    ticket i x.val y.val =
      Profiles.siteNum Flats.profile (Fintype.card E) (Flats.obs i) x y := by
  unfold ticket Profiles.siteNum
  simp only [obs_eq,profile_eq]
  split <;> simp_all

variable [Fintype V] {G : Graph V E} (o : Order V E)
  (z : Flats.Flag G r) (hg : Loopless G)

include hg in
lemma ticket_at (i : Fin (r-1)) (j : Fin (Runtime.support o z).length) :
    ticket i z.val ((Runtime.support o z).get j) =
      Profiles.siteNum Flats.profile (Fintype.card E) (Flats.obs i) z (Runtime.stateAt o z hg j) :=
  ticket_eq i z (Runtime.stateAt o z hg j)

lemma siteTotal_eq (i : Fin (r-1)) :
    siteTotal z.val (Runtime.support o z) i = Runtime.sparseSite o z hg i := by
  unfold siteTotal Runtime.sparseSite
  exact sum_congr rfl (fun j _ => ticket_at o z hg i j)

lemma base_eq :
    base z.val (Runtime.support o z) = Runtime.baseDen o z hg := by
  unfold base Runtime.baseDen
  exact prod_congr rfl (fun i _ => siteTotal_eq o z hg i)

lemma numerator_eq (a : Fin (Runtime.support o z).length) :
    numerator z.val (Runtime.support o z) a = Runtime.sparseNum o z hg a := by
  unfold numerator Runtime.sparseNum
  simp_rw [base_eq o z hg, siteTotal_eq o z hg, ticket_at o z hg]

lemma accumulated_eq (n : ℕ) :
    accumulated z.val (Runtime.support o z) n = Runtime.sparsePrefix o z hg n := by
  unfold accumulated Runtime.sparsePrefix
  simp_rw [numerator_eq o z hg]

lemma boundary_eq (b j : ℕ) :
    boundary z.val (Runtime.support o z) b j = Runtime.edge o z hg b j := by
  rw [boundary,accumulated_eq o z hg, base_eq o z hg]
  rfl

lemma index_eq {b : ℕ} (u : Fin (2^b)) :
    index z.val (Runtime.support o z) u = Runtime.chooseIndex o z hg u := by
  unfold index Runtime.chooseIndex
  simp_rw [boundary_eq o z hg]
  apply sum_congr rfl
  intro j _
  by_cases h : Runtime.hit o z hg u j
  · rw [if_pos h]
    exact if_pos h
  · rw [if_neg h]
    exact if_neg h

lemma select_eq {b : ℕ} (u : Fin (2^b)) :
    select z.val (Runtime.support o z) u = (Runtime.step o z hg u).val := by
  unfold select Runtime.step
  rw [index_eq o z hg u]
  dsimp only
  split <;> rfl

variable [DecidableEq V]

def step (G : Graph V E) (o : Order V E) (x : Arr E r) {b : ℕ} (u : Fin (2^b)) : Arr E r :=
  select x (support G o x) u

theorem step_eq {b : ℕ} (u : Fin (2^b)) :
    step G o z.val u = (Runtime.step o z hg u).val := by
  rw [step,support_eq]
  exact select_eq o z hg u

end AO.Exec
