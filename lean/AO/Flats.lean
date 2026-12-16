import AO.Orientation
import AO.ProfileStat
import Mathlib.Data.Fintype.Powerset

/-!
# Graphical flags and their local update fibres

An edge belongs to the closure exactly when its endpoints are connected by
an undirected walk using edges in the given set. At each step a flag adds
one edge not yet in its current flat, followed by closure. Edge choices are
not part of the state. Thus there is no multiplicity from different edges
yielding the same successor.
-/

namespace AO.Flats
open Classical Relation Finset AO.Orientation
noncomputable section

variable {V E : Type} [Fintype E] (G : Graph V E)

def Link (S : Finset E) (x y : V) : Prop :=
  ∃ e ∈ S, (G.tail e = x ∧ G.head e = y) ∨ (G.tail e = y ∧ G.head e = x)

def close (S : Finset E) : Finset E :=
  univ.filter fun e => ReflTransGen (Link G S) (G.tail e) (G.head e)

theorem mem_close (S : Finset E) (e : E) :
    e ∈ close G S ↔ ReflTransGen (Link G S) (G.tail e) (G.head e) := by
  simp [close]

theorem subset_close (S : Finset E) : S ⊆ close G S := fun e he =>
  (mem_close G S e).mpr (.single ⟨e,he,.inl ⟨rfl,rfl⟩⟩)

theorem close_mono {S T : Finset E} (h : S ⊆ T) : close G S ⊆ close G T := by
  intro e he
  apply (mem_close G T e).mpr
  apply ReflTransGen.mono _ ((mem_close G S e).mp he)
  rintro _ _ ⟨j,hj,hj'⟩
  exact ⟨j,h hj,hj'⟩

theorem close_idem (S : Finset E) : close G (close G S) = close G S := by
  have symm : Symmetric (Link G S) := by
    rintro _ _ ⟨e,he,h⟩
    exact ⟨e,he,h.symm⟩
  have aux {x y} (h : ReflTransGen (Link G (close G S)) x y) :
      ReflTransGen (Link G S) x y := by
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      apply ReflTransGen.trans ih
      obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
      · exact (mem_close G _ _).mp he
      · exact ReflTransGen.symmetric symm ((mem_close G _ _).mp he)
  exact Finset.Subset.antisymm (fun e h => (mem_close G S e).mpr
    (aux ((mem_close G _ _).mp h))) (subset_close G _)

theorem close_empty (hg : Loopless G) : close G ∅ = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro e he
  rcases ((mem_close G _ _).mp he).cases_head with h | ⟨_,⟨_,hx,_⟩,_⟩
  · exact hg e h
  · exact Finset.not_mem_empty _ hx

def Valid {n : ℕ} (F : Fin (n+1) → Finset E) : Prop :=
  F 0 = ∅ ∧ F (Fin.last n) = univ ∧
  ∀ i : Fin n, ∃ e : E, e ∉ F i.castSucc ∧ F i.succ = close G (insert e (F i.castSucc))

abbrev Flag (n : ℕ) := {F : Fin (n+1) → Finset E // Valid G F}

variable {G} {n : ℕ}

def choice (x : Flag G n) (i : Fin n) : E := (x.property.2.2 i).choose

theorem choice_spec (x : Flag G n) (i : Fin n) :
    choice x i ∉ x.val i.castSucc ∧
    x.val i.succ = close G (insert (choice x i) (x.val i.castSucc)) :=
  (x.property.2.2 i).choose_spec

theorem flat_closed (hg : Loopless G) (x : Flag G n) (j : Fin (n+1)) :
    close G (x.val j) = x.val j := by
  induction j using Fin.induction with
  | zero => rw [x.property.1,close_empty G hg]
  | succ i _ => rw [(choice_spec x i).2,close_idem]

theorem choice_injective (G : Graph V E) (n : ℕ) :
    Function.Injective (fun x : Flag G n => choice x) := by
  intro x y h
  apply Subtype.ext
  funext j
  induction j using Fin.induction with
  | zero => exact x.property.1.trans y.property.1.symm
  | succ i ih =>
    have hc : choice x i = choice y i := congrFun h i
    rw [(choice_spec x i).2,(choice_spec y i).2,ih,hc]

theorem card_le (G : Graph V E) (n : ℕ) :
    Fintype.card (Flag G n) ≤ Fintype.card E ^ n := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ (choice_injective G n)

def obs (i : Fin (n-1)) (x : Flag G n) (j : Fin (n+1)) : Finset E :=
  if j.val = i.val+1 then ∅ else x.val j

def left (i : Fin (n-1)) : Fin n := ⟨i.val,by omega⟩
def right (i : Fin (n-1)) : Fin n := ⟨i.val+1,by omega⟩

theorem obs_eq {x y : Flag G n} {i : Fin (n-1)} (h : obs i x = obs i y)
    (j : Fin (n+1)) (hj : j.val ≠ i.val+1) : x.val j = y.val j := by
  simpa only [obs,if_neg hj] using congrFun h j

theorem card_fibre (i : Fin (n-1)) (x : Flag G n) :
    Fintype.card {y : Flag G n // obs i y = obs i x} ≤ Fintype.card E := by
  refine Fintype.card_le_of_injective (fun y => choice y.val (left i)) ?_
  intro y z he
  have hc : choice y.val (left i) = choice z.val (left i) := he
  have ho : obs i y.val = obs i z.val := y.property.trans z.property.symm
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases hj : j.val = i.val + 1
  · have eq : j = (left i).succ := Fin.ext hj
    have hprev := obs_eq ho (left i).castSucc (by simp [left])
    rw [eq,(choice_spec y.val _).2,(choice_spec z.val _).2,hc,hprev]
  · exact obs_eq ho _ hj

theorem level_lt (x : Flag G n) (i : Fin n) :
    x.val i.castSucc ⊂ x.val i.succ := by
  rw [(choice_spec x i).2]
  have h := subset_close G (insert (choice x i) (x.val i.castSucc))
  exact ⟨fun _ he => h (mem_insert_of_mem he),
    fun hs => (choice_spec x i).1 (hs (h (mem_insert_self _ _)))⟩

def delta (x : Flag G n) (i : Fin n) := (x.val i.succ \ x.val i.castSucc).card

theorem delta_eq (x : Flag G n) (i : Fin n) :
    delta x i + (x.val i.castSucc).card = (x.val i.succ).card :=
  card_sdiff_add_card_eq_card (level_lt x i).1

theorem delta_pos (x : Flag G n) (i : Fin n) : 0 < delta x i := by
  have := card_lt_card (level_lt x i)
  have := delta_eq x i
  omega

def profile (x : Flag G n) := (List.ofFn (delta x)).reverse

theorem profile_good (x : Flag G n) : Profiles.good (profile x) := by
  intro a ha
  rw [profile,List.mem_reverse,List.mem_ofFn] at ha
  obtain ⟨i,rfl⟩ := ha
  exact delta_pos x i

theorem profile_length (x : Flag G n) : (profile x).length = n := by
  simp [profile]

theorem product_prefix {n : ℕ} (d : Fin n → ℕ) (A : Fin (n+1) → ℕ) (h : A 0=0)
    (hA : ∀ i, d i + A i.castSucc = A i.succ) :
    ((List.ofFn d).reverse).sum=A (Fin.last n) ∧
    Profiles.weight (List.ofFn d).reverse = ∏ i, (d i : ℝ) / (A i.succ : ℝ) := by
  induction n with
  | zero => simp [Profiles.weight, h]
  | succ n ih =>
    have hi := ih (fun i=>d i.castSucc) (fun i=>A i.castSucc) h (fun i=>hA i.castSucc)
    have sum' : ((List.ofFn (fun i : Fin n => d i.castSucc)).reverse).sum =
        A (Fin.last n).castSucc := hi.1
    rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.sum_cons,Profiles.weight,sum',hA (Fin.last n),
      Fin.prod_univ_castSucc,hi.2]
    exact ⟨rfl,mul_comm _ _⟩

theorem profile_sum (x : Flag G n) : (profile x).sum = Fintype.card E := by
  rw [profile, (product_prefix (delta x) (fun j => (x.val j).card) (by simp [x.property.1])
    (delta_eq x)).1, x.property.2.1,card_univ]

def term (x : Flag G n) (i : Fin n) : ℝ :=
  (delta x i : ℝ) / (x.val i.succ).card

theorem profile_weight (x : Flag G n) : Profiles.weight (profile x) = ∏ i, term x i :=
  (product_prefix (delta x) (fun j => (x.val j).card) (by simp [x.property.1]) (delta_eq x)).2

/-- Local heat-bath weight. Only the two increments around the omitted flat
and the size of the omitted flat matter. -/
def localWeight (i : Fin (n-1)) (x : Flag G n) : ℝ :=
  (delta x (left i) : ℝ) * (delta x (right i) : ℝ) / (x.val (left i).succ).card

theorem local_pos (i : Fin (n-1)) (x : Flag G n) : 0 < localWeight i x := by
  have hl := delta_pos x (left i)
  have hr := delta_pos x (right i)
  have hs : 0 < (x.val (left i).succ).card := (Nat.zero_le _).trans_lt
    (card_lt_card (level_lt x (left i)))
  unfold localWeight
  positivity

def otherWeight (i : Fin (n-1)) (x : Flag G n) : ℝ :=
  (∏ j ∈ (univ.erase (left i)).erase (right i), term x j) /
    (x.val (right i).succ).card

theorem factor (i : Fin (n-1)) (x : Flag G n) :
    Profiles.weight (profile x) = localWeight i x * otherWeight i x := by
  have h : right i ∈ univ.erase (left i) := by
    simp [right,left]
  rw [profile_weight, ← Finset.mul_prod_erase univ (term x) (mem_univ (left i)),
    ← Finset.mul_prod_erase _ (term x) h]
  simp only [otherWeight, term, localWeight, div_eq_mul_inv]
  ring

theorem other_eq {x y : Flag G n} {i : Fin (n-1)} (h : obs i x = obs i y) :
    otherWeight i x = otherWeight i y := by
  have hr := obs_eq h (right i).succ (by simp [right])
  unfold otherWeight
  rw [hr]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hj
  have hr : j.val ≠ i.val+1 := fun h' => hj.1 (Fin.ext h')
  have hl : j.val ≠ i.val := fun h' => hj.2 (Fin.ext h')
  rw [term,term,delta,delta,obs_eq h j.succ (by simpa using hl),obs_eq h j.castSucc hr]

variable [Nonempty (Flag G n)]

def prob (G : Graph V E) (n : ℕ) [Nonempty (Flag G n)] : Chain.Law (Flag G n) :=
  Profiles.law profile profile_good

theorem prob_cross {x y : Flag G n} {i : Fin (n-1)} (h : obs i x = obs i y) :
    (prob G n).p x * localWeight i y = localWeight i x * (prob G n).p y := by
  simp only [prob,Profiles.law,Chain.normalize]
  rw [factor i x,factor i y,other_eq h]
  ring

/-- The site transition computed from just the two neighboring increments,
normalized over distinct flat completions of the observed partial flag. -/
theorem site_formula (i : Fin (n-1)) (x y : Flag G n) :
    Chain.site (prob G n) (obs i) x y =
      (if obs i y = obs i x then localWeight i y else 0) /
      ∑ z : Flag G n, if obs i z = obs i x then localWeight i z else 0 := by
  have hpos : 0 < ∑ z : Flag G n, if obs i z = obs i x then localWeight i z else 0 := by
    refine Finset.sum_pos' (fun z _ => ?_) ⟨x,mem_univ _,?_⟩
    · split
      · exact (local_pos i z).le
      · exact le_rfl
    · simpa using local_pos i x
  rw [Chain.site, div_eq_div_iff (Chain.mass_pos _ _ _).ne' hpos.ne',
    Chain.mass,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hy : obs i y = obs i x
  · by_cases hz : obs i z = obs i x
    · simp only [if_pos hy,if_pos hz,prob_cross (hy.trans hz.symm)]
    · simp [hz]
  · simp [hy]

end
end AO.Flats
