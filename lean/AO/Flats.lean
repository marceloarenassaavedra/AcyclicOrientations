import AO.Matroid
import AO.ProfileStat

/-! Complete flags of a restriction with the original labels.
For sets not contained in the restriction the unused labels are free. -/

namespace AO.Flats
open Classical Finset
noncomputable section

variable {E : Type} (G : Minor E)

theorem mem_close {A : Finset E} {e : E} (h : A ⊆ G.top) :
    e ∈ close G A ↔ e ∈ G.top ∧ G.mat.rk (insert e A) = G.mat.rk A := by
  simp only [close,inter_eq_left.mpr h,mem_union,mem_filter]
  exact or_iff_right_of_imp (fun he => ⟨h he, by rw [insert_eq_of_mem he]⟩)

theorem subset_close (S : Finset E) : S ⊆ close G S := subset_union_left

theorem close_sub {A : Finset E} (h : A ⊆ G.top) : close G A ⊆ G.top :=
  fun _ he => ((mem_close G h).mp he).1

theorem close_mono {S T : Finset E} (h : S ⊆ T) : close G S ⊆ close G T := by
  intro e he
  rcases mem_union.mp he with he | he
  · exact mem_union_left _ (h he)
  have a := mem_filter.mp he
  exact mem_union_right _ (mem_filter.mpr ⟨a.1,G.mat.span (inter_subset_inter h (Subset.refl _)) a.2⟩)

theorem rk_close (A : Finset E) : G.mat.rk (close G A) = G.mat.rk A := by
  suffices ∀ T ⊆ close G A, G.mat.rk (A ∪ T) = G.mat.rk A by
    simpa only [union_eq_right.mpr (subset_close G A)] using this _ (Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T _ ih =>
    intro hs
    have he := hs (mem_insert_self _ _)
    have ht := ih ((subset_insert _ _).trans hs)
    rw [union_insert]
    rcases mem_union.mp he with he | he
    · rw [insert_eq_of_mem (mem_union_left T he),ht]
    rw [G.mat.span (inter_subset_left.trans subset_union_left) (mem_filter.mp he).2,ht]

theorem close_inter (A : Finset E) : close G A ∩ G.top = close G (A ∩ G.top) := by
  ext e
  simp only [close,inter_assoc,inter_self,mem_union,mem_inter, mem_filter]
  tauto

theorem close_idem (S : Finset E) : close G (close G S) = close G S := by
  refine Subset.antisymm ?_ (subset_close _ _)
  intro e he
  rcases mem_union.mp he with he | he
  · exact he
  refine mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp he).1,?_⟩)
  have h := (mem_filter.mp he).2
  rw [close_inter,rk_close] at h
  exact le_antisymm ((G.mat.mono (insert_subset_insert _ (subset_close _ _))).trans_eq h)
    (G.mat.ins _ _)

theorem close_empty (hg : Loopless G) : close G ∅ = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro e he
  have h := (mem_close G (empty_subset _)).mp he
  have := h.2
  rw [G.mat.empty,show insert e (∅ : Finset E) = {e} from rfl,hg e h.1] at this
  contradiction

theorem exchange {A : Finset E} {e f : E}
    (he : e ∉ close G A) (h : e ∈ close G (insert f A)) :
    f ∈ close G (insert e A) := by
  by_cases heq : e = f
  · subst f; exact subset_close _ _ (mem_insert_self _ _)
  have hn : e ∉ A := fun ha => he (subset_close _ _ ha)
  have hc := mem_filter.mp ((mem_union.mp h).resolve_left (by simp [heq,hn]))
  by_cases hf : f ∈ G.top
  · have he' : G.mat.rk (insert e (A ∩ G.top)) ≠ G.mat.rk (A ∩ G.top) :=
      fun hh => he (mem_union_right _ (mem_filter.mpr ⟨hc.1,hh⟩))
    refine mem_union_right _ (mem_filter.mpr ⟨hf,?_⟩)
    have aux (x : E) (hx : x ∈ G.top) : insert x A ∩ G.top = insert x (A ∩ G.top) := by
      ext y; by_cases hy : y = x <;> simp [hy,hx]
    have hm := hc.2
    rw [aux f hf] at hm
    rw [aux e hc.1]
    refine le_antisymm ?_ (G.mat.ins _ _)
    rw [insert_comm,hm]
    have := G.mat.ins e (A ∩ G.top)
    have := G.mat.step f (A ∩ G.top)
    omega
  · have ha : insert f A ∩ G.top = A ∩ G.top := by
      ext y; by_cases hy : y = f <;> simp [hy,hf]
    rw [ha] at hc
    exact (he (mem_union_right _ (mem_filter.mpr hc))).elim

variable [Fintype E]

def Valid [Fintype E] {n : ℕ} (F : Fin (n+1) → Finset E) : Prop :=
  F 0 = ∅ ∧ F (Fin.last n) = G.top ∧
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

theorem choice_injective (G : Minor E) (n : ℕ) :
    Function.Injective (fun x : Flag G n => choice x) := by
  intro x y h
  apply Subtype.ext
  funext j
  induction j using Fin.induction with
  | zero => exact x.property.1.trans y.property.1.symm
  | succ i ih =>
    have hc : choice x i = choice y i := congrFun h i
    rw [(choice_spec x i).2,(choice_spec y i).2,ih,hc]

theorem card_le (G : Minor E) (n : ℕ) :
    Fintype.card (Flag G n) ≤ Fintype.card E ^ n := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ (choice_injective G n)

def obs (i : Fin (n-1)) (x : Flag G n) (j : Fin (n+1)) : Finset E :=
  if j.val = i.val+1 then ∅ else x.val j

def left (i : Fin (n-1)) : Fin n := ⟨i.val,by omega⟩
def right (i : Fin (n-1)) : Fin n := ⟨i.val+1,by omega⟩

theorem obs_eq {x y : Flag G n} {i : Fin (n-1)} (h : obs i x = obs i y)
    (j : Fin (n+1)) (hj : j.val ≠ i.val+1) : x.val j = y.val j := by
  simpa only [obs,if_neg hj] using congrFun h j

theorem level_lt (x : Flag G n) (i : Fin n) :
    x.val i.castSucc ⊂ x.val i.succ := by
  rw [(choice_spec x i).2]
  have h := subset_close G (insert (choice x i) (x.val i.castSucc))
  exact ⟨fun _ he => h (mem_insert_of_mem he),
    fun hs => (choice_spec x i).1 (hs (h (mem_insert_self _ _)))⟩

theorem level_sub (x : Flag G n) (j : Fin (n+1)) : x.val j ⊆ G.top := by
  have hm : Monotone x.val := Fin.monotone_iff_le_succ.mpr (fun i => (level_lt x i).1)
  exact (hm (Fin.le_last j)).trans x.property.2.1.le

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

theorem profile_sum (x : Flag G n) : (profile x).sum = G.top.card := by
  rw [profile, (product_prefix (delta x) (fun j => (x.val j).card) (by simp [x.property.1])
    (delta_eq x)).1, x.property.2.1]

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

def prob (G : Minor E) (n : ℕ) [Nonempty (Flag G n)] : Chain.Law (Flag G n) :=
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
