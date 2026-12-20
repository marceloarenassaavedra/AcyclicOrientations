import AO.LowerFlag
import AO.LowerRank
import AO.NbcFlags
import Mathlib.Tactic.FinCases

/-!
# Incidence flags are complete flags of the rank-four matroid

The bijection preserves the product of the layer fractions and each of
the three partitions obtained by deleting one level.
-/
noncomputable section
open scoped Classical
open Finset
namespace AO.Lower
open SimpleFour SimpleFour.Face

namespace SimpleFour

variable {P Y Z : Type} [Fintype P] {l : P → Y → Prop} {t : P → Z → Prop}
  {i : Y → Z → Prop} (g : SimpleFour P Y Z l t i) [Nonempty Y]
include g

lemma face_step {A B : Face P Y Z} (hs : pts l t A ⊆ pts l t B) (hd : dim B = dim A + 1) :
    ∃ x ∉ pts l t A, pts l t B = Flats.close g.ground (insert x (pts l t A)) := by
  have hn : ¬ pts l t B ⊆ pts l t A := by
    intro h
    have := g.dim_mono h
    omega
  obtain ⟨x,hx,hne⟩ := not_subset.mp hn
  refine ⟨x,hne,(Nbc.spans_flat g.ground (subset_univ _) (g.face_closed B)
    (insert_subset hx hs) ?_).symm⟩
  rw [Nbc.jump g.ground (subset_univ _) (mem_univ x) (by rwa [g.face_closed])]
  change g.matroid.rk _ + 1 = g.matroid.rk _
  rw [g.rank_of,g.rank_of,hd]

lemma face_level (F : Flats.Flag g.ground 4) (j : Fin 5) :
    ∃ A : Face P Y Z, dim A = j.val ∧ F.val j = pts l t A := by
  refine ⟨g.hull (F.val j),?_,(Flats.flat_closed g.loopless F j).symm.trans (g.close_eq _)⟩
  change g.ground.mat.rk (F.val j) = j.val
  induction j using Fin.induction with
  | zero => rw [F.property.1,g.ground.mat.empty]; rfl
  | succ i ih =>
    obtain ⟨x,hx,he⟩ := F.property.2.2 i
    rw [he,Flats.rk_close,Nbc.jump g.ground (subset_univ _) (mem_univ x)
      (by rwa [Flats.flat_closed g.loopless]),ih]
    rfl

end SimpleFour

variable {K : Type} [Field K] [Fintype K]

private def faces (f : Flag K) : Fin 5 → Face (Point K) (Line K) (Plane K)
  | 0 => bot
  | 1 => ptFace f.val.1
  | 2 => lnFace f.val.2.1
  | 3 => plFace f.val.2.2
  | 4 => allFace

private def asFlag (f : Flag K) : Flats.Flag (actual K) 4 := by
  refine ⟨fun j => pts pl pt (faces f j),rfl,rfl,?_⟩
  intro j
  apply (geometry (K := K)).face_step (A := faces f j.castSucc) (B := faces f j.succ)
  · fin_cases j
    · exact empty_subset _
    · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,f.property.1⟩)
    · exact geometry.incident.mpr f.property.2
    · exact subset_univ _
  · fin_cases j <;> rfl

private lemma asFlag_injective : Function.Injective (asFlag (K := K)) := by
  intro f g h
  have H : ∀ i, (asFlag f).val i = (asFlag g).val i := congrFun (congrArg Subtype.val h)
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact singleton_injective (H 1)
  · exact geometry.line_eq (H 2).le
  · exact geometry.plane_eq (H 3).le

private lemma asFlag_surjective : Function.Surjective (asFlag (K := K)) := by
  intro F
  have one : ∃ x, F.val 1 = pts pl pt (ptFace x) := by
    obtain ⟨A,h,h'⟩ := (geometry (K := K)).face_level F 1
    cases A <;> simp [dim] at h
    exact ⟨_,h'⟩
  have two : ∃ y, F.val 2 = pts pl pt (lnFace y) := by
    obtain ⟨A,h,h'⟩ := (geometry (K := K)).face_level F 2
    cases A <;> simp [dim] at h
    exact ⟨_,h'⟩
  have three : ∃ z, F.val 3 = pts pl pt (plFace z) := by
    obtain ⟨A,h,h'⟩ := (geometry (K := K)).face_level F 3
    change dim A = 3 at h
    cases A <;> simp [dim] at h
    exact ⟨_,h'⟩
  obtain ⟨x,hx⟩ := one
  obtain ⟨y,hy⟩ := two
  obtain ⟨z,hz⟩ := three
  have hxy : pl x y := by
    have hs : F.val 1 ⊆ F.val 2 := (Flats.level_lt F 1).1
    rw [hx,hy] at hs
    exact (mem_filter.mp (hs (mem_singleton_self x))).2
  have hyz : lt y z := by
    have hs : F.val 2 ⊆ F.val 3 := (Flats.level_lt F 2).1
    rw [hy,hz] at hs
    exact geometry.incident.mp hs
  refine ⟨⟨(x,y,z),hxy,hyz⟩,Subtype.ext ?_⟩
  funext j
  fin_cases j
  · exact F.property.1.symm
  · exact hx.symm
  · exact hy.symm
  · exact hz.symm
  · exact F.property.2.1.symm

def flagEquiv (K : Type) [Field K] [Fintype K] : Flag K ≃ Flats.Flag (actual K) 4 :=
  Equiv.ofBijective asFlag ⟨asFlag_injective,asFlag_surjective⟩

private lemma term_eq (F : Flats.Flag (actual K) 4) (j : Fin 4) :
    Flats.term F j = ((F.val j.succ).card - ((F.val j.castSucc).card : ℝ)) /
      (F.val j.succ).card := by
  have hd : (Flats.delta F j : ℝ) + (F.val j.castSucc).card = (F.val j.succ).card := by
    exact_mod_cast Flats.delta_eq F j
  rw [Flats.term,eq_sub_of_add_eq hd]

theorem equip_weight (f : Flag K) :
    Profiles.weight (Flats.profile (flagEquiv K f)) = weight f := by
  rw [Flats.profile_weight, Fin.prod_univ_four,term_eq,term_eq,term_eq,term_eq]
  let F := flagEquiv K f
  have h0 : (F.val 0).card = 0 := card_empty
  have h1 : (F.val 1).card = 1 := card_singleton _
  have h2 : (F.val 2).card = nL f.val.2.1 := (Fintype.card_subtype _).symm
  have h3 : (F.val 3).card = nT f.val.2.2 := (Fintype.card_subtype _).symm
  have h4 : (F.val 4).card = Fintype.card (Point K) := card_univ
  let a (j : Fin 5) := ((F.val j).card : ℝ)
  change (a 1 - a 0) / a 1 * ((a 2 - a 1) / a 2) *
    ((a 3 - a 2) / a 3) * ((a 4 - a 3) / a 4) = weight f
  simp only [a,h0,h1,h2,h3,h4,Nat.cast_zero,Nat.cast_one,sub_zero,div_one,one_mul,weight]

theorem equip_obs (i : Fin 3) (f g : Flag K) :
    Flats.obs i (flagEquiv K f) = Flats.obs i (flagEquiv K g) ↔ obs i f = obs i g := by
  constructor
  · intro h
    have H := Flats.obs_eq h
    fin_cases i <;> simp only [obs,Prod.mk.injEq,Option.some.injEq,true_and,and_true]
    · exact ⟨geometry.line_eq (H 2 (by decide)).le,geometry.plane_eq (H 3 (by decide)).le⟩
    · exact ⟨singleton_injective (H 1 (by decide)),geometry.plane_eq (H 3 (by decide)).le⟩
    · exact ⟨singleton_injective (H 1 (by decide)),geometry.line_eq (H 2 (by decide)).le⟩
  · intro h
    funext j
    change (if j.val = i.val+1 then ∅ else pts pl pt (faces f j)) =
      (if j.val = i.val+1 then ∅ else pts pl pt (faces g j))
    fin_cases i <;> simp [obs] at h <;> fin_cases j <;> simp [faces,h.1,h.2]

end AO.Lower
