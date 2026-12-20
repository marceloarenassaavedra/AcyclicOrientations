import AO.LowerPlane
import AO.Flats

/-!
# Rank from point, line and plane incidences

We construct the rank function of the simple rank-four geometry directly
from its incidence axioms. Every set has a least containing face. Adding
an external point increases the dimension of that face by one.
-/
noncomputable section
open scoped Classical
open Finset
namespace AO.Lower.SimpleFour

inductive Face (P Y Z : Type) where
  | bot
  | ptFace (x : P)
  | lnFace (y : Y)
  | plFace (z : Z)
  | allFace

open Face

variable {P Y Z : Type} [Fintype P]
variable (l : P → Y → Prop) (t : P → Z → Prop)

def dim : Face P Y Z → ℕ
  | bot => 0
  | ptFace _ => 1
  | lnFace _ => 2
  | plFace _ => 3
  | allFace => 4

def pts : Face P Y Z → Finset P
  | bot => ∅
  | ptFace x => {x}
  | lnFace y => univ.filter fun x => l x y
  | plFace z => univ.filter fun x => t x z
  | allFace => univ

variable {l t} {i : Y → Z → Prop} (g : SimpleFour P Y Z l t i)

include g
lemma sizes {y : Y} {z : Z} (h : i y z) :
    1 < (pts l t (lnFace y)).card ∧
    (pts l t (lnFace y)).card < (pts l t (plFace z)).card ∧
    (pts l t (plFace z)).card < Fintype.card P := by
  simpa only [pts,Fintype.card_subtype] using g.strict h

lemma many (y : Y) : 1 < (pts l t (lnFace y)).card :=
  (g.sizes (g.line y).choose_spec).1

lemma line_eq {y y' : Y} (h : pts l t (lnFace y) ⊆ pts l t (lnFace y')) : y = y' := by
  obtain ⟨x,hx,u,hu,hne⟩ := one_lt_card.mp (g.many y)
  exact (g.two hne).unique ⟨(mem_filter.mp hx).2,(mem_filter.mp hu).2⟩
    ⟨(mem_filter.mp (h hx)).2,(mem_filter.mp (h hu)).2⟩

lemma incident {y : Y} {z : Z} : pts l t (lnFace y) ⊆ pts l t (plFace z) ↔ i y z := by
  constructor
  · intro h
    obtain ⟨x,hx,u,hu,hne⟩ := one_lt_card.mp (g.many y)
    exact g.closed hne (mem_filter.mp hx).2 (mem_filter.mp hu).2
      (mem_filter.mp (h hx)).2 (mem_filter.mp (h hu)).2
  · intro h x hx
    exact mem_filter.mpr ⟨mem_univ _,g.trans (mem_filter.mp hx).2 h⟩

lemma plane_eq {z z' : Z} (h : pts l t (plFace z) ⊆ pts l t (plFace z')) : z = z' := by
  obtain ⟨y,hy⟩ := g.plane z
  have hs := g.incident.mpr hy
  have hn : ¬ pts l t (plFace z) ⊆ pts l t (lnFace y) :=
    fun h' => not_le_of_gt (g.sizes hy).2.1 (card_le_card h')
  obtain ⟨x,hx,hne⟩ := not_subset.mp hn
  have hx' : ¬ l x y := fun he => hne (mem_filter.mpr ⟨mem_univ _,he⟩)
  exact (g.three hx').unique ⟨hy,(mem_filter.mp hx).2⟩
    ⟨g.incident.mp (hs.trans h),(mem_filter.mp (h hx)).2⟩

private lemma plane_not_line (z : Z) (y : Y) :
    ¬ pts l t (plFace z) ⊆ pts l t (lnFace y) := by
  intro h
  obtain ⟨u,hu⟩ := g.plane z
  have he := g.line_eq ((g.incident.mpr hu).trans h)
  subst u
  exact not_le_of_gt (g.sizes hu).2.1 (card_le_card h)

variable [Nonempty Y]

lemma rigid {A B : Face P Y Z} (h : pts l t A ⊆ pts l t B) (hd : dim B ≤ dim A) :
    A = B := by
  have hc := card_le_card h
  cases A with
  | bot => cases B <;> simp_all [dim]
  | ptFace x =>
    cases B with
    | ptFace u => simp only [pts,singleton_subset_iff,mem_singleton] at h; rw [h]
    | bot => simp [pts] at h
    | _ => simp [dim] at hd
  | lnFace y =>
    have hy := g.many y
    cases B with
    | lnFace u => rw [g.line_eq h]
    | bot | ptFace _ => simp only [pts,card_empty,card_singleton] at hc hy; omega
    | _ => simp [dim] at hd
  | plFace z =>
    obtain ⟨y,hy⟩ := g.plane z
    obtain ⟨h1,h2,_⟩ := g.sizes hy
    cases B with
    | plFace u => rw [g.plane_eq h]
    | lnFace u => exact (g.plane_not_line z u h).elim
    | bot | ptFace _ => simp only [pts,card_empty,card_singleton] at hc h1 h2; omega
    | allFace => simp [dim] at hd
  | allFace =>
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨h1,h2,h3⟩ := g.sizes (g.line y).choose_spec
    rw [pts,card_univ] at hc
    cases B with
    | allFace => rfl
    | plFace z => exact (not_le_of_gt (g.sizes (g.plane z).choose_spec).2.2 hc).elim
    | lnFace u =>
      obtain ⟨_,a,b⟩ := g.sizes (g.line u).choose_spec
      exact (not_le_of_gt (a.trans b) hc).elim
    | bot | ptFace _ => simp only [pts,card_empty,card_singleton] at hc; omega

lemma dim_mono {A B : Face P Y Z} (h : pts l t A ⊆ pts l t B) : dim A ≤ dim B := by
  by_contra! hd
  exact hd.ne (congrArg dim (g.rigid h hd.le).symm)

lemma extend {A : Face P Y Z} {x : P} (hx : x ∉ pts l t A) :
    ∃ B : Face P Y Z, dim B = dim A + 1 ∧ insert x (pts l t A) ⊆ pts l t B ∧
      ∀ C, insert x (pts l t A) ⊆ pts l t C → pts l t B ⊆ pts l t C := by
  have above {C : Face P Y Z} (h : insert x (pts l t A) ⊆ pts l t C) : dim A < dim C := by
    obtain ⟨hx',ha⟩ := insert_subset_iff.mp h
    by_contra! hn
    exact hx ((g.rigid ha hn).symm ▸ hx')
  cases A with
  | bot => exact ⟨ptFace x,rfl,Subset.refl _,fun _ h => h⟩
  | ptFace a =>
    have hn : a ≠ x := fun h => hx (show x ∈ ({a} : Finset P) from mem_singleton.mpr h.symm)
    obtain ⟨y,⟨ha,hy⟩,hu⟩ := g.two hn
    refine ⟨lnFace y,rfl,insert_subset (mem_filter.mpr ⟨mem_univ _,hy⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,ha⟩)),?_⟩
    intro C hc
    have hd := above hc
    obtain ⟨hxc,hac⟩ := insert_subset_iff.mp hc
    have hca := hac (mem_singleton_self a)
    cases C with
    | lnFace u =>
      rw [hu u ⟨(mem_filter.mp hca).2,(mem_filter.mp hxc).2⟩]
    | plFace z =>
      exact g.incident.mpr (g.closed hn ha hy (mem_filter.mp hca).2 (mem_filter.mp hxc).2)
    | allFace => exact subset_univ _
    | _ => simp [dim] at hd
  | lnFace y =>
    have hn : ¬ l x y := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨z,⟨hy,hz⟩,hu⟩ := g.three hn
    refine ⟨plFace z,rfl,insert_subset (mem_filter.mpr ⟨mem_univ _,hz⟩)
      (g.incident.mpr hy),?_⟩
    intro C hc
    have hd := above hc
    obtain ⟨hxc,hyc⟩ := insert_subset_iff.mp hc
    cases C with
    | plFace w => rw [hu w ⟨g.incident.mp hyc,(mem_filter.mp hxc).2⟩]
    | allFace => exact subset_univ _
    | _ => simp [dim] at hd
  | plFace z =>
    refine ⟨allFace,rfl,subset_univ _,?_⟩
    intro C hc
    have hd := above hc
    cases C <;> simp_all only [dim, Nat.not_lt_zero, Nat.reduceLT, Subset.refl]
  | allFace => exact (hx (mem_univ _)).elim

lemma least (S : Finset P) : ∃ A : Face P Y Z, S ⊆ pts l t A ∧
    ∀ B, S ⊆ pts l t B → pts l t A ⊆ pts l t B := by
  induction S using Finset.induction_on with
  | empty => exact ⟨bot,Subset.refl _,fun _ h => h⟩
  | @insert x S _ ih =>
    obtain ⟨A,ha,hm⟩ := ih
    by_cases hx : x ∈ pts l t A
    · exact ⟨A,insert_subset hx ha,fun _ h => hm _ ((subset_insert _ _).trans h)⟩
    obtain ⟨B,_,hb,hm'⟩ := g.extend hx
    refine ⟨B,(insert_subset_insert _ ha).trans hb,?_⟩
    intro C hc
    obtain ⟨ht,hc'⟩ := insert_subset_iff.mp hc
    exact hm' C (insert_subset ht (hm C hc'))

def hull (S : Finset P) : Face P Y Z := (g.least S).choose

lemma sub_hull (S : Finset P) : S ⊆ pts l t (g.hull S) := (g.least S).choose_spec.1
lemma least_hull {S : Finset P} {A : Face P Y Z} (h : S ⊆ pts l t A) :
    pts l t (g.hull S) ⊆ pts l t A := (g.least S).choose_spec.2 A h

lemma hull_mono {S T : Finset P} (h : S ⊆ T) :
    pts l t (g.hull S) ⊆ pts l t (g.hull T) :=
  g.least_hull (h.trans (g.sub_hull T))

lemma hull_of_face (A : Face P Y Z) : g.hull (pts l t A) = A :=
  g.rigid (g.least_hull (Subset.refl _)) (g.dim_mono (g.sub_hull _))

lemma hull_insert {S : Finset P} {x : P} :
    dim (g.hull (insert x S)) = dim (g.hull S) ↔ x ∈ pts l t (g.hull S) := by
  constructor
  · intro h
    rw [g.rigid (g.hull_mono (subset_insert _ _)) h.le]
    exact g.sub_hull _ (mem_insert_self _ _)
  · intro h
    apply le_antisymm
    · exact g.dim_mono (g.least_hull (insert_subset h (g.sub_hull _)))
    exact g.dim_mono (g.hull_mono (subset_insert _ _))

def matroid : Rank P where
  rk S := dim (g.hull S)
  empty := by
    change dim (g.hull (pts l t bot)) = 0
    rw [hull_of_face]; rfl
  mono := fun _ _ h => g.dim_mono (g.hull_mono h)
  step x S := by
    by_cases h : x ∈ pts l t (g.hull S)
    · exact (g.hull_insert.mpr h).le.trans (Nat.le_succ _)
    obtain ⟨B,hd,hb,_⟩ := g.extend h
    exact (g.dim_mono (g.least_hull ((insert_subset_insert x (g.sub_hull S)).trans hb))).trans_eq hd
  span := fun h he => g.hull_insert.mpr (g.hull_mono h (g.hull_insert.mp he))

def ground : Minor P := ⟨g.matroid,univ⟩

theorem rank_of (A : Face P Y Z) : g.matroid.rk (pts l t A) = dim A :=
  congrArg dim (g.hull_of_face A)

theorem close_eq (S : Finset P) : Flats.close g.ground S = pts l t (g.hull S) := by
  ext x
  rw [Flats.mem_close _ (subset_univ _)]
  exact (and_iff_right (mem_univ _)).trans g.hull_insert

theorem face_closed (A : Face P Y Z) : Flats.close g.ground (pts l t A) = pts l t A := by
  rw [g.close_eq,g.hull_of_face]

theorem loopless : Flats.Loopless g.ground := fun x _ => g.rank_of (ptFace x)

theorem rank_four : g.ground.mat.rk g.ground.top = 4 := g.rank_of allFace

theorem rank_pair (x y : P) (hne : x ≠ y) : g.matroid.rk {x,y} = 2 := by
  have h : x ∉ Flats.close g.ground {y} := by
    change x ∉ Flats.close g.ground (pts l t (ptFace y))
    rw [g.face_closed]
    exact fun h => hne (mem_singleton.mp h)
  have hn : g.matroid.rk {x,y} ≠ g.matroid.rk {y} :=
    fun hh => h ((Flats.mem_close _ (subset_univ _)).mpr ⟨mem_univ _,hh⟩)
  have hy : g.matroid.rk {y} = 1 := g.rank_of (ptFace y)
  have := g.matroid.step x {y}
  have := g.matroid.ins x {y}
  omega

end AO.Lower.SimpleFour
namespace AO.Lower

variable (K : Type) [Field K] [Fintype K]

def actual : Minor (Point K) := (geometry (K := K)).ground

theorem actual_top : (actual K).top = univ := rfl
theorem actual_loopless : Flats.Loopless (actual K) := geometry.loopless
theorem actual_rank : (actual K).mat.rk (actual K).top = 4 := geometry.rank_four
theorem actual_pair (x y : Point K) (hne : x ≠ y) :
    (actual K).mat.rk {x,y} = 2 := by
  convert geometry.rank_pair x y hne using 2
  ext z
  simp

end AO.Lower
