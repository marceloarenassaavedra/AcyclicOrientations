import AO.Reachability
import AO.Candidates
import AO.ChainCoins

/-! A local enumeration of positive rows. Finite vertex and edge orders
are input data. The enumerator performs no search over the set of all flags. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation AO.Flats AO.Chain
namespace AO.Runtime

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {r : ℕ}

structure Order (V E : Type) [Fintype V] [Fintype E] where
  vertices : List V
  edges : List E
  vc : ∀ v, v ∈ vertices
  ec : ∀ e, e ∈ edges
  vl : vertices.length = Fintype.card V
  el : edges.length = Fintype.card E

def canonical (V E : Type) [Fintype V] [Fintype E] : Order V E :=
  ⟨univ.toList,univ.toList,fun v => by simp,fun e => by simp,by simp,by simp⟩

abbrev Arr (E : Type) (r : ℕ) := Fin (r+1) → Finset E

variable (o : Order V E) (x : Flag G r)

def closeBy (G : Graph V E) (S : Finset E) := (Floyd.computeWith G S o.vertices).1

lemma closeBy_spec (G : Graph V E) (S : Finset E) :
    closeBy o G S = close G S ∧ (Floyd.computeWith G S o.vertices).2 = Fintype.card V ^ 3 := by
  rw [closeBy,Floyd.computeWith_spec G _ _ o.vc,o.vl]
  simp [pow_succ _ 2,mul_comm]

def attempt (i : Fin (r-1)) (e f : E) : List (Arr E r) :=
  let A := x.val (left i).castSucc
  let B := closeBy o G (insert e A)
  let C := closeBy o G (insert f B)
  if e ∉ A ∧ f ∉ B ∧ x.val (right i).succ = C then
    [fun j => if j.val = i.val+1 then B else x.val j]
  else []

lemma attempt_ok (i : Fin (r-1)) (e f : E) (F : Arr E r) :
    F ∈ attempt o x i e f ↔ F ∈ Flats.attempt i x (e,f) := by
  unfold attempt Flats.attempt
  simp only [fun A => (closeBy_spec o G A).1]
  split <;> simp

def rowList (i : Fin (r-1)) : List (Arr E r) :=
  o.edges.flatMap fun e => o.edges.flatMap fun f => attempt o x i e f

lemma rowList_mem (i : Fin (r-1)) (F : Arr E r) :
    F ∈ rowList o x i ↔ F ∈ scan i x := by
  simp only [rowList,List.mem_flatMap,o.ec,true_and,attempt_ok,scan,mem_biUnion,
    mem_univ,Prod.exists]

def raw := (List.ofFn (rowList o x)).flatten

def support := (raw o x).dedup

lemma support_mem (F : Arr E r) (hg : Loopless G) :
    F ∈ support o x ↔ F ∈ neighbors x := by
  simp only [support,List.mem_dedup,raw,List.mem_flatten,List.mem_ofFn,
    neighbors,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨l,⟨i,rfl⟩,hm⟩
    exact ⟨i,(scan_eq i x hg) ▸ (rowList_mem o x i F).mp hm⟩
  · rintro ⟨i,h⟩
    rw [← scan_eq i x hg] at h
    exact ⟨_,⟨i,rfl⟩,(rowList_mem o x i F).mpr h⟩

lemma support_valid {F : Arr E r} (h : F ∈ support o x) (hg : Loopless G) :
    Valid G F := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ((support_mem o x _ hg).mp h)
  exact (mem_filter.mp hi).2

lemma support_length (hg : Loopless G) :
    (support o x).length ≤ (r-1) * Fintype.card E := by
  have he : (support o x).toFinset = neighbors x := by
    ext y
    rw [List.mem_toFinset,support_mem o x y hg]
  rw [← List.toFinset_card_of_nodup (show (support o x).Nodup from List.nodup_dedup _),he]
  exact neighbors_bound x

def stateAt (hg : Loopless G) (j : Fin (support o x).length) : Flag G r :=
  ⟨(support o x).get j,support_valid o x ((support o x).get_mem j) hg⟩

def index (hg : Loopless G) (μ : Law (Flag G r)) :
    {y // 0 < heat μ obs x y} ≃ Fin (support o x).length := by
  let f (i : Fin (support o x).length) : {y // 0 < heat μ obs x y} :=
    ⟨stateAt o x hg i,(heat_candidates x _ μ).mpr
      ((support_mem o x _ hg).mp ((support o x).get_mem i))⟩
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · intro a b h
    have hn : (support o x).Nodup := List.nodup_dedup _
    exact hn.get_inj_iff.mp (congrArg (fun z => z.val.val) h)
  · intro y
    have hy := (support_mem o x _ hg).mpr ((heat_candidates x _ μ).mp y.property)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hy
    exact ⟨j,Subtype.ext (Subtype.ext hj)⟩

theorem index_eq (hg : Loopless G) (μ : Law (Flag G r)) (j : Fin (support o x).length) :
    ((index o x hg μ).symm j).val = stateAt o x hg j := rfl

end AO.Runtime
