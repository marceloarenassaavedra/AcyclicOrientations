import AO.RuntimeMeter
import AO.Ordered

/-! The metered stage uses identical tape coordinates and returns the
same rational output as Ordered.output. Counts include all repetitions
and the integer aggregation over stages. -/
open scoped Classical
open Finset AO.Orientation AO.Flats AO.Algorithm AO.Algorithm.Arithmetic
noncomputable section
namespace AO.Runtime

variable {V : Type} [Fintype V] {p n : ℕ} (G : Graph V (Fin p))
    (hg : Simple G) (hn : Fintype.card V = n+1)
    (o : ∀ i : Fin p, Order (Option V) (Option (Fin (p-(i.val+1))) ⊕ V))
    (start : ∀ i, State G n i) (a : ℕ) (u : Ordered.Tape G a n)

def replica (i : Fin p) (j : Fin (restarts p (Fintype.card V) a)) : Meter ℕ :=
  let t := walkEval (o i) (loopless_stage G hg i) (digits p (n+1) (size G i) a)
    (start i) (rounds p (n+1) (size G i) a) (u i j)
  ⟨valueNum G i t.value,t.ops + ticketOps (n+1) (n+1+p) + 2⟩

include hn in
lemma replica_spec (i : Fin p) (j : Fin (restarts p (Fintype.card V) a)) :
    (replica G hg o start a u i j).value =
      valueNum G i (Ordered.sampled G hg o start a u i j) ∧
    (replica G hg o start a u i j).ops + 2 ≤ repOps p (n+1) (size G i) a := by
  have hv : Fintype.card (Option V) = n+1+1 := by rw [Fintype.card_option,hn]
  have h := walk_eval (o i) (loopless_stage G hg i) (digits p (n+1) (size G i) a)
    (start i) (rounds p (n+1) (size G i) a) (u i j) hv
  simp only [replica,h.1]
  refine ⟨rfl,?_⟩
  unfold repOps obsOps
  rw [add_assoc _ 2 2, add_assoc _ _ (2+2)]
  exact Nat.add_le_add h.2 le_rfl

def stage (i : Fin p) : Meter ℕ :=
  let s := reduceSum (replica G hg o start a u i)
  ⟨clipped s.value (meanDen G (restarts p (Fintype.card V) a)),
    charge (width p (n+1) (size G i) a) * (127 + 16*(size G i+(n+1)+1) + s.ops)⟩

include hn in
lemma stage_spec (i : Fin p) :
    (stage G hg o start a u i).value = ratioNum G i (Ordered.sampled G hg o start a u i) ∧
    (stage G hg o start a u i).ops ≤ stageCost p (Fintype.card V) (size G i) a := by
  have h := replica_spec G hg hn o start a u i
  simp only [stage,reduceSum,fun j => (h j).1]
  refine ⟨rfl,?_⟩
  unfold stageCost stageOps
  have hs := sum_le_sum (s:=univ) (fun j _ => (h j).2)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  conv at hs => rhs; rw [hn]
  conv => rhs; rw [hn]
  apply Nat.mul_le_mul_left
  omega

/-- The outer cost includes preparation from P input edges and the final
reciprocal product. The same pair of naturals is computed tape by tape. -/
def run (P : ℕ) : Meter (ℕ × ℕ) :=
  let v := stage G hg o start a u
  ⟨(resultNum G (restarts p (Fintype.card V) a),∏ i, (v i).value),
    totalCost P (Fintype.card V) a + ∑ i, (v i).ops⟩

include hn in
theorem run_bound (P : ℕ) (hp : p ≤ P) :
    (run G hg o start a u P).value = Ordered.output G hg o start a u ∧
    (run G hg o start a u P).ops ≤ poly P (Fintype.card V) a := by
  have h := stage_spec G hg hn o start a u
  unfold run
  simp only [fun i => (h i).1]
  refine ⟨rfl,?_⟩
  refine (Nat.add_le_add_left (sum_le_sum (s:=univ) (fun i _ => (h i).2)) _).trans ?_
  exact total_bound hp (size G) (fun i => by rw [size_eq]; omega)

end AO.Runtime
