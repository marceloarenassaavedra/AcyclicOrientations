import AO.RuntimeCost

/-! An instrumented version of sparse arithmetic. It shares only the
deduplicated list across threshold calls. It pays for both endpoints of
every interval and for repeated evaluation of all nested arithmetic.
Loop reductions include initialization, an arithmetic update and iteration.
See AO.RuntimeCost for the operation counts and word charges. -/
noncomputable section
open scoped Classical
open Finset AO.Orientation AO.Flats AO.Profiles
namespace AO.Runtime

structure Meter (α : Type) where
  value : α
  ops : ℕ

def reduceSum {n : ℕ} (a : Fin n → Meter ℕ) : Meter ℕ :=
  ⟨∑ i, (a i).value, 1 + ∑ i, ((a i).ops + 2)⟩
def reduceProd {n : ℕ} (a : Fin n → Meter ℕ) : Meter ℕ :=
  ⟨∏ i, (a i).value, 1 + ∑ i, ((a i).ops + 2)⟩

private lemma flat_bound {X Y : Type} (l : List X) (f : X → List Y) {n : ℕ}
    (h : ∀ x, (f x).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h a)

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {r : ℕ}
  (o : Order V E) (x : Flag G r) (hg : Loopless G)

theorem rows_bound (i : Fin (r-1)) : (rowList o x i).length ≤ Fintype.card E ^ 2 := by
  rw [← o.el, sq]
  apply flat_bound
  intro e
  rw [← Nat.mul_one o.edges.length]
  apply flat_bound
  intro f
  unfold attempt
  dsimp only
  split <;> simp

theorem raw_bound : (raw o x).length ≤ probes r (Fintype.card E) := by
  let l := List.ofFn (rowList o x)
  have h (z) (_hz : z ∈ l) : (z : List (Arr E r)).length ≤ Fintype.card E ^ 2 := by
    obtain ⟨i,rfl⟩ := (List.mem_ofFn _ _).mp _hz
    exact rows_bound o x i
  have h₀ (u : List (List (Arr E r))) (hu : ∀ z ∈ u, z.length ≤ Fintype.card E ^ 2) :
      u.flatten.length ≤ u.length * Fintype.card E ^ 2 := by
    induction u with
    | nil => simp
    | cons z u ih =>
      rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih (fun t ht => hu t (List.mem_cons_of_mem _ ht)))
        (hu z (List.mem_cons_self _ _))
  simpa only [l,List.length_ofFn] using h₀ l h

/-- Scan charges per trial are padded to the same amount. Only successful
trials go to the all-pairs duplicate elimination. -/
def scanEval : Meter (List (Arr E r)) :=
  let s := raw o x
  ⟨s.dedup, scanOps (Fintype.card V) r (Fintype.card E) s.length⟩

def ticketEval (i : Fin (r-1)) (j : Fin (support o x).length) : Meter ℕ :=
  ⟨siteNum profile (Fintype.card E) (obs i) x (stateAt o x hg j),
    ticketOps r (Fintype.card E)⟩

def siteEval (i : Fin (r-1)) : Meter ℕ :=
  reduceSum (ticketEval o x hg i)

def baseEval : Meter ℕ := reduceProd (siteEval o x hg)

def numEval (j : Fin (support o x).length) : Meter ℕ :=
  reduceSum (fun i =>
    let t := ticketEval o x hg i j
    let d := baseEval o x hg
    let s := siteEval o x hg i
    ⟨t.value * (d.value / s.value), t.ops + d.ops + s.ops + 4⟩)

def prefEval (k : ℕ) : Meter ℕ :=
  reduceSum (fun j : Fin (support o x).length =>
    let a := numEval o x hg j
    ⟨if j.val < k then a.value else 0, a.ops+2⟩)

def threshEval (b k : ℕ) : Meter ℕ :=
  let a := prefEval o x hg k
  let d := baseEval o x hg
  ⟨2^b * a.value / (d.value * (r-1)), a.ops + d.ops + 5⟩

def indexEval {b : ℕ} (u : Fin (2^b)) : Meter ℕ :=
  reduceSum (fun j : Fin (support o x).length =>
    let l := threshEval o x hg b j.val
    let h := threshEval o x hg b (j.val+1)
    ⟨if l.value ≤ u.val ∧ u.val < h.value then j.val else 0, l.ops+h.ops+6⟩)

def stepEval {b : ℕ} (u : Fin (2^b)) : Meter (Flag G r) :=
  let s := scanEval o x
  let k := indexEval o x hg u
  ⟨if h : k.value < (support o x).length then stateAt o x hg ⟨k.value,h⟩ else x,
    s.ops + (8*(b+1) + k.ops + 4*cells r (Fintype.card E))⟩

lemma site_eval_ops (i : Fin (r-1)) :
    (siteEval o x hg i).ops = siteOps r (Fintype.card E) (support o x).length := by
  simp [siteEval,reduceSum,ticketEval,siteOps]

lemma base_eval_ops :
    (baseEval o x hg).ops = baseOps r (Fintype.card E) (support o x).length := by
  simp [baseEval,reduceProd,site_eval_ops,baseOps]

lemma num_eval_ops (j : Fin (support o x).length) :
    (numEval o x hg j).ops = numOps r (Fintype.card E) (support o x).length := by
  simp [numEval,reduceSum,ticketEval,site_eval_ops,base_eval_ops,numOps,add_assoc]

lemma pref_eval_ops (k : ℕ) :
    (prefEval o x hg k).ops = prefOps r (Fintype.card E) (support o x).length := by
  simp [prefEval,reduceSum,num_eval_ops,prefOps,add_assoc]

lemma thresh_eval_ops (b k : ℕ) :
    (threshEval o x hg b k).ops = thresholdOps r (Fintype.card E) (support o x).length := by
  simp [threshEval,pref_eval_ops,base_eval_ops,thresholdOps]

lemma index_eval_ops {b : ℕ} (u : Fin (2^b)) :
    (indexEval o x hg u).ops =
      1+(support o x).length*(2*thresholdOps r (Fintype.card E) (support o x).length + 8) := by
  simp [indexEval,reduceSum,thresh_eval_ops,two_mul,add_assoc]

theorem step_eval {b : ℕ} (u : Fin (2^b)) (hv : Fintype.card V = r+1) :
    (stepEval o x hg u).value = step o x hg u ∧
    (stepEval o x hg u).ops ≤ updateOps r (Fintype.card E) b := by
  refine ⟨?_,?_⟩
  · have hk : (indexEval o x hg u).value = chooseIndex o x hg u := by
      unfold indexEval chooseIndex
      dsimp only [reduceSum]
      refine sum_congr rfl fun j _ => ?_
      unfold hit
      split <;> split <;> first | rfl | contradiction
    simp only [stepEval,step,hk]
  · have h1 := raw_bound o x
    have h2 := support_length o x hg
    simp only [stepEval,scanEval,hv,index_eval_ops,updateOps]
    apply Nat.add_le_add
    · unfold scanOps
      gcongr
    · refine le_trans (le_of_eq ?_) (select_mono (r:=r) (m:=Fintype.card E) (le_refl b) h2)
      unfold selectOps
      omega

def walkEval (b : ℕ) (start : Flag G r) :
    (t : ℕ) → (Fin t → Fin b → Bool) → Meter (Flag G r)
  | 0, _ => ⟨start,initOps r (Fintype.card E)⟩
  | t+1, u =>
    let state := walkEval b start t (Fin.tail u)
    let y := stepEval o state.value hg (Chain.bitWord b (u 0))
    ⟨y.value,state.ops+y.ops⟩

theorem walk_eval (b : ℕ) (start : Flag G r) (t : ℕ) (u : Fin t → Fin b → Bool)
    (hv : Fintype.card V = r+1) :
    (walkEval o hg b start t u).value = walk o hg b start t u ∧
    (walkEval o hg b start t u).ops ≤ initOps r (Fintype.card E) +
      t * updateOps r (Fintype.card E) b := by
  induction t with
  | zero => simp [walkEval,walk]
  | succ t ih =>
    obtain ⟨he,hw⟩ := ih (Fin.tail u)
    simp only [walkEval,walk,he,Nat.succ_mul,← add_assoc]
    have h := step_eval o (walk o hg b start t (Fin.tail u)) hg (Chain.bitWord b (u 0)) hv
    exact ⟨h.1, Nat.add_le_add hw h.2⟩

end AO.Runtime
