import AO.Fpras

/-! Tiny executable checks. The two exact branches do not inspect their
bit tapes. For the triangle we run a single transition with three bits
and enumerate the eight possible words. We test a three-flag batch for a
single edge and deduplicate a parallel pair. The last computation gives the
bit budget of the full estimator for one edge at accuracy 1/2, without
running that estimator. -/
open Finset AO.Orientation AO.Runtime
namespace AO.Exec.Demo

def order (n m : ℕ) : Order (Fin n) (Fin m) :=
  ⟨List.finRange _, List.finRange _, List.mem_finRange, List.mem_finRange, by simp, by simp⟩

def edgeless : Graph (Fin 2) (Fin 0) := ⟨Fin.elim0, Fin.elim0⟩
def loop : Graph (Fin 1) (Fin 1) := ⟨id, id⟩

def emptyResult := AO.Exec.run (order 2 0) edgeless 1 2 (fun _ _ _ _ => false)
def loopResult := AO.Exec.run (order 1 1) loop 1 2 (fun _ _ _ _ => false)
#eval emptyResult
#eval loopResult
#guard emptyResult == (1, 1)
#guard loopResult == (0, 1)

def triangle : Graph (Fin 3) (Fin 3) := ⟨id, fun e => e + 1⟩
def start : Arr (Fin 3) 2 :=
  fun i => if i.val = 0 then ∅ else if i.val = 1 then {0} else univ

def sample (q : ℕ) : Arr (Fin 3) 2 :=
  walk triangle (order 3 3) 3 start 1 (fun _ j => q.testBit j.val)

def labels (s : Finset (Fin 3)) : List (Fin 3) :=
  (List.finRange 3).filter fun e => e ∈ s

def lastFlag := List.ofFn fun i => labels (sample 7 i)
def firstEdges := (List.range 8).map fun q => labels (sample q 1)
#eval lastFlag
#eval firstEdges
#guard lastFlag == [[], [2], [0, 1, 2]]
#guard firstEdges == [[0], [0], [1], [1], [1], [2], [2], [2]]

def single : Graph (Fin 2) (Fin 1) := ⟨fun _ => 0, fun _ => 1⟩
-- A small deterministic test of the nontrivial branch. Use each of the
-- three flags of the cone exactly once. This exercises the observation,
-- the averaging, the clipping and the final reciprocal product.
def batch (i : Fin 1) (j : Fin 3) : LayersAt (Fin 2) 1 i :=
  let o := order 2 1
  let x := stageStart o single (n := 1) (by simp) i
  walk (Algorithm.H single i) (stageOrder o i) 3 x 1
    (fun _ k => (3*j.val).testBit k.val)

def firstLayers := (List.finRange 3).map (fun j => batch 0 j 1)
#guard firstLayers.dedup.length == 3

def singleResult := evaluate single batch
#eval singleResult
#guard singleResult.2 > 0
#guard singleResult.1 == 2 * singleResult.2

def parallel : Graph (Fin 2) (Fin 2) := ⟨id, fun e => 1 - e⟩
#guard AO.Exec.q (order 2 2) parallel == 1

def totalBits := restarts 1 2 2 * (digits 1 2 3 2 * rounds 1 2 3 2)
#eval totalBits
#guard totalBits == 2876634877132800
example : totalBits = Ordered.bits single 2 := by
  simp [totalBits, Ordered.bits, Algorithm.size]

end AO.Exec.Demo

