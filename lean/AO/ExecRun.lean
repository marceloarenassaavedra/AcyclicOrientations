import AO.ExecReturn
import AO.ExecWalk
import AO.Accuracy

/-! An implementation of the integer estimator. The caller supplies one
ordered vertex list, one ordered edge list, and independent fair bits.
The only rational arithmetic at the interface is a pair of naturals. -/
open Finset AO.Orientation AO.Algorithm
namespace AO.Exec

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (o : Runtime.Order V E) {p n : ℕ} (G : Graph V (Fin p)) (a : ℕ)
  (hn : Fintype.card V = n+1)

def vertexNumbering (hn : Fintype.card V = n+1) :=
  (vertexEquiv o).trans (finCongr hn)

def stageStart (hn : Fintype.card V = n+1) (i : Fin p) : LayersAt V n i :=
  levels (insertEdge (B G i) (G.tail i) (G.head i)) (vertexNumbering o hn)

def drawOne (hn : Fintype.card V = n+1) (i : Fin p)
    (u : Ordered.Word G a n i) : LayersAt V n i :=
  walk (H G i) (stageOrder o i) (Runtime.digits p (n+1) (size G i) a)
    (stageStart o G hn i) (Runtime.rounds p (n+1) (size G i) a) u

def core (hn : Fintype.card V = n+1) (u : Ordered.Tape G a n) : ℕ × ℕ :=
  evaluate G (fun i j => drawOne o G a hn i (u i j))

noncomputable def start (hg : Simple G) (hn : Fintype.card V = n+1) (i : Fin p) :
    State G n i :=
  Flats.Star.flag _ (vertexNumbering o hn)
    (Profiles.loopless_insert _ (B_loopless G hg.1 i) (hg.1 i))

theorem drawOne_eq (hg : Simple G) (i : Fin p) (u : Ordered.Word G a n i) :
    drawOne o G a hn i u = (Ordered.one G hg (stageOrder o) (start o G hg hn) a i u).val := by
  unfold drawOne stageStart
  rw [levels_eq _ _ (Profiles.loopless_insert _ (B_loopless G hg.1 i) (hg.1 i))]
  exact walk_eq _ (loopless_stage G hg i) _ (start o G hg hn i) _ _

theorem core_eq (hg : Simple G) (u : Ordered.Tape G a n) :
    core o G a hn u = Ordered.output G hg (stageOrder o) (start o G hg hn) a u := by
  unfold core
  simp_rw [drawOne_eq o G a hn hg]
  exact evaluate_eq G (Ordered.sampled G hg (stageOrder o) (start o G hg hn) a u)

theorem core_success (hg : Simple G) (hp : 0 < p) (ha : 0 < a) :
    (∑ u : Ordered.Tape G a n, Sampling.failure (count G) (a:ℝ)⁻¹
      (Ordered.value (core o G a hn u))) / (Fintype.card (Ordered.Tape G a n) : ℝ) ≤ 1/4 := by
  simp_rw [core_eq o G a hn hg]
  exact Ordered.success G hg hp hn _ _ _ ha

variable (F : Graph V E)
abbrev Coins (a : ℕ) := Ordered.Tape (input o F) a (Fintype.card V - 1)

/-- The computable estimator, with inverse accuracy a ≥ 1. The final
branch is unreachable for nonempty loopless inputs. -/
def estimate (a : ℕ) (u : Coins o F a) : ℕ × ℕ :=
  if loopless o F then
    if 0 < q o F then
      if h : Fintype.card V = (Fintype.card V - 1)+1 then core o (input o F) a h u else (1,1)
    else (1,1)
  else (0,1)

def run (num den : ℕ) (u : Coins o F (Accuracy.ceiling num den)) :=
  estimate o F (Accuracy.ceiling num den) u

end AO.Exec
