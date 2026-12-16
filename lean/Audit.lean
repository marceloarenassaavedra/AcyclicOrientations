import AO
import Lean.Util.CollectAxioms

/-! The estimator, the probability statement, and the entire
finite proof of the spectral bound are checked in this package. -/
#print AO.Orientation.Acyclic
#check AO.Orientation.count_eq_acyclic
#check AO.Orientation.root_independent
#check AO.Orientation.average_cut
#check AO.Orientation.cone_identity
#check AO.Profiles.shuffle_weight
#check AO.Algorithm.total_flags
#check AO.Algorithm.totals
#check AO.Flats.Contraction.value_mean
#check AO.Flats.Contraction.value_bounds
#check AO.Algorithm.expected
#check AO.Sampling.confidence
#check AO.Runtime.precision
#check AO.Ordered.close_law
#check AO.Runtime.step_width
#check AO.Runtime.answer_width
#check AO.Discrete.flag_gap
#check AO.Ordered.success
#check AO.Runtime.run_bound
#check AO.Runtime.poly_degree
#check AO.Exec.run
#check AO.Exec.fpras
#check AO.Paper.acyclic_orientations_fpras
#print axioms AO.Orientation.count_eq_acyclic
#print axioms AO.Discrete.flag_gap
#print axioms AO.Runtime.run_bound
#print axioms AO.Exec.fpras
#print axioms AO.Paper.acyclic_orientations_fpras

open Lean in
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut mods := 0
  let mut checked := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if (`AO).isPrefixOf mod then
      mods := mods + 1
      for c in env.header.moduleData[i]!.constants do
        -- Ignore code-generation stubs when looking for declared axioms.
        -- No exclusions apply to the dependencies collected from theorems.
        if let .axiomInfo a := c then
          unless a.isUnsafe do throwError "Unexpected local axiom {c.name}"
        if c.isTheorem then
          state := (((CollectAxioms.collect c.name).run env).run state).2
          checked := checked + 1
  for a in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  if checked == 0 then throwError "No theorems found"
  logInfo m!"AUDIT OK | modules {mods} | theorem declarations {checked} | axioms {state.axioms}"
