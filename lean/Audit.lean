import AO
import Lean.Util.CollectAxioms

#check AO.Paper.acyclic_orientations_fpras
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
