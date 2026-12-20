import AO
import Lean.Util.CollectAxioms

#print AO.Paper.Correct
#print AO.Paper.fraction
#print AO.Paper.algorithm
#print AO.Paper.estimate
#print AO.Paper.sampled
#check AO.Paper.rankOf_eq
#check AO.Paper.card_coins
#check AO.Paper.nbc_correct
#check AO.Cone.cone_count
#check AO.Cone.oracle_eq
#check AO.Paper.acyclic_orientations_correct
#check AO.Discrete.flag_gap
#check AO.Lower.rank_four_lower
#check AO.Lower.no_rank_bound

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
