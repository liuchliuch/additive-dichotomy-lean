import AdditiveDichotomyRebuild.NativeFiniteTowerAxiomCatalogue
import Lean

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option autoImplicit false
theorem FinalVerificationEndpoints.checked0 : AdditiveDichotomyRebuild.ProjectiveTower.FiniteTowerRigidityTarget :=
  AdditiveDichotomyRebuild.NativeFiniteTowerAxiomCatalogue.finite_tower_rigidity_with_axiom_catalogue

theorem FinalVerificationEndpoints.checked1 : ∀ G : AdditiveDichotomyRebuild.GateSemantics.GateLibrary, AdditiveDichotomyRebuild.VariableGapSpecification.FullMainDichotomyClaim G :=
  AdditiveDichotomyRebuild.NativeFiniteTowerAxiomCatalogue.full_main_dichotomy

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let endpoints := [(``AdditiveDichotomyRebuild.NativeFiniteTowerAxiomCatalogue.finite_tower_rigidity_with_axiom_catalogue, ``FinalVerificationEndpoints.checked0), (``AdditiveDichotomyRebuild.NativeFiniteTowerAxiomCatalogue.full_main_dichotomy, ``FinalVerificationEndpoints.checked1)]
  for (name, checked) in endpoints do
    let some info := env.find? name
      | throwError "Missing endpoint: {name}"
    let some checkedInfo := env.find? checked
      | throwError "Missing typed endpoint wrapper: {checked}"
    unless info.isTheorem do
      throwError "Endpoint is not a theorem: {name}"
    unless ← liftTermElabM (Meta.isDefEq info.type checkedInfo.type) do
      throwError "Endpoint has additional parameters or a different type: {name}"
    let axioms ← collectAxioms name
    let wrapperAxioms ← collectAxioms checked
    unless axioms.all (fun ax => allowed.contains ax) &&
        wrapperAxioms.all (fun ax => allowed.contains ax) do
      throwError "Nonstandard transitive endpoint axioms: {name}"
    liftIO <| IO.println s!"ENDPOINT_DECL\t{name}\t{String.intercalate "," (axioms.toList.map (·.toString))}"
  liftIO <| IO.println "ENDPOINT_COMPLETE"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ]
  let mut failures : Nat := 0
  for target in targets do
    let some moduleIdx := env.getModuleIdx? target
      | throwError "Target module was not imported: {target}"
    let targetData := env.header.moduleData[moduleIdx.toNat]!
    let mut count : Nat := 0
    let mut theoremCount : Nat := 0
    for info in targetData.constants do
      let axioms ← collectAxioms info.name
      let kind := if info.isTheorem then "theorem" else "other"
      liftIO <| IO.println s!"AUDIT_DECL\t{target}\t{info.name}\t{kind}\t{String.intercalate "," (axioms.toList.map (·.toString))}"
      if !axioms.all (fun ax => allowed.contains ax) then
        failures := failures + 1
        liftIO <| IO.println s!"AUDIT_REJECT\t{target}\t{info.name}"
      count := count + 1
      if info.isTheorem then
        theoremCount := theoremCount + 1
    -- Import-only aggregate modules legitimately contain zero declarations.
    liftIO <| IO.println s!"AUDIT_COUNT\t{target}\t{count}\t{theoremCount}"
  if failures != 0 then
    throwError "Nonstandard transitive axiom dependencies in {failures} declarations"
  liftIO <| IO.println "AUDIT_COMPLETE"
