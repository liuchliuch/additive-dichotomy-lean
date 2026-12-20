import AdditiveDichotomyRebuild.NativeFiniteTowerPreparedAssembly
import AdditiveDichotomyRebuild.NativeInfiniteDichotomy
import AdditiveDichotomyRebuild.NativeAxiomFiniteGroupInputs

/-! The finite-tower catalogue and Schreier inputs from the pinned
Axiom Math proofs. -/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerAxiomCatalogue

open CFSG.Blueprint
open CFSG.LocalAnalysis.ComponentInitial (SchreierFor)
open AdditiveDichotomyRebuild.ProjectiveTower

theorem finite_simple_blueprint_catalogue (N : Type) [Group N] [Finite N] [IsSimpleGroup N] :
    Catalog N :=
  NativeAxiomFiniteGroupInputs.finite_simple_blueprint_catalogue N

theorem finite_simple_schreier : SchreierFor Catalog :=
  NativeAxiomFiniteGroupInputs.finite_simple_schreier

/-- Instantiate the finite structural proof with the actual Axiom group
catalogue and Schreier theorem. -/
theorem finite_tower_rigidity_with_axiom_catalogue : FiniteTowerRigidityTarget :=
  NativeFiniteTowerPreparedAssembly.finite_tower_rigidity_from_catalogue
    finite_simple_blueprint_catalogue finite_simple_schreier

/-- The finite catalogue theorem and the infinite-width hardness result
give the dichotomy for complete computational-basis endpoints, with
the fixed thresholds and variable gaps in `FullMainDichotomyClaim`. -/
theorem full_main_dichotomy (G : GateSemantics.GateLibrary) :
    VariableGapSpecification.FullMainDichotomyClaim G :=
  NativeInfiniteDichotomy.fullMainDichotomy_of_finite_rigidity
    finite_tower_rigidity_with_axiom_catalogue G

end AdditiveDichotomyRebuild.NativeFiniteTowerAxiomCatalogue
