module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import CFSG.LocalAnalysis.QuasithinUnique.B1.Interface
public import CFSG.LocalAnalysis.ComponentInitial.KProperPumpUpStatement
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import CFSG.Statement
import CFSG.RankThree.PartOne.TCB.Final
import CFSG.RankThree.PartOne.SPOR.Final

/-! The Axiom Math proofs supply three inputs for the finite-tower argument. -/
public section

namespace AdditiveDichotomyRebuild.NativeAxiomFiniteGroupInputs

theorem finite_simple_classified (H : Type*) [Group H] [Finite H] [IsSimpleGroup H] :
    ∃ c : TauCeti.CFSGIndex, Nonempty (H ≃* c.Group) :=
  (TauCeti.classificationStatement_of_zero CFSG.classification_finite_simple_groups) H

theorem finite_simple_blueprint_catalogue (N : Type) [Group N] [Finite N] [IsSimpleGroup N] :
    CFSG.Blueprint.Catalog N :=
  CFSG.QuasithinUnique.B1.catalog_of_inCatalog
    CFSG.RankThree.PartOne.TCB.catalogBridgeFor_all N (finite_simple_classified N)

theorem finite_simple_schreier :
    CFSG.LocalAnalysis.ComponentInitial.SchreierFor CFSG.Blueprint.Catalog :=
  CFSG.RankThree.PartOne.SPOR.schreierFor_catalog

end AdditiveDichotomyRebuild.NativeAxiomFiniteGroupInputs
