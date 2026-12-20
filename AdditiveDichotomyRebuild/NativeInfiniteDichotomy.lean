import AdditiveDichotomyRebuild.NativeEffectiveControlSpanRealization
import AdditiveDichotomyRebuild.NativeRealifiedHardness
import AdditiveDichotomyRebuild.VariableGapQuantumMembership

/-! The infinite-width branch supplies the original reductions with
all native auxiliary endpoints included in their encoded outputs. -/
namespace AdditiveDichotomyRebuild.NativeInfiniteDichotomy

open GateSemantics ProjectiveTower MainDichotomySpecification VariableGapSpecification
open NativeEffectiveControlSpan VariableGapQuantumMembership

theorem fixed_hardness (G : GateLibrary) (hinf : HasInfiniteProjectiveWidth G)
    (hoff : ¬ InStructuralUnion G) :
    BQPHard (nativeModulusGap G) ∧ BQPHard (nativeProbabilityGap G) := by
  have hP : ¬ SatisfiesProductCondition G := fun hp => hoff (Or.inl hp)
  have hM : ¬ SatisfiesMonomialCondition G := fun hm => hoff (Or.inr (Or.inl hm))
  exact NativeRealifiedHardness.fixed_BQPHard (infinite_effective_hopping G hP hM hinf)

theorem fullMainDichotomy_of_infinite (G : GateLibrary) (hinf : HasInfiniteProjectiveWidth G) :
    FullMainDichotomyClaim G :=
  (fullMainDichotomy_iff_fixed_hardness G).2 (fixed_hardness G hinf)

theorem fullMainDichotomy_of_finite_rigidity (hfinite : FiniteTowerRigidityTarget)
    (G : GateLibrary) : FullMainDichotomyClaim G := by
  apply (fullMainDichotomy_iff_fixed_hardness G).2
  intro hoff
  rcases finiteTower_or_infiniteWidth G with hf | hi
  · exact (hoff (hfinite G hf)).elim
  · exact fixed_hardness G hi hoff

end AdditiveDichotomyRebuild.NativeInfiniteDichotomy
