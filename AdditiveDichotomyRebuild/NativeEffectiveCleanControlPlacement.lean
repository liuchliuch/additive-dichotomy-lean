import AdditiveDichotomyRebuild.NativeEffectiveCleanControl
import AdditiveDichotomyRebuild.NativeEncodedCleanCompositionPlacement

/-! An ordered placement transports the effective clean family through
literal renumbering of the original native gate ports. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open GateSemantics WeakCompressionBounds
open NativeCleanBlockPlacement NativeEncodedCleanComposition
open BinaryDyadicFixedPrecision (fixedValue)
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G : GateLibrary} {k n : ℕ}

def Family.place (p : Placement k n) {A : Operator (Bits k)} {T : ℝ}
    (f : Family G A T) : Family G (operatorPlacement p A) T where
  output := placeOutput p ∘ f.output
  bitPolyTime := (bitPolyTime_placeOutput p).comp f.bitPolyTime
  correct := by
    intro accuracy timeClock z ht
    obtain ⟨u,hu,he⟩ := f.correct accuracy timeClock z ht
    refine ⟨placeBlock p u, ?_, ?_⟩
    · simp only [Function.comp_apply,hu,placeOutput_encoded]
    · have h := placeBlock_approximates p u (NormedSpace.exp (fixedValue z timeClock.length • A)) _ he
      simpa only [operatorPlacement_exp,operatorPlacement_real_smul] using h

theorem Generator.place (p : Placement k n) {A : Operator (Bits k)} (h : Generator G A) :
    Generator G (operatorPlacement p A) := by
  refine ⟨operatorPlacement_skewAdjoint p A h.1,?_⟩
  intro T hT
  obtain ⟨f⟩ := h.2 T hT
  exact ⟨Family.place p f⟩

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
