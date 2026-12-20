import AdditiveDichotomyRebuild.ComputationalAxisClassification
import AdditiveDichotomyRebuild.FullUnaryHoppingAssembly

/-! The computational-axis branch of unary-control classification,
with all outcomes stated for the original library and finite actual recipes. -/
namespace AdditiveDichotomyRebuild.ComputationalAxisControl
open GateSemantics GlobalCommonDiagonal OneSitePauliAlgebra
open FullUnaryHoppingAssembly
open NativePolynomialCleanControl EncodedNativeLieControls NativeSeededControlSoundness
noncomputable section

variable {G : GateLibrary} {s : ℕ} {S : QubitMatrix s}

/-- From any seed supplying computational Z, the original library preserves
products, has one common monomial frame, or admits a finite hopping recipe. -/
theorem computational_axis_classification
    (rZ : SeededControlRecipe G S (unaryQubitMatrix pauliZ)) :
    SatisfiesProductCondition G ∨ SatisfiesMonomialCondition G ∨
      Nonempty (SeededControlRecipe G S DualRailHopping.hopping) := by
  classical
  by_cases hm : SatisfiesMonomialCondition G
  · exact Or.inr (Or.inl hm)
  · rcases computational_axis_full_unary_or_hopping hm rZ with hFull | hD
    · rcases full_unary_product_or_hopping G hFull with hP | hD
      · exact Or.inl hP
      · exact Or.inr (Or.inr hD)
    · exact Or.inr (Or.inr hD)

/-- The source Z case, with no supplied native, slicing, or classification
witness: the only initial nonscalar resource is literal one-qubit Z. -/
theorem computational_Z_product_monomial_or_hopping (G : GateLibrary) :
    SatisfiesProductCondition G ∨ SatisfiesMonomialCondition G ∨
      Nonempty (SeededControlRecipe G (unaryQubitMatrix pauliZ) DualRailHopping.hopping) :=
  computational_axis_classification SeededControlRecipe.seed

/-- The mathematical finite recipe also has the already proved positive
native polynomial soundness whenever its initial seed is a native control. -/
theorem computational_axis_native_classification
    (hS : PolynomialNativeCleanGenerator G (skewOperator S))
    (rZ : SeededControlRecipe G S (unaryQubitMatrix pauliZ)) :
    SatisfiesProductCondition G ∨ SatisfiesMonomialCondition G ∨
      PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) := by
  rcases computational_axis_classification rZ with hP | hrest
  · exact Or.inl hP
  · rcases hrest with hM | hD
    · exact Or.inr (Or.inl hM)
    · exact Or.inr (Or.inr (seededControlRecipe_sound hS hD.some))

theorem computational_Z_native_classification (G : GateLibrary)
    (hZ : PolynomialNativeCleanGenerator G (skewOperator (unaryQubitMatrix pauliZ))) :
    SatisfiesProductCondition G ∨ SatisfiesMonomialCondition G ∨
      PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) :=
  computational_axis_native_classification hZ SeededControlRecipe.seed

end
end AdditiveDichotomyRebuild.ComputationalAxisControl
