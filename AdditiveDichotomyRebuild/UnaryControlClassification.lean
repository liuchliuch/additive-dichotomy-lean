import AdditiveDichotomyRebuild.UnaryAxisCases
import AdditiveDichotomyRebuild.SeededUnaryNormalization
import AdditiveDichotomyRebuild.EquatorialUnaryClassification
import AdditiveDichotomyRebuild.ObliqueUnaryControlClassification
import AdditiveDichotomyRebuild.ComputationalAxisFinalClassification
import AdditiveDichotomyRebuild.FullUnaryHoppingAssembly
import AdditiveDichotomyRebuild.NonscalarControlActivation

/-! Complete finite-recipe reduction of a nonscalar Hermitian control to
the original product condition, common monomial condition, or actual hopping.
The theorem starts with a given control; obtaining it from a semisimple
compact component and proving encoded compiler runtime remain separate. -/
namespace AdditiveDichotomyRebuild.UnaryControlClassification
open GateSemantics ComputationalSlicing GlobalCommonDiagonal
open OneSitePauliAlgebra hiding UnaryMatrix
open NoncommutingUnaryNativeControl UnaryAxisCases ComputationalAxisControl
open EquatorialUnaryClassification ObliqueUnaryControlClassification
open FullUnaryHoppingAssembly NonscalarControlActivation
open NativePolynomialCleanControl EncodedNativeLieControls NativeSeededControlSoundness
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G : GateLibrary} {s : ℕ} {S : QubitMatrix s}

theorem normalized_axis_full_unary_or_hopping
    (hm : ¬ SatisfiesMonomialCondition G) (u : Coordinates) (hu : normSq u=1)
    (rN : SeededControlRecipe G S (unaryMatrixEquiv (axis u))) :
    (∀ C : QubitMatrix 1, C.conjTranspose=C → Nonempty (SeededControlRecipe G S C)) ∨
      Nonempty (SeededControlRecipe G S DualRailHopping.hopping) := by
  rcases unit_axis_cases u hu with hEq | hZ | hOblique
  · exact from_equatorial_control_full_unary_or_hopping hm (axis u) hEq rN
  · have rZ : SeededControlRecipe G S (unaryQubitMatrix pauliZ) := by
      apply Classical.choice
      rcases hZ with hZ | hZ
      · exact ⟨rN.cast (congrArg unaryMatrixEquiv hZ)⟩
      · refine ⟨?_⟩
        apply SeededControlRecipe.cast (r := SeededControlRecipe.scale (-1) rN)
        rw [hZ, map_neg]
        ext y x
        simp [unaryMatrixEquiv_apply, unaryQubitMatrix]
    exact computational_axis_full_unary_or_hopping hm rZ
  · exact Or.inl (fun C hC => oblique_full_unary_generation hm u hu
      hOblique.1 hOblique.2 rN C hC)

theorem nonscalar_unary_full_unary_or_hopping
    (hm : ¬ SatisfiesMonomialCondition G) {A : QubitMatrix 1}
    (hH : A.conjTranspose=A) (hn : ¬ IsScalar A) (rA : SeededControlRecipe G S A) :
    (∀ C : QubitMatrix 1, C.conjTranspose=C → Nonempty (SeededControlRecipe G S C)) ∨
      Nonempty (SeededControlRecipe G S DualRailHopping.hopping) := by
  obtain ⟨u, hu, ⟨rN⟩⟩ := SeededControlRecipe.normalized_unary_recipe hH hn rA
  exact normalized_axis_full_unary_or_hopping hm u hu rN

theorem nonscalar_control_classification {n : ℕ} {A : QubitMatrix n}
    (hH : A.conjTranspose=A) (hn : ¬ IsScalar A) (rA : SeededControlRecipe G S A) :
    SatisfiesProductCondition G ∨ SatisfiesMonomialCondition G ∨
      Nonempty (SeededControlRecipe G S DualRailHopping.hopping) := by
  classical
  by_cases hm : SatisfiesMonomialCondition G
  · exact Or.inr (Or.inl hm)
  · rcases nonscalar_control_activation hm hH hn rA with hUnary | hD
    · obtain ⟨B, hB, hnB, ⟨rB⟩⟩ := hUnary
      rcases nonscalar_unary_full_unary_or_hopping hm hB hnB rB with hFull | hD
      · rcases full_unary_product_or_hopping G hFull with hP | hD
        · exact Or.inl hP
        · exact Or.inr (Or.inr hD)
      · exact Or.inr (Or.inr hD)
    · exact Or.inr (Or.inr hD)

theorem nonscalar_native_control_classification {n : ℕ} {A : QubitMatrix n}
    (hH : A.conjTranspose=A) (hn : ¬ IsScalar A)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A)) :
    SatisfiesProductCondition G ∨ SatisfiesMonomialCondition G ∨
      PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) := by
  rcases nonscalar_control_classification hH hn (SeededControlRecipe.seed (G := G)) with hP | hM | hD
  · exact Or.inl hP
  · exact Or.inr (Or.inl hM)
  · exact Or.inr (Or.inr (seededControlRecipe_sound hA hD.some))

end
end AdditiveDichotomyRebuild.UnaryControlClassification
