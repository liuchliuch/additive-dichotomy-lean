import AdditiveDichotomyRebuild.HomogeneousPowerActivationComponentPadded
import AdditiveDichotomyRebuild.HomogeneousPowerActivationRecipeSlicing
import AdditiveDichotomyRebuild.HomogeneousPowerActivationFinalCoordinates

/-!
# Activation from a homogeneous X power

For the X-normalized case of `lem:ic-power-activation`, the initial
homogeneous power and the native gates suffice to construct all
projections, nonzero slices, fresh registers, ordered compressions
and pair removals. Transport from a general equatorial axis and
effective encoded compilation are separate steps.
-/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics PauliNormalForm GlobalCommonDiagonal OneSitePauliAlgebra
noncomputable section

/-- A native library without a common monomial frame activates its given
homogeneous X power into a nonscalar unary control or the hopping matrix. -/
theorem homogeneous_X_power_activation (G : GateLibrary) {m : ℕ} (hm : 2 ≤ m)
    (hnonmono : ¬ SatisfiesMonomialCondition G) : ActivationEndpoint G m := by
  obtain ⟨g, i, k, j, B, q, α, β, chain, _hB, _hH, _hqj, _hrest, hab, he⟩ :=
    native_padded_X_finite_slicing_two_words G hnonmono (m-1)
  obtain ⟨rA⟩ := recipe_native_X_padded hm g i
  obtain ⟨rP⟩ := recipe_projectWires hm rA
    (List.ofFn (fun i : Fin (G.arity g + (m-1)) => i)) k
  have hstart := recipe_padded rP
  obtain ⟨r, hrecipe⟩ := recipe_wireSliceChain hm chain.some hstart
  rw [he] at hrecipe
  exact two_word_padded_recipe_activation hm q j α β hab r hrecipe

theorem homogeneous_X_power_alternatives (G : GateLibrary) {m : ℕ} (hm : 2 ≤ m) :
    SatisfiesMonomialCondition G ∨ ActivationEndpoint G m := by
  classical
  by_cases h : SatisfiesMonomialCondition G
  · exact Or.inl h
  · exact Or.inr (homogeneous_X_power_activation G hm h)

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
