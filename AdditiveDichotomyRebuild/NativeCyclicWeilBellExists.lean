import AdditiveDichotomyRebuild.NativeCyclicActualChargeMoments
import AdditiveDichotomyRebuild.NativeBulkMultiplicityRigidity

/-! A moment-three witness on the full cubic charge forces an actual
native Bell form through the physical compressed commutant. -/
namespace AdditiveDichotomyRebuild.NativeCyclicActualGauge

open GateSemantics ProjectiveTower TensorSquareReduction Representation
open HomogeneousRayReflection Filter FiniteCharacterAsymptotics
open NativeUnaryBootstrapAssembly NativeMultiplicityOccurrence
open NativeMultiplicitySliceRealization NativeIrreducibleSliceCoordinates
open NativeMultiplicityMoments NativeFullCommutantMultiplicity NativeBulkMultiplicityRigidity
open NativeFusionVisibility NativeDihedralSocleExtraction NativeBellCharacterBridge
open NativeCyclicChargeNormalizer

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

private theorem fourthMoment_eq_of_ordinary_equiv {Γ ι ι' : Type} [Group Γ] [Fintype Γ]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (A : Γ →* Matrix.unitaryGroup ι ℂ) (A' : Γ →* Matrix.unitaryGroup ι' ℂ)
    (e : Representation.Equiv (MultiplicityBellForms.representation A)
      (MultiplicityBellForms.representation A')) :
    FiniteMoment.fourthMoment (fun g => (A g).val) =
      FiniteMoment.fourthMoment (fun g => (A' g).val) := by
  have ht (g : Γ) : Matrix.trace (A g).val = Matrix.trace (A' g).val := by
    have h := congrFun (Representation.char_iso e) g
    exact ((FiniteMomentCommutant.matrixRepresentation_character (matrixUnits A) g).symm.trans h).trans
      (FiniteMomentCommutant.matrixRepresentation_character (matrixUnits A') g)
  simp only [FiniteMoment.fourthMoment_eq_sum,ht]

/-- A cubic moment-three coordinate model at a sufficiently large
actual even width supplies a native Bell form of the original library. -/
theorem eventually_cubic_moment_three_forces_nativeBell
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (he : HasExactUnaryCharacters G) (hH : FramedCyclic G) (a : ℂ) (ha : IsPrimitiveRoot a 3)
    (hp : ¬ SatisfiesProductCondition G) (hno : homogeneousRaySet G = ∅) (cutoff : ℕ) :
    ∀ᶠ n in atTop, ∀ (hn : Even n) [Fintype (widthGroup G n)] (i : Fin 3)
      (M : ActualCubicMoment G hf hm he hH a ha cutoff n i),
      FiniteMoment.fourthMoment (fun g => (M.action g).val) = 3 → Nonempty (NativeBellForm G) := by
  let κ := Real.log 2 / 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ₀ : 0 < κ := by dsimp [κ]; linarith
  have hκ : κ < Real.log 2 := by dsimp [κ]; linarith
  let τ := cubicGaugeTypes G hf hm hH a ha
  letI (i : Fin 3) : IsIrreducible (τ i) := chargeType_irreducible _ _ _ _ _ _
  filter_upwards [native_multiplicity_dichotomy G hf hp hm he κ hκ₀ hκ τ,
    eventually_bulk_eq_top G hf hm he hno κ hκ] with n hD hB
  intro hn _ i M hM
  have hAllowed := chargeType_allowed_even G hf hm hH (chargeRoot a ha i) (chargeRoot_cube a ha i) hn
  obtain ⟨ξ,hU | ⟨C,_⟩⟩ := hD i hAllowed (1:ℂ) one_ne_zero
  · let S := physicalSlice G hf hm he κ (τ i) n (1:ℂ)
    let A := nativeSliceRepresentation S
    let e := (fullBulkMultiplicityEquiv G hf hm he κ (τ i) n hB).trans
      (multiplicityCoordinateEquiv G hf hm he κ (τ i) n one_ne_zero).symm
    let e' : Representation.Equiv (MultiplicityBellForms.representation A)
        (MultiplicityBellForms.representation M.action) := e.symm.trans M.equivariance
    have hCard : Fintype.card (SliceIndex S) = M.degree := by
      have h := e'.toLinearEquiv.finrank_eq
      simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using h
    have h₂ := fourthMoment_of_unitarySpan A (by rw [hCard]; have := M.above; omega) hU
    have hEq := fourthMoment_eq_of_ordinary_equiv A M.action e'
    rw [h₂,hM] at hEq
    norm_num at hEq
  · exact ⟨C⟩

end
end AdditiveDichotomyRebuild.NativeCyclicActualGauge
