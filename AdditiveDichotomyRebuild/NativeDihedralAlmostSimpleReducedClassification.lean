import AdditiveDichotomyRebuild.NativeDihedralAlmostSimpleFamilyExclusions

/-! Reduce the original dihedral classification input to the actual
fourth-moment sectors outside the proved CFSG families. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly NativeBulkMultiplicityRigidity FiniteTowerPreparation
open FiniteCharacterMultiplicity Representation
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)

private abbrev gaugeType (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) (i : Fin 3) :=
  nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf) (preparedNonmonomial G hm)
    (preparedLibrary_hasExactUnaryCharacters G) e i

/-- The D3 classification hypotheses after exclusion of the Suzuki,
sporadic and Tits families of projective socles. -/
structure PreparedDihedralRemainingClassification (F : Type) [Field F]
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) (bound : ℝ) (cutoff : ℕ) : Prop where
  localAlternatives : ∀ n ≥ cutoff, n % 6 = 4 →
    letI : Finite (widthGroup (preparedLibrary G) n) := prepared_widthGroup_finite G hf n
    letI : Fintype (widthGroup (preparedLibrary G) n) := Fintype.ofFinite _
    ∀ i : Fin 3,
      AlmostSimpleSectorOutsideSuzukiSporadicTits
        (preparedDihedralLocalAction G hf hm e n i) →
      DihedralSectorAlternatives F
        (NativeWeilFusionCapacity.projectivize (preparedDihedralLocalAction G hf hm e n i)) ∅ bound
        (Module.finrank ℂ (multiplicitySpace (gaugeType G hf hm e i) n) : ℝ)
  ambientAlternative : ∀ k ≥ cutoff, k % 6 = 4 →
    letI : Finite (widthGroup (preparedLibrary G) (k + k)) := prepared_widthGroup_finite G hf (k + k)
    letI : Fintype (widthGroup (preparedLibrary G) (k + k)) := Fintype.ofFinite _
    AlmostSimpleSectorOutsideSuzukiSporadicTits (Γ := widthGroup (preparedLibrary G) (k + k))
      (M := dihedralPairedCarrier G hf hm e k 0) (preparedDihedralPairedAction G hf hm e k 0) →
    DihedralSectorAlternatives F
      (NativeWeilFusionCapacity.projectivize
       (M := dihedralPairedCarrier G hf hm e k 0) (preparedDihedralPairedAction G hf hm e k 0)) ∅ bound
      (Module.finrank ℂ (dihedralPairedCarrier G hf hm e k 0) : ℝ)

/-- Use the actual family exclusions to narrow the residual finite
classification needed in the original no-D3 theorem. -/
theorem no_native_dihedral_of_remaining_classification {F : Type} [Field F] [Finite F] [CharP F 2]
    (hp : ¬ SatisfiesProductCondition G)
    (hr : HomogeneousRayReflection.homogeneousRaySet G = ∅)
    (hF : Nat.card F = 4) (e : UnarySymmetryGroups.H G ≃* D3Perm) (bound : ℝ) (cutoff : ℕ)
    (hc : PreparedDihedralRemainingClassification G hf hm F (preparedDihedralEquiv G e)
      bound cutoff) : False := by
  apply no_native_dihedral_of_almostSimple_classification G hf hm hp hr hF e bound
    (max cutoff dihedralFiniteFamilyWidthCutoff)
  constructor
  · intro n hn hmod
    let : Finite (widthGroup (preparedLibrary G) n) := prepared_widthGroup_finite G hf n
    let : Fintype (widthGroup (preparedLibrary G) n) := Fintype.ofFinite _
    intro i hM
    exact hc.localAlternatives n ((le_max_left _ _).trans hn) hmod i
      (preparedDihedralLocal_outside_suzuki_sporadic_tits G hf hm (preparedDihedralEquiv G e)
        ((le_max_right _ _).trans hn) (by omega) ⟨n / 2, by omega⟩ i hM)
  · intro k hk hmod
    let : Finite (widthGroup (preparedLibrary G) (k + k)) := prepared_widthGroup_finite G hf (k + k)
    let : Fintype (widthGroup (preparedLibrary G) (k + k)) := Fintype.ofFinite _
    intro hM
    exact hc.ambientAlternative k ((le_max_left _ _).trans hk) hmod
      (preparedDihedralPaired_outside_suzuki_sporadic_tits G hf hm (preparedDihedralEquiv G e)
        (((le_max_right _ _).trans hk).trans (Nat.le_add_right _ _)) (by omega) 0 hM)

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
