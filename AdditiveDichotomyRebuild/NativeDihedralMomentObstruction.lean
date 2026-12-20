import AdditiveDichotomyRebuild.NativeDihedralSectorMoments
import AdditiveDichotomyRebuild.NativeDihedralSectorClassification

/-! The original prepared dihedral obstruction with the classification
step stated on the actual finite fourth-moment representations. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly NativeFusionVisibility NativeWeilFusionCapacity
open NativeBulkMultiplicityRigidity FiniteTowerPreparation Representation
open Filter
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)
variable {F : Type} [Field F]

private abbrev preparedLocalSector (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    (n : ℕ) (i : Fin 3) :=
  multiplicityAction (commutingAction (physicalWidthAction (preparedLibrary G) n)
    (physicalWidthAction_commutes (preparedLibrary G) (preparedFinite G hf)
      (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) n))
    (nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf) (preparedNonmonomial G hm)
      (preparedLibrary_hasExactUnaryCharacters G) e i)

private abbrev preparedAmbientMultiplicity
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) (k : ℕ) :=
  let R := FiniteCharacterMultiplicity.physicalRepresentation
    (characterLift (preparedLibrary G) (preparedFinite G hf) (preparedNonmonomial G hm)) k
  IntertwiningMap
    (nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf) (preparedNonmonomial G hm)
      (preparedLibrary_hasExactUnaryCharacters G) e 0) (R.tprod R)

private abbrev preparedAmbientSector (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    (k : ℕ) : Representation ℂ (widthGroup (preparedLibrary G) (k + k))
      (preparedAmbientMultiplicity G hf hm e k) :=
  multiplicityAction (commutingAction (physicalWidthActionTensor (preparedLibrary G) k)
    (physicalWidthActionTensor_commutes (preparedLibrary G) (preparedFinite G hf)
      (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) k))
    (nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf) (preparedNonmonomial G hm)
      (preparedLibrary_hasExactUnaryCharacters G) e 0)

/-- The external finite classification is used only on the literal
dihedral sectors satisfying the finite fourth-moment conditions.
The finite prime set is uniform over the original prepared tower. -/
structure PreparedDihedralMomentClassification (F : Type) [Field F]
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) (primes : Finset ℕ)
    (bound : ℝ) (cutoff : ℕ) : Prop where
  localAlternatives : ∀ n ≥ cutoff, n % 6 = 4 →
    letI : Finite (widthGroup (preparedLibrary G) n) := prepared_widthGroup_finite G hf n
    letI : Fintype (widthGroup (preparedLibrary G) n) := Fintype.ofFinite _
    ∀ i, SectorFourthMoments (M := (Rep.of (preparedLocalSector G hf hm e n i)).V)
      (preparedLocalSector G hf hm e n i) →
      DihedralSectorAlternatives F (NativeWeilFusionCapacity.projectivize (preparedLocalSector G hf hm e n i)) primes bound
        (Module.finrank ℂ (Rep.of (preparedLocalSector G hf hm e n i)).V : ℝ)
  ambientAlternative : ∀ k ≥ cutoff, k % 6 = 4 →
    letI : Finite (widthGroup (preparedLibrary G) (k + k)) :=
      prepared_widthGroup_finite G hf (k + k)
    letI : Fintype (widthGroup (preparedLibrary G) (k + k)) := Fintype.ofFinite _
    SectorFourthMoments (P := widthGroup (preparedLibrary G) (k + k))
      (M := preparedAmbientMultiplicity G hf hm e k)
      (preparedAmbientSector G hf hm e k) →
      DihedralSectorAlternatives F (NativeWeilFusionCapacity.projectivize (M := preparedAmbientMultiplicity G hf hm e k)
        (preparedAmbientSector G hf hm e k)) primes bound
        (Module.finrank ℂ (preparedAmbientMultiplicity G hf hm e k) : ℝ)

/-- On the original residual tower the prepared dihedral symmetry
contradicts finite fourth-moment classification and the uniform prime
bound. The moments, ranks, and two-block fusion are derived. -/
theorem no_prepared_dihedral_of_moment_classification [Finite F] [CharP F 2]
    (hp : ¬ SatisfiesProductCondition G) (hr : HomogeneousRayReflection.homogeneousRaySet G = ∅)
    (hF : Nat.card F = 4)
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) (primes : Finset ℕ)
    (hprimes : ∀ p ∈ primes, p.Prime) (bound : ℝ) (cutoff : ℕ)
    (hc : PreparedDihedralMomentClassification G hf hm F e primes bound cutoff) : False := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_nativeDihedralSectorMoments G hf hm hp hr e)
  obtain ⟨T, hT⟩ := eventually_nativeDihedralPairedSectorMoments G hf hm hp hr e
  apply no_native_dihedral_classified_alternatives (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) hF e
    (prepared_widthGroup_finite G hf) primes hprimes bound (max cutoff (max N T))
  intro k hk hk6
  have hk₀ : cutoff ≤ k := by omega
  have hkN : N ≤ k := by omega
  have hkT : T ≤ k := by omega
  have hkEven : Even k := ⟨k / 2, by omega⟩
  exact ⟨fun i => hc.localAlternatives k hk₀ hk6 i (hN k hkN hkEven i),
    hc.ambientAlternative k hk₀ hk6 (hT k hkT 0)⟩


/-- The projective unary group at the prepared tower is the original
projective unary symmetry group. -/
def preparedDihedralEquiv (e : UnarySymmetryGroups.H G ≃* D3Perm) :
    UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm :=
  (MulEquiv.subgroupCongr ((K_eq_H_preparedLibrary G).trans (H_preparedLibrary G))).trans e

/-- Form of the obstruction stated directly on the original library
and its unary symmetry group. -/
theorem no_native_dihedral_of_moment_classification [Finite F] [CharP F 2]
    (hp : ¬ SatisfiesProductCondition G) (hr : HomogeneousRayReflection.homogeneousRaySet G = ∅)
    (hF : Nat.card F = 4) (e : UnarySymmetryGroups.H G ≃* D3Perm)
    (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) (bound : ℝ) (cutoff : ℕ)
    (hc : PreparedDihedralMomentClassification G hf hm F (preparedDihedralEquiv G e)
      primes bound cutoff) : False :=
  no_prepared_dihedral_of_moment_classification G hf hm hp hr hF
    (preparedDihedralEquiv G e) primes hprimes bound cutoff hc

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
