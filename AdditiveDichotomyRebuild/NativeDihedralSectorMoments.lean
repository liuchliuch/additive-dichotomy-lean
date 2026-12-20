import AdditiveDichotomyRebuild.NativeDihedralSectorCoordinates
import AdditiveDichotomyRebuild.NativeBulkMultiplicityRigidity
import AdditiveDichotomyRebuild.NativeFullCommutantMultiplicity

/-! The actual physical dihedral multiplicity representations have
the fourth moments of their canonical native invariant slices. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly NativeFusionVisibility
open NativeMultiplicityMoments NativeIrreducibleSliceCoordinates
open NativeMultiplicitySliceRealization NativeBulkMultiplicityRigidity
open NativeFullCommutantMultiplicity
open FiniteCharacterAsymptotics Representation FiniteTowerPreparation Filter
open scoped MonoidAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Coordinates, dimension, and fourth moment of the original
representation, with actual equivariance and the finite form image in
the moment-three case. -/
def SectorFourthMoments {P M : Type} [Group P] [Fintype P]
    [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ P M) : Prop :=
  ∃ d : ℕ, 3 ≤ d ∧ ∃ A : P →* Matrix.unitaryGroup (Fin d) ℂ,
    Nonempty (Representation.Equiv ρ (MultiplicityBellForms.representation A)) ∧
    (FiniteMoment.fourthMoment (fun a => (A a).val) = 2 ∨
      (FiniteMoment.fourthMoment (fun a => (A a).val) = 3 ∧ NormalizedFiniteFormImage A))

theorem SectorFourthMoments.ofEquiv {P M N : Type} [Group P] [Fintype P]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {ρ : Representation ℂ P M} {σ : Representation ℂ P N}
    (e : Representation.Equiv ρ σ) (h : SectorFourthMoments σ) :
    SectorFourthMoments ρ := by
  obtain ⟨d, hd, A, ⟨c⟩, hA⟩ := h
  exact ⟨d, hd, A, ⟨e.trans c⟩, hA⟩

/-- Pullback along the surjective projective dihedral quotient is irreducible. -/
theorem dihedralGaugeType_irreducible {L : Subgroup U2}
    (q : projectiveImage L ≃* D3Perm) (i : Fin 3) : (dihedralGaugeType q i).IsIrreducible := by
  have hq : Function.Surjective (dihedralGaugeMap q) :=
    q.surjective.comp (projectiveMap L).rangeRestrict_surjective
  let : Nontrivial (dihedralType i).V :=
    IsSimpleModule.nontrivial ℂ[D3Perm] (dihedralType i).ρ.asModule
  refine ⟨fun S => ?_⟩
  let T : Subrepresentation (dihedralType i).ρ :=
    ⟨S.toSubmodule, fun a _ hv => by
      obtain ⟨b, rfl⟩ := hq a
      exact S.apply_mem_toSubmodule b hv⟩
  rcases eq_bot_or_eq_top T with ht | ht
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg (fun X : Subrepresentation (dihedralType i).ρ => X.toSubmodule) ht))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg (fun X : Subrepresentation (dihedralType i).ρ => X.toSubmodule) ht))

private theorem dihedralGaugeType_allowed_even {L : Subgroup U2}
    (q : projectiveImage L ≃* D3Perm) (hdet : ∀ a : L, (matrix a.val).det = 1)
    (i : Fin 3) {n : ℕ} (hn : Even n) : AllowedAt (dihedralGaugeType q i) n := by
  intro a ha
  have h : (projectiveMap L).rangeRestrict a = 1 := Subtype.ext ha
  have hq : dihedralGaugeMap q a = 1 := by
    change q ((projectiveMap L).rangeRestrict a) = 1
    rw [h, map_one]
  change (dihedralType i).ρ (dihedralGaugeMap q a) = _
  rw [hq, map_one, scalar_coefficient_even_pow hdet ha hn, one_smul]
  rfl

section Prepared

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)

private abbrev preparedGaugeType (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) :=
  nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf) (preparedNonmonomial G hm)
    (preparedLibrary_hasExactUnaryCharacters G) e

/-- All three original sectors at every sufficiently large even width
have the proved fourth moment on their actual multiplicity actions. -/
theorem eventually_nativeDihedralSectorMoments
    (hp : ¬ SatisfiesProductCondition G) (hr : HomogeneousRayReflection.homogeneousRaySet G = ∅)
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) :
    ∀ᶠ n in atTop,
      letI : Finite (widthGroup (preparedLibrary G) n) := prepared_widthGroup_finite G hf n
      letI : Fintype (widthGroup (preparedLibrary G) n) := Fintype.ofFinite _
      Even n → ∀ i, SectorFourthMoments (multiplicityAction
        (commutingAction (physicalWidthAction (preparedLibrary G) n)
          (physicalWidthAction_commutes (preparedLibrary G) (preparedFinite G hf)
            (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) n))
        (preparedGaugeType G hf hm e i)) := by
  let G' := preparedLibrary G
  let hf' := preparedFinite G hf
  let hm' := preparedNonmonomial G hm
  let he' := preparedLibrary_hasExactUnaryCharacters G
  let τ := preparedGaugeType G hf hm e
  let (i : Fin 3) : (τ i).IsIrreducible :=
    dihedralGaugeType_irreducible (nativeDihedralProjectiveEquiv G' hf' hm' he' e) i
  let κ := Real.log 2 / 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκpos : 0 < κ := by dsimp [κ]; linarith
  have hκ : κ < Real.log 2 := by dsimp [κ]; linarith
  have hr' : HomogeneousRayReflection.homogeneousRaySet G' = ∅ :=
    (homogeneousRaySet_preparedLibrary G).trans hr
  filter_upwards [prepared_multiplicity_moments G hf hp hm κ hκpos hκ τ,
    eventually_bulk_eq_top G' hf' hm' he' hr' κ hκ] with n hn hB
  let : Finite (widthGroup G' n) := prepared_widthGroup_finite G hf n
  let : Fintype (widthGroup G' n) := Fintype.ofFinite _
  intro hEven i
  let : Nontrivial (dihedralType i).V :=
    IsSimpleModule.nontrivial ℂ[D3Perm] (dihedralType i).ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : (dihedralType i).V)
  have ha : AllowedAt (τ i) n := dihedralGaugeType_allowed_even
    (nativeDihedralProjectiveEquiv G' hf' hm' he' e) (fun a => a.property.1) i hEven
  obtain ⟨hd, hM⟩ := hn i ha v hv
  let S := physicalSlice G' hf' hm' he' κ (τ i) n v
  let A := nativeSliceRepresentation S
  have hdim : 3 ≤ Module.finrank ℂ S.toSubmodule := by
    simpa only [SliceIndex, Fintype.card_fin] using hd
  exact ⟨Module.finrank ℂ S.toSubmodule, hdim, A,
    ⟨(fullBulkMultiplicityEquiv G' hf' hm' he' κ (τ i) n hB).trans
      (multiplicityCoordinateEquiv G' hf' hm' he' κ (τ i) n hv).symm⟩, hM⟩

/-- For two literal ordered blocks the ambient multiplicity inherits
the same proved fourth moment at the doubled physical width. -/
theorem eventually_nativeDihedralPairedSectorMoments
    (hp : ¬ SatisfiesProductCondition G) (hr : HomogeneousRayReflection.homogeneousRaySet G = ∅)
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm) :
    ∃ N : ℕ, ∀ k ≥ N,
      letI : Finite (widthGroup (preparedLibrary G) (k + k)) :=
        prepared_widthGroup_finite G hf (k + k)
      letI : Fintype (widthGroup (preparedLibrary G) (k + k)) := Fintype.ofFinite _
      ∀ i : Fin 3,
        let R := FiniteCharacterMultiplicity.physicalRepresentation
          (characterLift (preparedLibrary G) (preparedFinite G hf) (preparedNonmonomial G hm)) k
        SectorFourthMoments (M := IntertwiningMap (preparedGaugeType G hf hm e i) (R.tprod R))
          (multiplicityAction
            (commutingAction (physicalWidthActionTensor (preparedLibrary G) k)
              (physicalWidthActionTensor_commutes (preparedLibrary G) (preparedFinite G hf)
                (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) k))
            (preparedGaugeType G hf hm e i)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_nativeDihedralSectorMoments G hf hm hp hr e)
  refine ⟨N, fun k hk i => ?_⟩
  let : Finite (widthGroup (preparedLibrary G) (k + k)) :=
    prepared_widthGroup_finite G hf (k + k)
  let : Fintype (widthGroup (preparedLibrary G) (k + k)) := Fintype.ofFinite _
  exact (hN (k + k) (by omega) ⟨k, rfl⟩ i).ofEquiv
    (pairedMultiplicityEquiv (preparedLibrary G) (preparedFinite G hf)
      (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G)
      (preparedGaugeType G hf hm e i) k)

end Prepared

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
