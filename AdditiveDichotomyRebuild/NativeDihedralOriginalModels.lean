import AdditiveDichotomyRebuild.NativeDihedralNativeObstruction
import AdditiveDichotomyRebuild.NativeDihedralGaugeDescent

/-! The original exact dihedral branch needs only the ranks of the
classified normal sector cores, at the stated good widths. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction UnarySymmetryGroups
open NativeUnaryBootstrapAssembly FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open Representation NativeFusionVisibility

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)

/-- Identify the scalar quotient of the actual special-unitary lift
with the given literal dihedral projective group. -/
def nativeDihedralProjectiveEquiv (e : K G ≃* D3Perm) :
    projectiveImage (characterLift G hf hm) ≃* D3Perm :=
  (FiniteCharacterUnaryAdapter.projectiveImageEquivK G (NativeFiniteUnaryLift.lift G)
    (NativeFiniteUnaryLift.lift_projective_image_K he)).trans e

abbrev nativeDihedralGaugeType (e : K G ≃* D3Perm) (i : Fin 3) :
    Representation ℂ (characterLift G hf hm) (dihedralType i).V :=
  dihedralGaugeType (nativeDihedralProjectiveEquiv G hf hm he e) i

/-- The actual three multiplicity dimensions at every positive even
width of the original exact dihedral branch. -/
theorem nativeDihedralMultiplicityDegrees (e : K G ≃* D3Perm)
    {n : ℕ} (hn : 0 < n) (hnEven : Even n) :
    Module.finrank ℂ (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 0) n) =
      (2 ^ n + 2) / 6 ∧
    Module.finrank ℂ (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 1) n) =
      (2 ^ n + 2) / 6 ∧
    Module.finrank ℂ (multiplicitySpace (nativeDihedralGaugeType G hf hm he e 2) n) =
      (2 ^ n - 1) / 3 :=
  dihedral_multiplicity_degrees (nativeDihedralProjectiveEquiv G hf hm he e)
    (fun a => a.property.1) hn hnEven

variable {F : Type} [Field F] [Finite F] [CharP F 2]

/-- The only finite classification outputs used are actual normal
unitary core identifications at the three local sectors and the
trivial ambient sector. -/
structure NativeDihedralRankOutputs (F : Type) [Field F] (e : K G ≃* D3Perm) (k : ℕ) where
  localModels : ∀ i, ClassifiedSector F
    (sectorProjection (physicalWidthAction G k) (physicalWidthAction_commutes G hf hm he k)
      (nativeDihedralGaugeType G hf hm he e i)) (sectorRank k i)
  ambientTrivial : ClassifiedSector F
    (sectorProjection (physicalWidthActionTensor G k)
      (physicalWidthActionTensor_commutes G hf hm he k)
      (nativeDihedralGaugeType G hf hm he e 0)) (2 * k - 1)

/-- Dihedral exclusion on the original prepared finite width groups,
given the group part of the fourth-moment classification. The physical
actions, character completeness, and wire placements are derived. -/
theorem no_native_dihedral_rank_outputs (hF : Nat.card F = 4) (e : K G ≃* D3Perm)
    (hfinite : ∀ n, Finite (widthGroup G n))
    (B : Set ℕ) (hB : SparseWidthSeparation.HasNaturalDensityZero B) (cutoff : ℕ)
    (hout : ∀ k ≥ cutoff, k % 6 = 4 → k ∉ B → 2 * k ∉ B →
      Nonempty (NativeDihedralRankOutputs G hf hm he F e k)) :
    False := by
  apply no_native_dihedral_models_at_good_widths G hf hm he hF B hB cutoff
  intro k hk hk6 hkB hk2B
  obtain ⟨C⟩ := hout k hk hk6 hkB hk2B
  let q := nativeDihedralProjectiveEquiv G hf hm he e
  refine ⟨{
    finiteWidth := hfinite k
    localTypes := fun i => Rep.of (nativeDihedralGaugeType G hf hm he e i)
    localLists := lists_dihedral_gauge_types q (fun a => a.property.1) ⟨k / 2, by omega⟩
    localModels := C.localModels
    target := Rep.of (nativeDihedralGaugeType G hf hm he e 0)
    target_irreducible := isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
    target_character := ?_
    targetModel := C.ambientTrivial }⟩
  intro a
  change dihedralTrivial (dihedralGaugeMap q a.val) = (1 : ℂ) • 1
  rw [one_smul]
  rfl

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
