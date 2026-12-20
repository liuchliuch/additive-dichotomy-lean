import AdditiveDichotomyRebuild.NativeDihedralClassifiedObstruction
import AdditiveDichotomyRebuild.NativeDihedralPhysicalBlocks

/-! The original finite width groups and exact unary lift cannot have
the four stated D₃ sector-core identifications at large good widths. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction Representation
open NativeUnaryBootstrapAssembly FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open NativeFusionVisibility

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Finite K] [CharP K 2]
variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G) (he : HasExactUnaryCharacters G)

private abbrev gauge (k : ℕ) := physicalRepresentation (characterLift G hf hm) k

/-- Actual original sector data at a local width and its doubled width.
The finite physical width lift is provided by the source preparation. -/
structure ClassifiedNativeDihedralWidths (K : Type) [Field K] (k : ℕ) where
  finiteWidth : Finite (widthGroup G k)
  localTypes : Fin 3 → Rep ℂ (characterLift G hf hm)
  localLists : ListsConstituents (gauge G hf hm k) (fun i => (localTypes i).ρ)
  localModels : ∀ i, ClassifiedSector K
    (sectorProjection (physicalWidthAction G k) (physicalWidthAction_commutes G hf hm he k)
      (localTypes i).ρ) (sectorRank k i)
  target : Rep ℂ (characterLift G hf hm)
  target_irreducible : target.ρ.IsIrreducible
  target_character : HasCharacter (scalarKernel (characterLift G hf hm)) 1 target.ρ
  targetModel : ClassifiedSector K
    (sectorProjection (physicalWidthActionTensor G k)
      (physicalWidthActionTensor_commutes G hf hm he k) target.ρ) (2 * k - 1)

/-- All action, occurrence, and disjoint-block premises are supplied by
the actual physical construction. Only the listed group identifications
and gauge types are taken from the classification at good widths. -/
theorem no_native_dihedral_models_at_good_widths (hK : Nat.card K = 4)
    (B : Set ℕ) (hB : SparseWidthSeparation.HasNaturalDensityZero B) (cutoff : ℕ)
    (hmodels : ∀ k ≥ cutoff, k % 6 = 4 → k ∉ B → 2 * k ∉ B →
      Nonempty (ClassifiedNativeDihedralWidths G hf hm he K k)) :
    False := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_nativeDihedral_gauge G hf hm)
  obtain ⟨k, hk, hk6, hkB, hk2B⟩ := exists_dihedral_simultaneous_width B hB
    (max 8 (max N cutoff))
  have heven : Even k := ⟨k / 2, by omega⟩
  obtain ⟨hchar, hcomplete⟩ := hN k (by omega) heven
  obtain ⟨D⟩ := hmodels k (by omega) hk6 hkB hk2B
  let : Finite (widthGroup G k) := D.finiteWidth
  let : D.target.ρ.IsIrreducible := D.target_irreducible
  obtain ⟨f, hfnz⟩ := hcomplete D.target.ρ D.target_character
  have hct : ContainsAll (scalarKernel (characterLift G hf hm)) ((1 : _ →* ℂˣ) * 1)
      ((gauge G hf hm k).tprod (gauge G hf hm k)) :=
    containsAll_tprod D.target_character f hfnz hcomplete
  have ht : HasCharacter _ ((1 : scalarKernel (characterLift G hf hm) →* ℂˣ) * 1) D.target.ρ := by
    intro z
    simpa only [MonoidHom.mul_apply, MonoidHom.one_apply, mul_one] using D.target_character z
  obtain ⟨g, hg⟩ := hct D.target.ρ ht
  exact dihedral_classified_widths_contradiction hK (by omega) hk6 (gauge G hf hm k)
    (physicalWidthAction G k) (physicalWidthAction_injective G k)
    (physicalWidthAction_commutes G hf hm he k) (fun i => (D.localTypes i).ρ)
    D.localLists D.localModels hchar hcomplete (physicalWidthActionTensor G k)
    (physicalWidthActionTensor_commutes G hf hm he k) (physicalWidthActionTensor_contains G k)
    D.target.ρ g hg D.targetModel

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
