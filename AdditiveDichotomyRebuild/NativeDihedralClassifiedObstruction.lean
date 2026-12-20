import AdditiveDichotomyRebuild.NativeDihedralWidthAssembly
import AdditiveDichotomyRebuild.NativeDihedralFusionObstruction
import AdditiveDichotomyRebuild.SparseDensityLimits

/-! The terminal derived local lift and fusion combine at the same two
widths. The remaining classification data are actual sector-core
identifications, at the stated ranks. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open Representation NativeWeilFusionCapacity NativeFusionVisibility
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Both required widths can be good in the exact residue class of the
dihedral proof, beyond any prescribed threshold. -/
theorem exists_dihedral_simultaneous_width (B : Set ℕ)
    (hB : SparseWidthSeparation.HasNaturalDensityZero B) (R : ℕ) :
    ∃ r, R ≤ r ∧ r % 6 = 4 ∧ r ∉ B ∧ 2 * r ∉ B := by
  open SparseDensityLimits in
  have h1 := hasNaturalDensityZero_affine_preimage hB (by decide : 0 < (6 : ℕ)) 4
  have h2 := hasNaturalDensityZero_affine_preimage hB (by decide : 0 < (12 : ℕ)) 8
  obtain ⟨s, hsR, hs⟩ := SparseDensityLimits.exists_ge_not_mem_of_hasNaturalDensityZero
    (SparseDensityLimits.hasNaturalDensityZero_union h1 h2) R
  refine ⟨6 * s + 4, by omega, by omega, ?_, ?_⟩
  · exact fun h => hs (Or.inl h)
  · exact fun h => hs (Or.inr (show 12 * s + 8 ∈ B by convert h using 1; omega))

section Obstruction

variable {K L P T H U : Type} [Field K] [Finite K] [CharP K 2]
variable [Group L] [Finite L] [Group P] [Finite P] [Group T]
variable [AddCommGroup H] [Module ℂ H] [AddCommGroup U] [Module ℂ U]
variable {V : Fin 3 → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- Once the stated four actual sector classifications are available,
there can be no two consecutive disjoint copies of this width. -/
theorem dihedral_classified_widths_contradiction {r : ℕ} (hK : Nat.card K = 4)
    (hr : 8 ≤ r) (hr6 : r % 6 = 4) (ρ : Representation ℂ L H)
    (η : Representation ℂ P H) (hη : Function.Injective η)
    (hcomm : ∀ a l, Commute (η a) (ρ l)) (τ : ∀ i, Representation ℂ L (V i))
    (hτ : ListsConstituents ρ τ)
    (C : ∀ i, ClassifiedSector K (sectorProjection η hcomm (τ i)) (sectorRank r i))
    {Z : Subgroup L} {χ : Z →* ℂˣ} (hρ : HasCharacter Z χ ρ)
    (hcomplete : ContainsAll Z χ ρ)
    (η₂ : Representation ℂ T (H ⊗[ℂ] H))
    (hcomm₂ : ∀ a l, Commute (η₂ a) ((ρ.tprod ρ) l))
    (hblocks : ∀ (a b : P), ∃ u : T, η₂ u = TensorProduct.map (η a) (η b))
    (τ₂ : Representation ℂ L U) [τ₂.IsIrreducible]
    (g : τ₂.IntertwiningMap (ρ.tprod ρ)) (hg : g ≠ 0)
    (C₂ : ClassifiedSector K (sectorProjection η₂ hcomm₂ τ₂) (2 * r - 1)) :
    False := by
  obtain ⟨f, _, _, _, hnt⟩ := exists_dihedral_core_from_classified_width
    hK hr hr6 ρ η hη hcomm τ hτ C
  let σ : Representation ℂ (NativeCFSGUnitaryModularDegrees.StandardSU K r) H := η.comp f
  have hσ : ∀ a l, Commute (σ a) (ρ l) := fun a l => hcomm (f a) l
  let ψ := sectorProjection η₂ hcomm₂ τ₂
  let : C₂.core.Normal := C₂.normal
  let : Group.IsSolvable (ψ.range ⧸ C₂.core) := C₂.solvable
  apply dihedral_two_block_rank_obstruction_of_contains hK (by omega) hr6 hρ hcomplete σ hσ
    hnt g hg ψ.range C₂.core C₂.unitaryEquiv
  intro x
  obtain ⟨u, hu⟩ := hblocks (f x.1) (f x.2)
  refine ⟨u, ?_⟩
  unfold ψ sectorProjection projectivize
  apply congrArg (QuotientGroup.mk' _)
  apply Units.ext
  apply LinearMap.ext
  intro p
  apply Representation.IntertwiningMap.ext
  change (η₂ u).comp p.toLinearMap =
    (TensorProduct.map (η (f x.1)) (η (f x.2))).comp p.toLinearMap
  rw [hu]

end Obstruction

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
