import AdditiveDichotomyRebuild.NativePhysicalV4TwoBlockEmbedding
import AdditiveDichotomyRebuild.NativePauliTwoBlockOrthogonalInclusion

/-! Apply the generic two-block modular obstruction to the actual
projective product on the simultaneous physical sector. A physical wire
permutation transports the first-block inclusion to every ordered block. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace
open NativeExtraspecialOperatorBasis NativePauliTwoBlockPhysicalPlacement
open NativeFlowPlacementFamily NativePauliTwoBlockCoreInclusion NativePauliTwoBlockModuleBounds
open NativePauliTwoBlockOrthogonalEmbedding (StandardOmegaPlus)
open NativePauliTwoBlockOrthogonalInclusion (omega_plus_core_data)
open NativeFiniteTowerCliffordAssemblyLocalAlgebras (IsCoordinate)
open Representation

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

local instance physicalV4CorePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩


variable {k n : ℕ} {a b : Bit} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A physical wire permutation is an element of the actual projective
image on the joint sector, with its native action. -/
def jointWidthPermutation (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (B : Module.Basis ι ℂ (jointSector n a b)) (σ : Equiv.Perm (Fin n)) :
    jointProjectiveWidthGroup G hG B :=
  ⟨project (jointWidthRepresentation G hG B ⟨physicalPermutationHom n σ,
    physicalPermutation_mem_widthGroup G σ⟩),⟨_,rfl⟩⟩

theorem placedOddLogicalProjective_relabel (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (hk : Odd k) (p : Placement k n) (B : Module.Basis ι ℂ (jointSector n a b))
    (σ : Equiv.Perm (Fin n)) (u : ProjectiveMatrixGroup (parityLabels k 0)) :
    placedOddLogicalProjective hk (relabelPlacement σ p) B u =
      (jointWidthPermutation G hG B σ).val * placedOddLogicalProjective hk p B u *
        ((jointWidthPermutation G hG B σ).val)⁻¹ := by
  obtain ⟨U,rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup (ι := parityLabels k 0)) u
  change placedOddLogicalProjective hk (relabelPlacement σ p) B (project U) =
    _ * placedOddLogicalProjective hk p B (project U) * _
  rw [placedOddLogicalProjective_project,placedOddLogicalProjective_project,
    placedOddLogicalMat_unit_apply,placedOddLogicalMat_unit_apply]
  let w : globallyCommutingUnits n :=
    ⟨physicalPermutationHom n σ,physicalPermutation_commutesWithGlobals σ⟩
  let v : globallyCommutingUnits n :=
    ⟨placementUnitHom p (oddLogicalUnitHom hk U),
      (commutesWithGlobals_place_iff p _).mpr (oddLogicalLift_commutes hk U.val)⟩
  let v' : globallyCommutingUnits n :=
    ⟨placementUnitHom (relabelPlacement σ p) (oddLogicalUnitHom hk U),
      (commutesWithGlobals_place_iff (relabelPlacement σ p) _).mpr (oddLogicalLift_commutes hk U.val)⟩
  let R := project.comp (jointCommutingUnitRepresentation B)
  change R v' = R w * R v * (R w)⁻¹
  have he : v' = w*v*w⁻¹ := Subtype.ext (placementUnitHom_relabel σ p _)
  rw [he,map_mul,map_mul,map_inv]

theorem jointWidthTwoBlockEmbedding_swap (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (hk : Odd k) (B : Module.Basis ι ℂ (jointSector (k+k) a b))
    (u : oddLogicalProjectiveWidthGroup G hG k) :
    jointWidthTwoBlockEmbedding G hG hk B (1,u) =
      jointWidthPermutation G hG B (blockSwapPermutation k) *
        jointWidthTwoBlockEmbedding G hG hk B (u,1) *
        (jointWidthPermutation G hG B (blockSwapPermutation k))⁻¹ := by
  apply Subtype.ext
  change placedOddLogicalProjective hk (leftPlacement k) B 1 *
      placedOddLogicalProjective hk (rightPlacement k) B u.val =
    _ * (placedOddLogicalProjective hk (leftPlacement k) B u.val *
      placedOddLogicalProjective hk (rightPlacement k) B 1) * _
  rw [map_one,map_one,one_mul,mul_one,← relabelPlacement_blockSwap_left]
  exact placedOddLogicalProjective_relabel G hG hk (leftPlacement k) B (blockSwapPermutation k) u.val

section Intrinsic

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [CommGroup Q] [Fintype Q] [DecidableEq Q] [Nonempty ι]

abbrev oddBlockPauli (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (t : System Q (parityLabels k 0)) : Subgroup (oddLogicalProjectiveWidthGroup G hG k) :=
  (projectivePauli t).subgroupOf (oddLogicalProjectiveWidthGroup G hG k)

abbrev jointSectorPauli (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (B : Module.Basis ι ℂ (jointSector (k+k) a b)) (s : System P ι) :
    Subgroup (jointProjectiveWidthGroup G hG B) :=
  (projectivePauli s).subgroupOf (jointProjectiveWidthGroup G hG B)

variable (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
  (hk : Odd k) (B : Module.Basis ι ℂ (jointSector (k+k) a b)) (s : System P ι)
  (t : System Q (parityLabels k 0))

local notation "Block" => oddLogicalProjectiveWidthGroup G hG k
local notation "Joint" => jointProjectiveWidthGroup G hG B
local notation "BlockPauli" => oddBlockPauli G hG t
local notation "SectorPauli" => jointSectorPauli G hG B s

/-- Inclusion of the first block in the actual normal ambient Pauli
subgroup suffices for every physical placement. -/
theorem joint_coordinates_of_firstBlock_inclusion
    (ht : projectivePauli t ≤ Block) [Subgroup.Normal SectorPauli]
    (hleft : Subgroup.map ((jointWidthTwoBlockEmbedding G hG hk B).comp
      (MonoidHom.inl Block Block)) BlockPauli ≤ SectorPauli) :
    ∀ J : Finset (Fin (k+k)), J.card = k →
      IsCoordinate (jointIntrinsicBasis B s) (jointBlockSpace a b (J : Set (Fin (k+k)))) := by
  apply jointBlockCoordinates_of_projective_inclusions hk B s t
  intro p _ hu
  obtain ⟨u,hu,rfl⟩ := hu
  let v : Block := ⟨u,ht hu⟩
  let left := jointWidthTwoBlockEmbedding G hG hk B (v,1)
  have hL : left ∈ SectorPauli := hleft ⟨v,hu,rfl⟩
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (leftPlacement k) p
    (leftPlacement k).injective p.injective
  have hp : relabelPlacement σ (leftPlacement k) = p := Function.Embedding.ext hσ
  let w := jointWidthPermutation G hG B σ
  have hconj : w*left*w⁻¹ ∈ SectorPauli :=
    (inferInstance : Subgroup.Normal SectorPauli).conj_mem left hL w
  change w.val *
    (placedOddLogicalProjective hk (leftPlacement k) B u *
      placedOddLogicalProjective hk (rightPlacement k) B 1) * w.val⁻¹ ∈ projectivePauli s at hconj
  rw [map_one,mul_one,← placedOddLogicalProjective_relabel G hG hk (leftPlacement k) B σ u,
    hp] at hconj
  exact hconj

include hk

/-- The generic finite simple-core module argument discharges the
coordinate hypothesis on the actual two-axis physical sector. -/
theorem joint_coordinates_of_core_degrees
    {S X V : Type} [Group S] [Finite S] [IsSimpleGroup S]
    [AddCommGroup X] [Module (ZMod 2) X] [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [Finite Block]
    (ht : projectivePauli t ≤ Block) (T : Subgroup Block) [T.Normal] [Subgroup.Normal SectorPauli]
    (hA : IsPGroup 2 SectorPauli) (q : T →* S) (hq : Function.Surjective q)
    (hp : IsPGroup 2 q.ker) (hK : q.ker ≠ ⊥) (hc : Subgroup.center S = ⊥)
    (hker : q.ker = Subgroup.subgroupOf BlockPauli T)
    (labels : Multiplicative X ≃* BlockPauli) (ρ : Representation (ZMod 2) Block X)
    [IsIrreducible ρ] (hρker : ρ.ker = BlockPauli)
    (hρ : ∀ g x, (labels (Multiplicative.ofAdd (ρ g x))).val =
      g * (labels (Multiplicative.ofAdd x)).val * g⁻¹)
    (ambient : Representation (ZMod 2) (Joint ⧸ SectorPauli) V) (ha : Function.Injective ambient)
    {m : ℕ} (hm : 0 < m) (D : CoreDegreeBounds S m) (hd : Module.finrank (ZMod 2) V ≤ 2*m) :
    ∀ J : Finset (Fin (k+k)), J.card = k →
      IsCoordinate (jointIntrinsicBasis B s) (jointBlockSpace a b (J : Set (Fin (k+k)))) :=
  joint_coordinates_of_firstBlock_inclusion G hG hk B s t ht
    (blockPauli_le_of_core_degrees BlockPauli T SectorPauli hA q hq hp hK hc hker
      labels ρ hρker hρ (jointWidthTwoBlockEmbedding G hG hk B)
      (jointWidthTwoBlockEmbedding_injective G hG hk B)
      (jointWidthPermutation G hG B (blockSwapPermutation k))
      (jointWidthTwoBlockEmbedding_swap G hG hk B) ambient ha hm D hd).1


/-- The split orthogonal degree input is evaluated at the logical rank d.
The two actual native groups still act on physical widths d+1 and 2(d+1). -/
theorem joint_coordinates_of_omega_plus_core
    {d : ℕ} (hkd : k = d+1) (hd₀ : 16 ≤ d) (hdyadic : ∃ e : ℕ, d = 2^e)
    {X V : Type} [AddCommGroup X] [Module (ZMod 2) X] [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [Finite Block]
    (ht : projectivePauli t ≤ Block) (T : Subgroup Block) [T.Normal] [Subgroup.Normal SectorPauli]
    (hA : IsPGroup 2 SectorPauli) (q : T →* StandardOmegaPlus d) (hq : Function.Surjective q)
    (hp : IsPGroup 2 q.ker) (hK : q.ker ≠ ⊥) (hker : q.ker = Subgroup.subgroupOf BlockPauli T)
    (labels : Multiplicative X ≃* BlockPauli) (ρ : Representation (ZMod 2) Block X)
    [IsIrreducible ρ] (hρker : ρ.ker = BlockPauli)
    (hρ : ∀ g x, (labels (Multiplicative.ofAdd (ρ g x))).val =
      g * (labels (Multiplicative.ofAdd x)).val * g⁻¹)
    (ambient : Representation (ZMod 2) (Joint ⧸ SectorPauli) V) (ha : Function.Injective ambient)
    (hd : Module.finrank (ZMod 2) V ≤ 4*d) :
    ∀ J : Finset (Fin (k+k)), J.card = k →
      IsCoordinate (jointIntrinsicBasis B s) (jointBlockSpace a b (J : Set (Fin (k+k)))) := by
  subst k
  obtain ⟨hsimple,hcenter,D⟩ := omega_plus_core_data hd₀ hdyadic
  let : IsSimpleGroup (StandardOmegaPlus d) := hsimple
  have hd' : Module.finrank (ZMod 2) V ≤ 2*(2*d) := by omega
  exact joint_coordinates_of_core_degrees G hG hk B s t ht T hA q hq hp hK hcenter hker
    labels ρ hρker hρ ambient ha (by omega) D hd'

end Intrinsic
end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
