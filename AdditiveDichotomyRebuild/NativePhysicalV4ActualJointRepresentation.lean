import AdditiveDichotomyRebuild.NativePhysicalV4BlockCoordinates
import AdditiveDichotomyRebuild.NativePauliTwoBlockPhysicalPlacement

/-! The original native width group acts on the actual simultaneous
eigenspace. On odd physical widths its logical block is the existing
literal even-parity representation, with both global axes enforced. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower PauliSamplingCoordinates
open NativeParityTranspositionTrace NativePauliEvenToUnary
open NativeExtraspecialOperatorBasis NativePauliTwoBlockPhysicalPlacement NativeFlowPlacementFamily
open OneSitePauliAlgebra (pauliX pauliZ)
open scoped Matrix

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {k n : ℕ}

/-- The two literal unitary global symmetries of each library matrix. -/
def libraryCommutesWithGlobals (G : GateLibrary) : Prop :=
  ∀ g : Fin G.size, CommutesWithGlobals (G.matrix g)

def globallyCommutingUnits (n : ℕ) : Subgroup (AmbientGroup n) where
  carrier := {u | CommutesWithGlobals (u : QubitMatrix n)}
  one_mem' := CommutesWithGlobals.one n
  mul_mem' h₁ h₂ := h₁.mul h₂
  inv_mem' h := ⟨h.1.units_inv_left,h.2.units_inv_left⟩

theorem physicalPermutation_commutesWithGlobals (σ : Equiv.Perm (Fin n)) :
    CommutesWithGlobals (physicalPermutation σ) :=
  ⟨(NativeFrameTowerTransport.tensorPower_commutes_physicalPermutation pauliX σ).symm,
    (NativeFrameTowerTransport.tensorPower_commutes_physicalPermutation pauliZ σ).symm⟩

theorem widthGroup_le_globallyCommutingUnits (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) (n : ℕ) :
    widthGroup G n ≤ globallyCommutingUnits n := by
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨g,rfl⟩ | ⟨σ,rfl⟩)
  · exact (commutesWithGlobals_place_iff g.placement _).mpr (hG g.gate)
  · exact physicalPermutation_commutesWithGlobals σ

/-- Restriction of a matrix unit along the actual Hilbert sector and the
basis given there. Both inverse identities follow from literal restriction. -/
def jointCommutingUnitRepresentation {a b : Bit} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℂ (jointSector n a b)) : globallyCommutingUnits n →* MatUnit ι where
  toFun u :=
    { val := (Matrix.toLinAlgEquiv B).symm (jointRestriction a b u.val.val u.property)
      inv := (Matrix.toLinAlgEquiv B).symm
        (jointRestriction a b u.val.inv ((globallyCommutingUnits n).inv_mem u.property))
      val_inv := by
        rw [← map_mul,← jointRestriction_mul]
        have hu : u.val.val * u.val.inv = 1 := u.val.val_inv
        have he := congrArg (jointRestrictionLinear a b)
          (Subtype.ext hu : (⟨_,u.property.mul ((globallyCommutingUnits n).inv_mem u.property)⟩ :
            globalCommutingSpace n) = ⟨1,CommutesWithGlobals.one n⟩)
        change jointRestriction a b (u.val.val * u.val.inv)
          (u.property.mul ((globallyCommutingUnits n).inv_mem u.property)) =
          jointRestriction a b 1 (CommutesWithGlobals.one n) at he
        rw [he,jointRestriction_one,map_one]
      inv_val := by
        rw [← map_mul,← jointRestriction_mul]
        have hu : u.val.inv * u.val.val = 1 := u.val.inv_val
        have he := congrArg (jointRestrictionLinear a b)
          (Subtype.ext hu : (⟨_,((globallyCommutingUnits n).inv_mem u.property).mul u.property⟩ :
            globalCommutingSpace n) = ⟨1,CommutesWithGlobals.one n⟩)
        change jointRestriction a b (u.val.inv * u.val.val)
          (((globallyCommutingUnits n).inv_mem u.property).mul u.property) =
          jointRestriction a b 1 (CommutesWithGlobals.one n) at he
        rw [he,jointRestriction_one,map_one] }
  map_one' := by
    apply Units.ext
    change (Matrix.toLinAlgEquiv B).symm (jointRestriction a b 1 _) = 1
    rw [jointRestriction_one,map_one]
  map_mul' u v := by
    apply Units.ext
    change (Matrix.toLinAlgEquiv B).symm (jointRestriction a b (u.val.val*v.val.val) _) =
      (Matrix.toLinAlgEquiv B).symm (jointRestriction a b u.val.val _) *
        (Matrix.toLinAlgEquiv B).symm (jointRestriction a b v.val.val _)
    rw [jointRestriction_mul a b u.property v.property,map_mul]

def jointWidthRepresentation {a b : Bit} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (B : Module.Basis ι ℂ (jointSector n a b)) : widthGroup G n →* MatUnit ι :=
  (jointCommutingUnitRepresentation B).comp
    (Subgroup.inclusion (widthGroup_le_globallyCommutingUnits G hG n))

/-- The projective image of the literal width group action on the actual
joint sector, in the chosen coordinates on that sector. -/
def jointProjectiveWidthGroup {a b : Bit} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (B : Module.Basis ι ℂ (jointSector n a b)) :
    Subgroup (ProjectiveMatrixGroup ι) :=
  (project.comp (jointWidthRepresentation G hG B)).range

theorem widthGroup_preserves_evenParity (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) (n : ℕ) (u : widthGroup G n) :
    PreservesPhysicalParity (u.val : QubitMatrix n) :=
  (commutes_globalZ_iff_parity _).mp ((widthGroup_le_globallyCommutingUnits G hG n u.property).2)

abbrev oddLogicalProjectiveWidthGroup (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) (k : ℕ) : Subgroup (ProjectiveMatrixGroup (parityLabels k 0)) :=
  parityProjectiveWidthGroup G k 0 (widthGroup_preserves_evenParity G hG k)

/-- Logical units have a literal lift to the full odd physical block. -/
def oddLogicalUnitHom (hk : Odd k) : MatUnit (parityLabels k 0) →* AmbientGroup k where
  toFun u :=
    { val := oddLogicalLift hk u.val
      inv := oddLogicalLift hk u.inv
      val_inv := by rw [← oddLogicalLift_mul,u.val_inv,oddLogicalLift_one]
      inv_val := by rw [← oddLogicalLift_mul,u.inv_val,oddLogicalLift_one] }
  map_one' := Units.ext (oddLogicalLift_one hk)
  map_mul' u v := Units.ext (oddLogicalLift_mul hk u.val v.val)

theorem oddLogicalUnitHom_parityWidthRepresentation (hk : Odd k) (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) (u : widthGroup G k) :
    oddLogicalUnitHom hk
      (parityWidthRepresentation G k 0 (widthGroup_preserves_evenParity G hG k) u) = u.val :=
  Units.ext (oddLogicalLift_of_commutes hk (widthGroup_le_globallyCommutingUnits G hG k u.property))

theorem placedOddLogicalMat_unit_apply {a b : Bit} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hk : Odd k) (p : Placement k n) (B : Module.Basis ι ℂ (jointSector n a b))
    (u : MatUnit (parityLabels k 0)) :
    Units.map (placedOddLogicalMatAlgHom hk p B).toMonoidHom u =
      jointCommutingUnitRepresentation B
        ⟨placementUnitHom p (oddLogicalUnitHom hk u),
          (commutesWithGlobals_place_iff p _).mpr (oddLogicalLift_commutes hk u.val)⟩ :=
  Units.ext rfl

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
