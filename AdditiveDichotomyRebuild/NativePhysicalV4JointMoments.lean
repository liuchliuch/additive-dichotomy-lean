import AdditiveDichotomyRebuild.NativePhysicalV4OddMoments
import AdditiveDichotomyRebuild.NativeInvariantCoordinateMatrices

/-! Second-moment compression on the literal simultaneous physical sector. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeExtraspecialOperatorBasis
open NativePauliEvenToUnary NativeBellCharacterBridge NativeBellMultiplicityAdapter
open NativeFiniteLiftSecondBulkSpan NativeFiniteUnaryLift TensorSquareReduction
open NativeBulkCoordinates NativeInvariantCoordinateMatrices
open NativeIrreducibleCoordinateTransport NativeIrreducibleSliceCoordinates CanonicalNativeBulk
open DesignCommutantGenerators NativeMultiplicityMoments MultiplicitySliceCompression
open HomogeneousRayReflection Filter Representation
open scoped Matrix

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

local instance euclideanInner (i : Type*) [Fintype i] :
    InnerProductSpace ℂ (EuclideanSpace ℂ i) := PiLp.innerProductSpace (fun _ : i => ℂ)

/-- The invariant carrier in the original Euclidean tensor coordinates. -/
def jointSubrepresentation (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (n : ℕ) (a b : Bit) : Subrepresentation (physicalRepresentation G n) where
  toSubmodule := jointSector n a b
  apply_mem_toSubmodule g x hx :=
    (jointRestriction a b g.val.val
      (widthGroup_le_globallyCommutingUnits G hG n g.property) ⟨x,hx⟩).property

variable {n : ℕ} {a b : Bit} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The original joint-sector action in orthonormal coordinates. -/
def jointSectorUnitary (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (B : OrthonormalBasis ι ℂ (jointSector n a b)) :
    widthGroup G n →* Matrix.unitaryGroup ι ℂ :=
  coordinateRepresentation (jointSubrepresentation G hG n a b).toRepresentation
    (subrepresentation_unitary (physicalRepresentation G n) (physicalRepresentation_isUnitary G n)
      (jointSubrepresentation G hG n a b)) B

/-- Its actual matrix units are those defining jointProjectiveWidthGroup;
there is no auxiliary representation on a set of equal cardinality. -/
theorem jointSectorUnitary_matrixUnits (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) (B : OrthonormalBasis ι ℂ (jointSector n a b)) :
    matrixUnits (jointSectorUnitary G hG B) = jointWidthRepresentation G hG B.toBasis := by
  ext g : 1
  apply Units.ext
  change LinearMap.toMatrix B.toBasis B.toBasis
      (jointRestriction a b g.val.val (widthGroup_le_globallyCommutingUnits G hG n g.property)) =
    (Matrix.toLinAlgEquiv B.toBasis).symm
      (jointRestriction a b g.val.val (widthGroup_le_globallyCommutingUnits G hG n g.property))
  rfl

theorem jointSectorMatrix_intertwines (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (B : OrthonormalBasis ι ℂ (jointSector n a b)) (g : widthGroup G n) :
    (widthUnitaryRepresentation G n g).val * subspaceMatrix (jointSector n a b) B =
      subspaceMatrix (jointSector n a b) B * (jointSectorUnitary G hG B g).val := by
  have he := subspaceMatrix_intertwines (physicalRepresentation G n)
    (physicalRepresentation_isUnitary G n) (jointSubrepresentation G hG n a b) B g
  rw [physicalRepresentation_matrix] at he
  exact he

/-- The four physical axes are scalar on the actual joint projector.
For Y the sign includes the physical phase of XZ. -/
theorem globalPauli_mul_jointProjector_scalar (hn : Even n) (a b : Bit) (t : Fin 4) :
    ∃ c : ℂ, globalPauli n t * jointProjector a b = c • jointProjector a b := by
  fin_cases t
  · exact ⟨1,by simp⟩
  · exact ⟨sectorSign a,globalX_mul_jointProjector a b⟩
  · let p : ℂ := (-Complex.I)^n
    have hp : p ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
    have he : p • (globalY n * jointProjector a b) =
        (sectorSign b * sectorSign a) • jointProjector a b := by
      rw [← smul_mul_assoc,show p • globalY n = globalX n * globalZ n from
        (globalX_mul_globalZ n).symm,Matrix.mul_assoc,globalZ_mul_jointProjector hn,
        mul_smul_comm,globalX_mul_jointProjector,smul_smul]
    refine ⟨p⁻¹ * (sectorSign b * sectorSign a),?_⟩
    calc
      globalY n * jointProjector a b = p⁻¹ • (p • (globalY n * jointProjector a b)) := by
        rw [smul_smul,inv_mul_cancel₀ hp,one_smul]
      _ = _ := by rw [he,smul_smul]
  · exact ⟨sectorSign b,globalZ_mul_jointProjector hn a b⟩

theorem compress_joint_of_mul_projector (hn : Even n)
    (B : OrthonormalBasis ι ℂ (jointSector n a b)) (A : QubitMatrix n) (c : ℂ)
    (hA : A * jointProjector a b = c • jointProjector a b) :
    compress (subspaceMatrix (jointSector n a b) B) A = c • 1 := by
  let S := jointSector n a b
  let J := subspaceMatrix S B
  let C := (EuclideanSpace.basisFun (Bits n) ℂ).toBasis
  have hlin : (asOperator A).toLinearMap.comp S.subtype =
      S.subtype.comp (c • LinearMap.id) := by
    ext v : 1
    change asOperator A v.val = c • v.val
    calc
      asOperator A v.val = asOperator A (asOperator (jointProjector a b) v.val) := by
        rw [jointProjector_fixes_sector hn v]
      _ = asOperator (A * jointProjector a b) v.val := (asOperator_mul_apply _ _ _).symm
      _ = c • v.val := by
        rw [hA,asOperator_smul_apply,jointProjector_fixes_sector hn v]
  have hM := congrArg (LinearMap.toMatrix B.toBasis C) hlin
  rw [LinearMap.toMatrix_comp B.toBasis C C,
    LinearMap.toMatrix_comp B.toBasis B.toBasis C,map_smul,LinearMap.toMatrix_id] at hM
  have hc : LinearMap.toMatrix C C (asOperator A).toLinearMap = A :=
    Matrix.toEuclideanLin.symm_apply_apply _
  rw [hc] at hM
  change A * J = J * (c • (1 : Mat ι)) at hM
  change J.conjTranspose * A * J = _
  rw [Matrix.mul_assoc,hM,← Matrix.mul_assoc,subspaceMatrix_isometry,Matrix.one_mul]

/-- Every lifted unary source term compresses to a scalar on the actual
simultaneous eigenspace at even physical width. -/
theorem joint_liftPower_scalar (G : GateLibrary) (hA : PhysicalV4AxisCover G)
    (hn : Even n) (B : OrthonormalBasis ι ℂ (jointSector n a b)) (u : lift G) :
    ∃ c : ℂ, compress (subspaceMatrix (jointSector n a b) B) (liftPower G n u) = c • 1 := by
  obtain ⟨t,c,hc⟩ := liftPower_scalar_globalPauli G hA n u
  obtain ⟨d,hd⟩ := globalPauli_mul_jointProjector_scalar hn a b t
  refine ⟨c*d,?_⟩
  rw [hc,map_smul,compress_joint_of_mul_projector hn B _ _ hd,smul_smul]

/-- With no native Bell form the actual simultaneous sector has fourth
moment two and is irreducible in its true original representation. -/
theorem eventually_jointSector_moment_two_noBell (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅) (hG : libraryCommutesWithGlobals G)
    (hA : PhysicalV4AxisCover G) (hb : ¬ Nonempty (NativeBellForm G)) :
    ∀ᶠ n in atTop, Even n → ∀ [Fintype (widthGroup G n)] (a b : Bit)
      (ι : Type) [Fintype ι] [DecidableEq ι]
      (B : OrthonormalBasis ι ℂ (jointSector n a b)), 2 ≤ Fintype.card ι →
      (FiniteMoment.fourthMoment (fun g => (jointSectorUnitary G hG B g).val) = 2 ∧
        IsIrreducible (FiniteMomentCommutant.matrixRepresentation
          (jointWidthRepresentation G hG B.toBasis))) := by
  filter_upwards [eventually_full_pairCommutant_eq_lift_source G hf hp hm hexact hno] with n hSpan
  intro hn _ a b ι _ _ B hd
  let σ := jointSectorUnitary G hG B
  let J := subspaceMatrix (jointSector n a b) B
  have hC : pairCommutant (fun g => (σ g).val) = unitarySpan :=
    pairCommutant_eq_unitarySpan_of_emptyBell (widthUnitaryRepresentation G n) σ J
      (subspaceMatrix_isometry _ _) (jointSectorMatrix_intertwines G hG B)
      (liftPower G n) (fun C : NativeBellForm G => bellVector C n) hb hSpan.le
      (joint_liftPower_scalar G hA hn B)
  have hM := fourthMoment_of_unitarySpan σ hd hC
  refine ⟨hM,?_⟩
  rw [← jointSectorUnitary_matrixUnits G hG B]
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  apply SmallMomentIrreducibility.isIrreducible_of_fourthMoment_lt_four
    (matrixUnits (jointSectorUnitary G hG B)) (matrixUnits_isUnitary _)
  change FiniteMoment.fourthMoment (fun g => (σ g).val) < 4
  rw [hM]
  norm_num

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
