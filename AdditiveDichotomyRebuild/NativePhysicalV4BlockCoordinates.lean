import AdditiveDichotomyRebuild.NativePhysicalV4OddGauge
import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyPauliInclusion

/-! Actual projective inclusion of the placed odd-block Pauli subgroup
makes its physical commutant coordinate on the joint sector. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics PauliSamplingCoordinates NativeParityTranspositionTrace
open NativeExtraspecialOperatorBasis NativeTetrahedral
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeFiniteTowerCliffordAssemblyBlockIntersections
open NativeFiniteTowerCliffordAssemblyPauliInclusion
open MonomialCircuitEstimator TensorFrameReflection TensorMonomialReflection
open OneSitePauliAlgebra (pauliX pauliZ)
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

private theorem tensorPower_commute_place_reflect {k n : ℕ} (p : Placement k n)
    (U : UnaryMatrix) (hU : U ≠ 0) (A : QubitMatrix k)
    (h : Commute (tensorPower U n) (place p A)) : Commute (tensorPower U k) A := by
  classical
  have he := h.eq
  rw [tensorPower_placement_blocks p U,place_placement_blocks p A,
    ← reindex_mul,← reindex_mul,← blockMatrix_mul,← blockMatrix_mul] at he
  obtain ⟨b,c,hbc⟩ : ∃ b c, U b c ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hU (Matrix.ext hc)
  let e := placementBitsEquiv p
  let vb : OffWire p → Bit := fun _ => b
  let vc : OffWire p → Bit := fun _ => c
  have hB : @homogeneousMatrix (OffWire p)
      (Subtype.fintype (fun w => w ∉ Set.range p)) U vb vc ≠ 0 := by
    rw [homogeneousMatrix]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => hbc
  apply Matrix.ext
  intro y x
  have hxy := congrArg (fun M : QubitMatrix n => M (e.symm (y,vb)) (e.symm (x,vc))) he
  change _ = _ at hxy
  simp only [TensorMonomialReflection.reindex,e,Equiv.apply_symm_apply,blockMatrix,Matrix.mul_one,Matrix.one_mul] at hxy
  exact mul_right_cancel₀ hB hxy

theorem commutesWithGlobals_place_iff {k n : ℕ} (p : Placement k n) (A : QubitMatrix k) :
    CommutesWithGlobals (place p A) ↔ CommutesWithGlobals A := by
  have hX : pauliX ≠ 0 := by
    intro h
    have he := congrArg (fun M : UnaryMatrix => M (0 : Bit) (1 : Bit)) h
    norm_num [pauliX] at he
  have hZ : pauliZ ≠ 0 := by
    intro h
    have he := congrArg (fun M : UnaryMatrix => M (0 : Bit) (0 : Bit)) h
    norm_num [pauliZ] at he
  constructor
  · intro h
    exact ⟨(tensorPower_commute_place_reflect p pauliX hX A h.1.symm).symm,
      (tensorPower_commute_place_reflect p pauliZ hZ A h.2.symm).symm⟩
  · intro h
    exact ⟨(tensorPower_commute_place p pauliX h.1.symm).symm,
      (tensorPower_commute_place p pauliZ h.2.symm).symm⟩

variable {k n : ℕ}

private theorem placedOddLogical_commutes (hk : Odd k) (p : Placement k n)
    (A : Mat (parityLabels k 0)) : CommutesWithGlobals (place p (oddLogicalLift hk A)) :=
  (commutesWithGlobals_place_iff p _).mpr (oddLogicalLift_commutes hk A)

/-- Actual lifted logical matrix, placed on the given wires, then
restricted to the physical joint sector. -/
def placedOddLogicalRestriction (hk : Odd k) (p : Placement k n) (a b : Bit) :
    Mat (parityLabels k 0) →ₗ[ℂ] Module.End ℂ (jointSector n a b) :=
  (jointRestrictionLinear a b).comp
    (((placementLinear p).comp (oddLogicalLiftLinear hk)).codRestrict
      (globalCommutingSpace n) (placedOddLogical_commutes hk p))

@[simp] theorem placedOddLogicalRestriction_apply (hk : Odd k) (p : Placement k n) (a b : Bit)
    (A : Mat (parityLabels k 0)) :
    placedOddLogicalRestriction hk p a b A =
      jointRestriction a b (place p (oddLogicalLift hk A)) (placedOddLogical_commutes hk p A) := rfl

/-- The physical block algebra is exactly represented by the full logical
operator space. No operator-basis spanning hypothesis is needed. -/
theorem range_placedOddLogicalRestriction (hk : Odd k) (p : Placement k n) (a b : Bit) :
    LinearMap.range (placedOddLogicalRestriction hk p a b) =
      jointBlockSpace a b (Set.range p) := by
  apply le_antisymm
  · rintro _ ⟨A,rfl⟩
    refine ⟨⟨place p (oddLogicalLift hk A),placedOddLogical_commutes hk p A⟩,?_,rfl⟩
    change place p (oddLogicalLift hk A) ∈ localSpace (Set.range p)
    rw [localSpace_range_placement]
    exact ⟨oddLogicalLift hk A,rfl⟩
  · rintro _ ⟨A,hA,rfl⟩
    change A.val ∈ localSpace (Set.range p) at hA
    rw [localSpace_range_placement] at hA
    obtain ⟨C,hC⟩ := hA
    change place p C = A.val at hC
    have hCc : CommutesWithGlobals C := (commutesWithGlobals_place_iff p C).mp (by rw [hC]; exact A.property)
    refine ⟨tensorZParityRestriction 0 C,?_⟩
    exact congrArg (jointRestrictionLinear a b)
      (Subtype.ext ((congrArg (place p) (oddLogicalLift_of_commutes hk hCc)).trans hC))

theorem placedOddLogicalRestriction_mul (hk : Odd k) (p : Placement k n) (a b : Bit)
    (A C : Mat (parityLabels k 0)) :
    placedOddLogicalRestriction hk p a b (A*C) =
      placedOddLogicalRestriction hk p a b A * placedOddLogicalRestriction hk p a b C := by
  let M := place p (oddLogicalLift hk A)
  let N := place p (oddLogicalLift hk C)
  have hM : CommutesWithGlobals M := placedOddLogical_commutes hk p A
  have hN : CommutesWithGlobals N := placedOddLogical_commutes hk p C
  have he : (⟨place p (oddLogicalLift hk (A*C)),placedOddLogical_commutes hk p (A*C)⟩ :
      globalCommutingSpace n) = ⟨M*N,hM.mul hN⟩ :=
    Subtype.ext (show place p (oddLogicalLift hk (A*C)) = M*N by
      rw [oddLogicalLift_mul,place_mul])
  exact (congrArg (jointRestrictionLinear a b) he).trans (jointRestriction_mul a b hM hN)

theorem placedOddLogicalRestriction_one (hk : Odd k) (p : Placement k n) (a b : Bit) :
    placedOddLogicalRestriction hk p a b 1 = 1 := by
  have he : (⟨place p (oddLogicalLift hk 1),placedOddLogical_commutes hk p 1⟩ :
      globalCommutingSpace n) = ⟨1,CommutesWithGlobals.one n⟩ :=
    Subtype.ext (show place p (oddLogicalLift hk 1) = (1 : QubitMatrix n) by
      rw [oddLogicalLift_one,place_one])
  exact (congrArg (jointRestrictionLinear a b) he).trans (jointRestriction_one a b)

/-- The placement/restriction action as a unital algebra homomorphism. -/
def placedOddLogicalAlgHom (hk : Odd k) (p : Placement k n) (a b : Bit) :
    Mat (parityLabels k 0) →ₐ[ℂ] Module.End ℂ (jointSector n a b) where
  toFun := placedOddLogicalRestriction hk p a b
  map_zero' := (placedOddLogicalRestriction hk p a b).map_zero
  map_one' := placedOddLogicalRestriction_one hk p a b
  map_add' := (placedOddLogicalRestriction hk p a b).map_add
  map_mul' := placedOddLogicalRestriction_mul hk p a b
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [map_smul,placedOddLogicalRestriction_one]


@[simp] theorem placedOddLogicalAlgHom_apply (hk : Odd k) (p : Placement k n) (a b : Bit)
    (A : Mat (parityLabels k 0)) :
    placedOddLogicalAlgHom hk p a b A = placedOddLogicalRestriction hk p a b A := rfl

section Intrinsic

variable {P Q ι : Type*}
  [CommGroup P] [Fintype P] [DecidableEq P]
  [CommGroup Q] [Fintype Q] [DecidableEq Q]
  [Fintype ι] [DecidableEq ι]
variable {a b : Bit}

/-- The actual matrix of the placed odd logical block in a basis on the
physical joint sector. Preserves scalars, which permits projectivization. -/
def placedOddLogicalMatAlgHom (hk : Odd k) (p : Placement k n)
    (B : Module.Basis ι ℂ (jointSector n a b)) :
    Mat (parityLabels k 0) →ₐ[ℂ] Mat ι :=
  (Matrix.toLinAlgEquiv B).symm.toAlgHom.comp (placedOddLogicalAlgHom hk p a b)

private theorem placedOddLogicalMat_scalar (hk : Odd k) (p : Placement k n)
    (B : Module.Basis ι ℂ (jointSector n a b)) (z : ℂˣ) :
    Units.map (placedOddLogicalMatAlgHom hk p B).toMonoidHom (scalarHom z) = scalarHom z := by
  apply Units.ext
  change placedOddLogicalMatAlgHom hk p B ((z : ℂ) • (1 : Mat (parityLabels k 0))) =
    (z : ℂ) • (1 : Mat ι)
  rw [map_smul,map_one]

/-- Logical projective classes map to their literal placed matrices on
the actual joint sector. -/
def placedOddLogicalProjective (hk : Odd k) (p : Placement k n)
    (B : Module.Basis ι ℂ (jointSector n a b)) :
    ProjectiveMatrixGroup (parityLabels k 0) →* ProjectiveMatrixGroup ι :=
  QuotientGroup.map scalarSubgroup scalarSubgroup
    (Units.map (placedOddLogicalMatAlgHom hk p B).toMonoidHom) (by
      rintro _ ⟨z,rfl⟩
      exact ⟨z,(placedOddLogicalMat_scalar hk p B z).symm⟩)

@[simp] theorem placedOddLogicalProjective_project (hk : Odd k) (p : Placement k n)
    (B : Module.Basis ι ℂ (jointSector n a b)) (u : MatUnit (parityLabels k 0)) :
    placedOddLogicalProjective hk p B (project u) =
      project (Units.map (placedOddLogicalMatAlgHom hk p B).toMonoidHom u) := rfl

variable [Nonempty ι]

/-- Subgroup inclusion in the actual projective quotient supplies the
relative coordinates of the full restricted physical block algebra. -/
theorem jointBlockSpace_coordinate_of_projective_inclusion (hk : Odd k) (p : Placement k n)
    (B : Module.Basis ι ℂ (jointSector n a b)) (s : System P ι)
    (t : System Q (parityLabels k 0))
    (h : (projectivePauli t).map (placedOddLogicalProjective hk p B) ≤ projectivePauli s) :
    IsCoordinate (jointIntrinsicBasis B s) (jointBlockSpace a b (Set.range p)) := by
  let : Nonempty (parityLabels k 0) := ⟨⟨fun _ => 0, by simp [NumberConservingTower.weight]⟩⟩
  rw [← range_placedOddLogicalRestriction hk p a b]
  apply range_coordinate_of_basis_rays _ (operatorBasis t) (jointIntrinsicBasis B s)
  intro q
  have hq : placedOddLogicalProjective hk p B (project (t.representative q)) ∈
      projectivePauli s := h ⟨_,Subgroup.subset_closure ⟨q,rfl⟩,rfl⟩
  change _ ∈ (projectivePauli s : Set (ProjectiveMatrixGroup ι)) at hq
  rw [projectivePauli_eq_range,placedOddLogicalProjective_project] at hq
  obtain ⟨r,hr⟩ := hq
  obtain ⟨z,hz⟩ := (project_eq_iff _ _).mp hr.symm
  refine ⟨r,z,z.ne_zero,?_⟩
  have he := congrArg (fun u : MatUnit ι => u.val) hz
  change placedOddLogicalMatAlgHom hk p B (t.representative q).val =
    ((z : ℂ) • (1 : Mat ι)) * (s.representative r).val at he
  rw [smul_mul_assoc,one_mul] at he
  have he' := congrArg (Matrix.toLinAlgEquiv B) he
  rw [operatorBasis_apply,jointIntrinsicBasis_apply]
  simpa only [placedOddLogicalMatAlgHom,AlgHom.comp_apply,AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply,map_smul,placedOddLogicalAlgHom_apply] using he'

/-- All ordered placements of the actual logical-group Pauli subgroup
supply exactly the unordered (k)-wire block hypothesis used in the
physical Clifford recovery theorem. -/
theorem jointBlockCoordinates_of_projective_inclusions (hk : Odd k)
    (B : Module.Basis ι ℂ (jointSector (k+k) a b)) (s : System P ι)
    (t : System Q (parityLabels k 0))
    (h : ∀ p : Placement k (k+k),
      (projectivePauli t).map (placedOddLogicalProjective hk p B) ≤ projectivePauli s) :
    ∀ J : Finset (Fin (k+k)), J.card = k →
      IsCoordinate (jointIntrinsicBasis B s) (jointBlockSpace a b (J : Set (Fin (k+k)))) := by
  intro J hJ
  let p : Placement k (k+k) := (finCongr hJ.symm).toEmbedding.trans (supportPlacement J)
  have hp : Set.range p = (J : Set (Fin (k+k))) := by
    rw [← supportPlacement_range J]
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨Fin.cast hJ.symm j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨Fin.cast hJ j,by simp [p]⟩
  rw [← hp]
  exact jointBlockSpace_coordinate_of_projective_inclusion hk p B s t (h p)

end Intrinsic
end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
