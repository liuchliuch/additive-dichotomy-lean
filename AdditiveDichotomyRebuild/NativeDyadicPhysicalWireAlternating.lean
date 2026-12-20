import AdditiveDichotomyRebuild.NativeFiniteLocalMomentWireAlternating
import AdditiveDichotomyRebuild.NativePhysicalWireAlternatingFaithful
import AdditiveDichotomyRebuild.NativeParityCrossSectorMoments
import AdditiveDichotomyRebuild.NativePhysicalV4JointMoments

/-! The full physical action and the original parity and joint sectors
retain a faithful alternating wire subgroup in their projective images. -/
namespace AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing

open GateSemantics ProjectiveTower NativeBellCharacterBridge
open NativeParityOrthogonalGraph NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives (matrixUnitHom)
open NativePhysicalWireAlternatingFaithful
open NativeParityTranspositionTrace NativeParitySectorWireAction
open NativePauliEvenToUnary NativePhysicalV4Sector NativeBulkCoordinates
open NumberConservingTower
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance physicalWireInner (ι : Type) [Fintype ι] :
    InnerProductSpace ℂ (EuclideanSpace ℂ ι) := PiLp.innerProductSpace (fun _ : ι => ℂ)

/-- An isometric coordinate inclusion realizes the sector's wire action
inside the original physical register. -/
private theorem bigWireAlternating_of_physical_matrix_intertwiner
    (G : GateLibrary) {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcut : wireAlternatingCutoff ≤ n) (hn : 5 ≤ n) (hd : n+1 < Fintype.card ι)
    (u : widthGroup G n →* MatUnit ι)
    (J : Matrix (Bits n) ι ℂ) (hJ : J.conjTranspose*J = 1)
    (hInter : ∀ p : Equiv.Perm (Fin n),
      physicalPermutation p * J = J * (u (widthGroupWirePermutation G n p)).val) :
    BigWireAlternating (sectorImage u) := by
  classical
  let I := J.mulVecLin
  have hI : Function.Injective I := by
    intro x y h
    have he := congrArg (fun v => J.conjTranspose *ᵥ v) h
    change J.conjTranspose *ᵥ (J *ᵥ x) = J.conjTranspose *ᵥ (J *ᵥ y) at he
    simpa only [Matrix.mulVec_mulVec,hJ,Matrix.one_mulVec] using he
  have hEq (p : Equiv.Perm (Fin n)) (x : ι → ℂ) :
      I ((u (widthGroupWirePermutation G n p)).val *ᵥ x) = applyMatrix (physicalPermutation p) (I x) := by
    change J *ᵥ ((u (widthGroupWirePermutation G n p)).val *ᵥ x) = physicalPermutation p *ᵥ (J *ᵥ x)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hInter]
  let w := widthGroupWirePermutation G n
  let wAlt := w.comp (alternatingGroup (Fin n)).subtype
  have ha : Function.Injective (project.comp (u.comp wAlt)) :=
    projective_physical_alternating_injective hn u w I hI hEq hd
  exact bigWireAlternating_of_injective_wire hcut (projectiveWireAlternatingInRange u wAlt)
    (projectiveWireAlternatingInRange_injective u wAlt ha)

theorem two_mul_le_two_pow_of_pos {d : ℕ} (hd : 0 < d) : 2*d ≤ 2^d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ]
  have h : k < 2^k := Nat.lt_two_pow_self
  omega

/-- The full physical action retains its original wire permutations. -/
theorem fullWidthUnitary_bigWireAlternating (G : GateLibrary) {n : ℕ}
    (hcut : wireAlternatingCutoff ≤ n) (hn : 5 ≤ n) :
    BigWireAlternating (sectorImage (matrixUnitHom (widthUnitaryRepresentation G n))) := by
  have hcard : Fintype.card (Bits n) = 2^n := by simp [Bits,Bit]
  apply bigWireAlternating_of_physical_matrix_intertwiner G hcut hn
    (by rw [hcard]; have h := two_mul_le_two_pow_of_pos (by omega : 0 < n); omega)
    _ (1 : QubitMatrix n) (by simp)
  intro p
  change physicalPermutation p * 1 = 1 * physicalPermutation p
  simp

private theorem inclusionMatrix_isometry {κ β : Type} [Fintype κ] [DecidableEq κ]
    [Fintype β] [DecidableEq β] (p : κ ↪ β) :
    (inclusionMatrix p).conjTranspose*inclusionMatrix p = 1 := by
  classical
  ext i j
  simp [Matrix.mul_apply,inclusionMatrix,Matrix.conjTranspose_apply,Matrix.one_apply,
    ite_mul,p.injective.eq_iff,eq_comm]

/-- Either original physical parity sector retains its wire subgroup. -/
theorem paritySectorUnitary_bigWireAlternating (G : GateLibrary) {d : ℕ}
    (hcut : wireAlternatingCutoff ≤ d+1) (hd : 4 ≤ d) (e : Bit)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1))) :
    BigWireAlternating (sectorImage (matrixUnitHom (paritySectorUnitary G (d+1) e hP))) := by
  classical
  let p := parityCoordinateEmbedding (d+1) e
  have hdim : d+1+1 < Fintype.card (parityLabels (d+1) e) := by
    rw [card_parityLabels]
    have h := two_mul_le_two_pow_of_pos (by omega : 0 < d)
    omega
  apply bigWireAlternating_of_physical_matrix_intertwiner G hcut (by omega) hdim _
    (inclusionMatrix p) (inclusionMatrix_isometry p)
  intro σ
  let g := widthGroupWirePermutation G (d+1) σ
  have hu : matrixUnitHom (paritySectorUnitary G (d+1) e hP) g =
      parityWidthRepresentation G (d+1) e hP g :=
    Units.ext rfl
  rw [hu]
  apply left_intertwines_inclusion
  intro y hy i
  change g.val.val y i.val = 0
  apply hP g
  intro he
  exact hy ⟨⟨y,he.trans i.property⟩,rfl⟩

/-- In any orthonormal coordinates on the original joint sector, the
same alternating wire subgroup is faithful after projectivization. -/
theorem jointSectorUnitary_bigWireAlternating (G : GateLibrary) {n : ℕ}
    (hG : libraryCommutesWithGlobals G) {a b : Bit}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcut : wireAlternatingCutoff ≤ n) (hn : 5 ≤ n)
    (hd : n+1 < Fintype.card ι) (B : OrthonormalBasis ι ℂ (jointSector n a b)) :
    BigWireAlternating (sectorImage (matrixUnitHom (jointSectorUnitary G hG B))) := by
  apply bigWireAlternating_of_physical_matrix_intertwiner G hcut hn hd _
    (subspaceMatrix (jointSector n a b) B) (subspaceMatrix_isometry (jointSector n a b) B)
  intro p
  exact jointSectorMatrix_intertwines G hG B (widthGroupWirePermutation G n p)

end
end AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing
