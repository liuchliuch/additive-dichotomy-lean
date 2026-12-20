import AdditiveDichotomyRebuild.NativeTetrahedralOddGaugeCubic
import AdditiveDichotomyRebuild.NativeTetrahedralAlignedBlockCores
import AdditiveDichotomyRebuild.NativePhysicalV4JointMoments
import AdditiveDichotomyRebuild.NativeCanonicalWeilTypes

/-! The actual width group acts on each of the three genuine logical
cubic eigenspaces. Orthonormal coordinates retain the literal inclusion
of the eigenspace into the original physical width. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics NumberConservingTower ProjectiveTower NativeParityTranspositionTrace
open NativePhysicalV4Sector NativeParitySectorWireAction NativePauliEvenToUnary BlockAlignment
open NativeCanonicalWeilTypes NativeBulkCoordinates NativeInvariantCoordinateMatrices
open NativeIrreducibleCoordinateTransport NativeBellCharacterBridge
open NativeMultiplicityMoments MultiplicitySliceCompression
open Matrix Module Representation
open scoped Matrix Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance oddChargeInner (I : Type*) [Fintype I] :
    InnerProductSpace ℂ (EuclideanSpace ℂ I) := PiLp.innerProductSpace (fun _ : I => ℂ)

theorem libraryGlobals_of_tetrahedral (G : GateLibrary) (h : ∀ g, Fixed (G.matrix g)) :
    libraryCommutesWithGlobals G := fun g => ⟨(h g).1.symm,(h g).2.1.symm⟩

/-- The even-parity block is the literal gauge-zero action. -/
theorem widthMatrix_eq_oddLogicalLift (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (g : widthGroup G n) :
    (g.val : QubitMatrix n) =
      oddLogicalLift hn (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) n g).val := by
  have h := widthGroup_fixed hG g.property
  exact (oddLogicalLift_of_commutes hn ⟨h.1.symm,h.2.1.symm⟩).symm

theorem oddLogicalWidth_commutes_cubic (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (g : widthGroup G n) :
    Commute (oddLogicalCubic hn)
      (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) n g).val := by
  obtain ⟨L,hA,hL⟩ := (fixed_iff_oddLogicalLift_cubic_commutant hn (g.val : QubitMatrix n)).mp
    (widthGroup_fixed hG g.property)
  have he := congrArg (tensorZParityRestriction 0) hA
  rw [oddLogicalLift_restriction] at he
  change Commute (oddLogicalCubic hn) (tensorZParityRestriction 0 (g.val : QubitMatrix n))
  rw [he]
  exact hL

def oddLogicalEuclideanAction (G : GateLibrary) (n : ℕ) (hG : ∀ g, Fixed (G.matrix g)) :
    Representation ℂ (widthGroup G n) (EuclideanSpace ℂ (parityLabels n 0)) where
  toFun g := Matrix.toEuclideanLin (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) n g).val
  map_one' := by
    rw [map_one]
    exact Matrix.toLpLin_one 2
  map_mul' g h := by
    rw [map_mul]
    exact Matrix.toLpLin_mul_same _ _ _

private theorem oddLogicalEuclideanAction_unitary (G : GateLibrary) (n : ℕ)
    (hG : ∀ g, Fixed (G.matrix g)) :
    ∀ g x y, inner ℂ (oddLogicalEuclideanAction G n hG g x) (oddLogicalEuclideanAction G n hG g y) =
      inner ℂ x y := by
  intro g x y
  let A := oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) n g
  have hu := Matrix.mem_unitaryGroup_iff'.mp A.property
  have he : A.val.conjTranspose.toEuclideanLin.comp A.val.toEuclideanLin=LinearMap.id := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.toEuclideanLin,
      Matrix.toLpLin_mul_same,Matrix.toLpLin_one] using
      congrArg (fun B : OddLogicalMatrix n => B.toEuclideanLin) hu
  change inner ℂ (A.val.toEuclideanLin x) (A.val.toEuclideanLin y) = _
  rw [←LinearMap.adjoint_inner_right,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change inner ℂ x ((A.val.conjTranspose.toEuclideanLin.comp A.val.toEuclideanLin) y) = _
  rw [he]
  rfl

abbrev oddLogicalChargeSpace {n : ℕ} (hn : Odd n) (ζ : ℂ) :=
  Module.End.eigenspace (Matrix.toEuclideanLin (oddLogicalCubic hn)) ζ

/-- The restriction is formed before choosing dimensions or bases. -/
def oddLogicalChargeSubrepresentation (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) :
    Subrepresentation (oddLogicalEuclideanAction G n hG) :=
  eigenspaceSubrepresentation _ (Matrix.toEuclideanLin (oddLogicalCubic hn))
    (fun g => by
      change Matrix.toEuclideanLin (oddLogicalCubic hn) *
          Matrix.toEuclideanLin (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) n g).val =
        Matrix.toEuclideanLin (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) n g).val *
          Matrix.toEuclideanLin (oddLogicalCubic hn)
      simpa only [Module.End.mul_eq_comp,Matrix.toEuclideanLin,Matrix.toLpLin_mul_same] using
        congrArg (fun B : OddLogicalMatrix n => B.toEuclideanLin) (oddLogicalWidth_commutes_cubic G hn hG g).eq)
    ζ

def oddLogicalChargeUnitary (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) {ζ : ℂ} {I : Type*} [Fintype I] [DecidableEq I]
    (B : OrthonormalBasis I ℂ (oddLogicalChargeSpace hn ζ)) :
    widthGroup G n →* Matrix.unitaryGroup I ℂ :=
  coordinateRepresentation (oddLogicalChargeSubrepresentation G hn hG ζ).toRepresentation
    (subrepresentation_unitary (oddLogicalEuclideanAction G n hG)
      (oddLogicalEuclideanAction_unitary G n hG) _) B

/-- Matrix of the true logical inclusion followed by the even-parity
physical inclusion. -/
def oddLogicalChargeInclusion {n : ℕ} {hn : Odd n} {ζ : ℂ}
    {I : Type*} [Fintype I] [DecidableEq I]
    (B : OrthonormalBasis I ℂ (oddLogicalChargeSpace hn ζ)) : Matrix (Bits n) I ℂ :=
  oddEvenInclusion n * subspaceMatrix (oddLogicalChargeSpace hn ζ) B

theorem oddLogicalChargeInclusion_isometry {n : ℕ} {hn : Odd n} {ζ : ℂ}
    {I : Type*} [Fintype I] [DecidableEq I]
    (B : OrthonormalBasis I ℂ (oddLogicalChargeSpace hn ζ)) :
    (oddLogicalChargeInclusion B).conjTranspose * oddLogicalChargeInclusion B=1 := by
  have h := inclusionMatrix_isometry (parityCoordinateEmbedding n 0)
  let J₀ := oddEvenInclusion n
  let J := subspaceMatrix (oddLogicalChargeSpace hn ζ) B
  change J₀.conjTranspose * J₀ = 1 at h
  change (J₀ * J).conjTranspose * (J₀ * J) = 1
  calc
    _ = J.conjTranspose * (J₀.conjTranspose * J₀) * J := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = 1 := by rw [h,Matrix.mul_one,subspaceMatrix_isometry]

theorem oddLogicalChargeInclusion_intertwines (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) {ζ : ℂ} {I : Type*} [Fintype I] [DecidableEq I]
    (B : OrthonormalBasis I ℂ (oddLogicalChargeSpace hn ζ)) (g : widthGroup G n) :
    (widthUnitaryRepresentation G n g).val * oddLogicalChargeInclusion B =
      oddLogicalChargeInclusion B * (oddLogicalChargeUnitary G hn hG B g).val := by
  have h := subspaceMatrix_intertwines (oddLogicalEuclideanAction G n hG)
    (oddLogicalEuclideanAction_unitary G n hG) (oddLogicalChargeSubrepresentation G hn hG ζ) B g
  change LinearMap.toMatrix (EuclideanSpace.basisFun (parityLabels n 0) ℂ).toBasis
      (EuclideanSpace.basisFun (parityLabels n 0) ℂ).toBasis
      (Matrix.toEuclideanLin (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) n g).val)
      * subspaceMatrix (oddLogicalChargeSpace hn ζ) B =
    subspaceMatrix (oddLogicalChargeSpace hn ζ) B * (oddLogicalChargeUnitary G hn hG B g).val at h
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.toMatrix_toLin] at h
  rw [oddLogicalChargeInclusion,←Matrix.mul_assoc,oddEvenInclusion_intertwines G
    (libraryGlobals_of_tetrahedral G hG) n g,Matrix.mul_assoc,h,←Matrix.mul_assoc]

private def oddCharge_euclidean_equiv {n : ℕ} (hn : Odd n) (ζ : ℂ) :
    oddLogicalChargeSpace hn ζ ≃ₗ[ℂ] (oddLogicalCubicOperator hn).eigenspace ζ := by
  let E : EuclideanSpace ℂ (parityLabels n 0) ≃ₗ[ℂ] (parityLabels n 0 → ℂ) :=
    WithLp.linearEquiv 2 ℂ _
  have he (x : EuclideanSpace ℂ (parityLabels n 0)) :
      E (Matrix.toEuclideanLin (oddLogicalCubic hn) x) = oddLogicalCubicOperator hn (E x) := rfl
  have hMap : (oddLogicalChargeSpace hn ζ).map E.toLinearMap =
      (oddLogicalCubicOperator hn).eigenspace ζ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      exact (he y).symm.trans
        ((congrArg E (Module.End.mem_eigenspace_iff.mp hy)).trans (map_smul E ζ y))
    · intro hx
      obtain ⟨y,rfl⟩ := E.surjective x
      refine ⟨y,?_,rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      apply E.injective
      exact (he y).trans
        ((Module.End.mem_eigenspace_iff.mp hx).trans (map_smul E ζ y).symm)
  exact E.ofSubmodules _ _ hMap

theorem oddLogicalChargeSpace_finrank {n : ℕ} (hn : Odd n) {ζ : ℂ} (hζ : ζ^3=1) :
    Module.finrank ℂ (oddLogicalChargeSpace hn ζ) =
      if ζ=1 then (2^(n-1)+2)/3 else (2^(n-1)-1)/3 := by
  rw [(oddCharge_euclidean_equiv hn ζ).finrank_eq]
  split_ifs with he
  · subst ζ
    exact oddLogicalCubic_eigenspace_one hn
  · exact oddLogicalCubic_eigenspace_nontrivial hn ζ hζ he

theorem oddLogicalChargeSpace_degree_complex {n : ℕ} (hn : Odd n) {ζ : ℂ} (hζ : ζ^3=1) :
    (Module.finrank ℂ (oddLogicalChargeSpace hn ζ) : ℂ) =
      ((2:ℂ)^(n-1)+ζ^2+ζ)/3 := by
  rw [(oddCharge_euclidean_equiv hn ζ).finrank_eq,oddLogicalCubic_eigenspace_formula hn ζ hζ]

/-- Actual irreducible carrier coordinates indexed by their exact dimension. -/
def oddLogicalChargeBasis {n : ℕ} (hn : Odd n) (ζ : ℂ) :
    OrthonormalBasis (Fin (Module.finrank ℂ (oddLogicalChargeSpace hn ζ))) ℂ
      (oddLogicalChargeSpace hn ζ) :=
  stdOrthonormalBasis ℂ _

abbrev oddLogicalActualChargeUnitary (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) :=
  oddLogicalChargeUnitary G hn hG (oddLogicalChargeBasis hn ζ)

def oddLogicalChargeCoordinateEquiv (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) :
    Representation.Equiv
      (MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G hn hG ζ))
      (oddLogicalChargeSubrepresentation G hn hG ζ).toRepresentation :=
  coordinateEquiv (oddLogicalChargeSubrepresentation G hn hG ζ).toRepresentation
    (subrepresentation_unitary (oddLogicalEuclideanAction G n hG)
      (oddLogicalEuclideanAction_unitary G n hG) _)
    (oddLogicalChargeBasis hn ζ)

/-- Evaluation from the actual coordinate charge carrier into the
faithful logical width representation. -/
def oddLogicalChargeEvaluation (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) :
    IntertwiningMap (MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G hn hG ζ))
      (oddLogicalEuclideanAction G n hG) :=
  let S := oddLogicalChargeSubrepresentation G hn hG ζ
  let u := subrepresentation_unitary (oddLogicalEuclideanAction G n hG)
    (oddLogicalEuclideanAction_unitary G n hG) S
  let e := coordinateEquiv S.toRepresentation u (oddLogicalChargeBasis hn ζ)
  let i : IntertwiningMap S.toRepresentation (oddLogicalEuclideanAction G n hG) :=
    ⟨S.toSubmodule.subtype,fun _ => rfl⟩
  i.comp e.toIntertwiningMap

theorem range_oddLogicalChargeEvaluation (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) :
    Set.range (oddLogicalChargeEvaluation G hn hG ζ) = oddLogicalChargeSpace hn ζ := by
  let S := oddLogicalChargeSubrepresentation G hn hG ζ
  let u := subrepresentation_unitary (oddLogicalEuclideanAction G n hG)
    (oddLogicalEuclideanAction_unitary G n hG) S
  let e := coordinateEquiv S.toRepresentation u (oddLogicalChargeBasis hn ζ)
  ext x
  change (∃ y, (e.toLinearEquiv y).val = x) ↔ x ∈ oddLogicalChargeSpace hn ζ
  constructor
  · rintro ⟨y,rfl⟩
    exact (e.toLinearEquiv y).property
  · intro hx
    obtain ⟨y,hy⟩ := e.toLinearEquiv.surjective (⟨x,hx⟩ : S.toSubmodule)
    exact ⟨y,congrArg Subtype.val hy⟩

theorem oddLogicalChargeEvaluation_injective (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) :
    Function.Injective (oddLogicalChargeEvaluation G hn hG ζ) := by
  let S := oddLogicalChargeSubrepresentation G hn hG ζ
  let u := subrepresentation_unitary (oddLogicalEuclideanAction G n hG)
    (oddLogicalEuclideanAction_unitary G n hG) S
  let e := coordinateEquiv S.toRepresentation u (oddLogicalChargeBasis hn ζ)
  exact Subtype.val_injective.comp e.toLinearEquiv.injective

/-- Scalar action in the chosen orthonormal coordinates is equivalent
to scalar action on every literal computational-basis eigenvector. -/
theorem oddLogicalCharge_scalar_iff (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) (g : widthGroup G n) (c : ℂ) :
    MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G hn hG ζ) g = c • 1 ↔
      ∀ v : parityLabels n 0 → ℂ, (oddLogicalCubic hn).mulVec v = ζ • v →
        (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) n g).val.mulVec v = c • v := by
  let E : EuclideanSpace ℂ (parityLabels n 0) ≃ₗ[ℂ] (parityLabels n 0 → ℂ) :=
    WithLp.linearEquiv 2 ℂ _
  let S := oddLogicalChargeEvaluation G hn hG ζ
  let σ := MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G hn hG ζ)
  let A := (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) n g).val
  have hEq (x) : E (S (σ g x)) = A.mulVec (E (S x)) := by
    have h := IntertwiningMap.isIntertwining _ _ S g x
    exact congrArg E h
  have hE (v : EuclideanSpace ℂ (parityLabels n 0)) :
      E (Matrix.toEuclideanLin (oddLogicalCubic hn) v) =
        (oddLogicalCubic hn).mulVec (E v) := rfl
  have hEig (v : EuclideanSpace ℂ (parityLabels n 0)) :
      v ∈ oddLogicalChargeSpace hn ζ ↔ (oddLogicalCubic hn).mulVec (E v) = ζ • E v := by
    rw [Module.End.mem_eigenspace_iff]
    exact ⟨fun h => (hE v).symm.trans ((congrArg E h).trans (map_smul E ζ v)),
      fun h => E.injective ((hE v).trans (h.trans (map_smul E ζ v).symm))⟩
  have hRange : Set.range S = oddLogicalChargeSpace hn ζ := range_oddLogicalChargeEvaluation G hn hG ζ
  constructor
  · intro hc v hv
    obtain ⟨w,rfl⟩ := E.surjective v
    have hw : w ∈ Set.range S := hRange.symm ▸ (hEig w).mpr hv
    obtain ⟨x,rfl⟩ := hw
    rw [←hEq]
    change σ g = c • 1 at hc
    rw [hc]
    simp
  · intro hc
    apply LinearMap.ext
    intro x
    apply (E.injective.comp (oddLogicalChargeEvaluation_injective G hn hG ζ))
    change E (S (σ g x)) = E (S (c • x))
    rw [hEq,show S (c • x)=c • S x from S.toLinearMap.map_smul _ _,map_smul]
    have hx : S x ∈ oddLogicalChargeSpace hn ζ := hRange.le ⟨x,rfl⟩
    exact hc _ ((hEig _).mp hx)

theorem oddLogicalEuclideanAction_injective (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) : Function.Injective (oddLogicalEuclideanAction G n hG) := by
  intro g h he
  have hM := Matrix.toEuclideanLin.injective he
  apply Subtype.ext
  apply Units.ext
  exact (widthMatrix_eq_oddLogicalLift G hn hG g).trans
    ((congrArg (oddLogicalLift hn) hM).trans (widthMatrix_eq_oddLogicalLift G hn hG h).symm)

end
end AdditiveDichotomyRebuild.NativeTetrahedral
