import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeRepresentation
import AdditiveDichotomyRebuild.NativeFiniteLiftSecondBulkSpan

/-! Every physical unary tetrahedral lift acts on a logical charge by a
single gauge matrix. Compression to the gauge-zero representative is
therefore scalar on the genuine charge. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics NumberConservingTower NativeParityTranspositionTrace
open NativePhysicalV4Sector NativeParitySectorWireAction NativePauliEvenToUnary BlockAlignment
open NativeCanonicalWeilTypes NativeBulkCoordinates NativeInvariantCoordinateMatrices
open NativeIrreducibleCoordinateTransport NativeBellCharacterBridge
open NativeMultiplicityMoments MultiplicitySliceCompression
open NativeFiniteLiftSecondBulkSpan NativeFiniteUnaryLift UnarySymmetryGroups
open Matrix Module Representation PauliSamplingCoordinates
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped Matrix Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local instance oddChargeScalarInner (I : Type*) [Fintype I] :
    InnerProductSpace ℂ (EuclideanSpace ℂ I) := PiLp.innerProductSpace (fun _ : I => ℂ)

private theorem oddLogicalCubic_sq_adjoint {n : ℕ} (hn : Odd n) :
    (oddLogicalCubic hn).conjTranspose = oddLogicalCubic hn^2 := by
  let L := oddLogicalCubic hn
  have hU := oddLogicalCubic_unitary hn
  have hC := oddLogicalCubic_cube hn
  calc
    L.conjTranspose = (L^2*L)*L.conjTranspose := by rw [←pow_succ,hC,one_mul]
    _ = _ := by rw [mul_assoc,hU.2,mul_one]

private def unaryGaugeTensors {n : ℕ} (hn : Odd n) : Subgroup U2 where
  carrier := {u | ∃ P : UnaryMatrix, ∃ j : ℕ,
    oddGaugeMatrix hn (tensorPower (matrix u) n) = P ⊗ₖ ((oddLogicalCubic hn)^j)}
  one_mem' := by
    refine ⟨1,0,?_⟩
    rw [matrix_one,tensorPower_one,map_one,pow_zero,Matrix.one_kronecker_one]
  mul_mem' := by
    intro a b ha hb
    obtain ⟨P,i,ha⟩ := ha
    obtain ⟨Q,j,hb⟩ := hb
    refine ⟨P*Q,i+j,?_⟩
    rw [matrix_mul,TensorFrameReflection.tensorPower_mul,map_mul,ha,hb,
      ←Matrix.mul_kronecker_mul,←pow_add]
  inv_mem' := by
    intro a ha
    obtain ⟨P,i,ha⟩ := ha
    refine ⟨P.conjTranspose,2*i,?_⟩
    rw [matrix_inv,TensorFrameReflection.tensorPower_conjTranspose,oddGaugeMatrix_adjoint,ha,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_pow,oddLogicalCubic_sq_adjoint,←pow_mul]

private theorem binaryTetrahedral_le_unaryGaugeTensors {n : ℕ} (hn : Odd n) :
    binaryTetrahedralGroup ≤ unaryGaugeTensors hn := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  simp only [binaryTetrahedralGenerators,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl
  · refine ⟨Complex.I^n • pauliX,0,?_⟩
    change oddGaugeMatrix hn (tensorPower (Complex.I • pauliX) n)=_
    rw [BulkMultiplicityOccurrence.tensorPower_smul,map_smul,show tensorPower pauliX n=globalX n from rfl,
      oddGauge_globalX,Matrix.smul_kronecker,pow_zero]
  · refine ⟨Complex.I^n • pauliZ,0,?_⟩
    change oddGaugeMatrix hn (tensorPower (Complex.I • pauliZ) n)=_
    rw [BulkMultiplicityOccurrence.tensorPower_smul,map_smul,show tensorPower pauliZ n=globalZ n from rfl,
      oddGauge_globalZ,Matrix.smul_kronecker,pow_zero]
  · refine ⟨-oddGaugeCubic n,1,?_⟩
    change oddGaugeMatrix hn (tensorPower rotation n)=_
    have he : tensorPower rotation n = -tensorPower cubicRotation n := by
      change tensorPower rotation n = -tensorPower (-rotation) n
      rw [←neg_one_smul ℂ rotation,BulkMultiplicityOccurrence.tensorPower_smul,hn.neg_one_pow]
      simp
    rw [he,map_neg,oddGauge_collectiveCubic,pow_one]
    ext y x
    change -(oddGaugeCubic n y.1 x.1 * oddLogicalCubic hn y.2 x.2) =
      (-oddGaugeCubic n y.1 x.1) * oddLogicalCubic hn y.2 x.2
    exact (neg_mul _ _).symm

/-- Each actual tetrahedral gauge operator is a unary matrix tensored
with a power of the literal odd logical cubic. -/
theorem oddGauge_collectiveTetrahedral_power {n : ℕ} (hn : Odd n) (g : binaryTetrahedralGroup) :
    ∃ P : UnaryMatrix, ∃ j : ℕ,
      oddGaugeMatrix hn (collectiveTetrahedral n g) = P ⊗ₖ ((oddLogicalCubic hn)^j) :=
  binaryTetrahedral_le_unaryGaugeTensors hn g.property

/-- The entire original unary source has a gauge tensor decomposition
when its projective rays lie in the physical tetrahedral image. -/
theorem oddGauge_liftPower_tetrahedral {n : ℕ} (hn : Odd n)
    (G : GateLibrary) (hA : H G ≤ binaryTetrahedralGroup.map projectivize) (a : lift G) :
    ∃ P : UnaryMatrix, ∃ j : ℕ,
      oddGaugeMatrix hn (liftPower G n a) = P ⊗ₖ ((oddLogicalCubic hn)^j) := by
  have ha : projectivize a.val ∈ H G := by
    rw [←lift_projective_image]
    exact ⟨a.val,a.property,rfl⟩
  obtain ⟨u,hu,he⟩ := hA ha
  obtain ⟨c,_,hc⟩ := (projectivize_eq_iff _ _).mp he
  obtain ⟨P,j,hP⟩ := binaryTetrahedral_le_unaryGaugeTensors hn hu
  refine ⟨c^n • P,j,?_⟩
  rw [liftPower,hc,BulkMultiplicityOccurrence.tensorPower_smul,map_smul,hP,Matrix.smul_kronecker]

private theorem gauge_even_index {n : ℕ} (hn : Odd n) (x : parityLabels n 0) :
    oddGaugeEquiv hn x.val = (0,x) := by
  apply Prod.ext
  · exact Fin.ext x.property
  · exact evenLogicalLabel_of_even hn x

/-- Compression to the physical parity representative selects the
literal zero-gauge matrix entry. -/
theorem parityRestriction_of_gauge_kronecker {n : ℕ} (hn : Odd n)
    (A : QubitMatrix n) (P : UnaryMatrix) (M : OddLogicalMatrix n)
    (h : oddGaugeMatrix hn A=P ⊗ₖ M) :
    tensorZParityRestriction 0 A=P 0 0 • M := by
  ext y x
  have he := congrArg (fun V : OddGaugeMatrix n => V (0,y) (0,x)) h
  have hy : (oddGaugeEquiv hn).symm (0,y)=y.val := by
    rw [←gauge_even_index hn y,Equiv.symm_apply_apply]
  have hx : (oddGaugeEquiv hn).symm (0,x)=x.val := by
    rw [←gauge_even_index hn x,Equiv.symm_apply_apply]
  change A y.val x.val = P 0 0*M y x
  change A ((oddGaugeEquiv hn).symm (0,y)) ((oddGaugeEquiv hn).symm (0,x)) =
    P 0 0*M y x at he
  rwa [hy,hx] at he

private theorem charge_subspace_scalar {n : ℕ} {hn : Odd n} {ζ : ℂ}
    {I : Type*} [Fintype I] [DecidableEq I]
    (B : OrthonormalBasis I ℂ (oddLogicalChargeSpace hn ζ)) (j : ℕ) :
    compress (subspaceMatrix (oddLogicalChargeSpace hn ζ) B) (oddLogicalCubic hn^j) =
      (ζ^j) • (1 : Matrix I I ℂ) := by
  let W := oddLogicalChargeSpace hn ζ
  let L := Matrix.toEuclideanLin (oddLogicalCubic hn)
  let J := subspaceMatrix W B
  have he : (Matrix.toEuclideanLin (oddLogicalCubic hn^j)).comp W.subtype =
      W.subtype.comp ((ζ^j) • LinearMap.id) := by
    ext x : 1
    change Matrix.toEuclideanLin (oddLogicalCubic hn^j) x.val = ζ^j • x.val
    have hx : x.val ∈ Module.End.eigenspace L ζ := x.property
    have hpow (m : ℕ) : Matrix.toEuclideanLin (oddLogicalCubic hn^m) = L^m := by
      change Matrix.toLpLin 2 2 (oddLogicalCubic hn^m) =
        (Matrix.toLpLin 2 2 (oddLogicalCubic hn))^m
      exact Matrix.toLpLin_pow 2 _ _
    rw [hpow]
    have hx' : L x.val=ζ • x.val := Module.End.mem_eigenspace_iff.mp hx
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ' L,Module.End.mul_apply,ih,map_smul,hx',smul_smul,←pow_succ]
  let C := (EuclideanSpace.basisFun (parityLabels n 0) ℂ).toBasis
  have hM := congrArg (LinearMap.toMatrix B.toBasis C) he
  rw [LinearMap.toMatrix_comp B.toBasis C C,LinearMap.toMatrix_comp B.toBasis B.toBasis C,
    map_smul,LinearMap.toMatrix_id] at hM
  have hr : LinearMap.toMatrix C C (Matrix.toEuclideanLin (oddLogicalCubic hn^j)) =
      oddLogicalCubic hn^j := Matrix.toEuclideanLin.symm_apply_apply _
  rw [hr] at hM
  change oddLogicalCubic hn^j*J=J*((ζ^j) • (1 : Matrix I I ℂ)) at hM
  change J.conjTranspose*(oddLogicalCubic hn^j)*J=_
  rw [Matrix.mul_assoc,hM,←Matrix.mul_assoc,subspaceMatrix_isometry,Matrix.one_mul]

theorem oddLogicalCharge_compress_liftPower
    {n : ℕ} {hn : Odd n} {ζ : ℂ} {I : Type*} [Fintype I] [DecidableEq I]
    (B : OrthonormalBasis I ℂ (oddLogicalChargeSpace hn ζ))
    (G : GateLibrary) (hA : H G ≤ binaryTetrahedralGroup.map projectivize) (a : lift G) :
    ∃ c : ℂ, compress (oddLogicalChargeInclusion B) (liftPower G n a)=c • 1 := by
  obtain ⟨P,j,hP⟩ := oddGauge_liftPower_tetrahedral hn G hA a
  let J₀ := oddEvenInclusion n
  let J := subspaceMatrix (oddLogicalChargeSpace hn ζ) B
  have hcomp : compress J₀ (liftPower G n a) = tensorZParityRestriction 0 (liftPower G n a) :=
    inclusionMatrix_compress (parityCoordinateEmbedding n 0) _
  have hBlock := parityRestriction_of_gauge_kronecker hn (liftPower G n a) P _ hP
  refine ⟨P 0 0*ζ^j,?_⟩
  calc
    _ = compress J (compress J₀ (liftPower G n a)) := by
      simp only [J,J₀,oddLogicalChargeInclusion,compress_apply,
        Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [hcomp,hBlock,map_smul,charge_subspace_scalar B j,smul_smul]

end
end AdditiveDichotomyRebuild.NativeTetrahedral
