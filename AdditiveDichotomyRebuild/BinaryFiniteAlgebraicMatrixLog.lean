import AdditiveDichotomyRebuild.BinaryFiniteAlgebraicMatrixLogTransport

/-! The actual fixed-matrix logarithm program for an arbitrary fixed finite
index type. Its byte output uses the existing cardinality-indexed codec;
correctness is stated after transport back to the original matrix indices
and in the genuine Euclidean operator norm. -/
namespace AdditiveDichotomyRebuild.BinaryFiniteAlgebraicMatrixLog
open ComputationalBitModel CollectiveConservation NativeLocalMatrixLog
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The fixed finite indexing is program data, independent of precision. -/
def indexEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
  reindexStarAlgEquiv (Fintype.equivFin ι)

def indexedMatrix (U : Matrix ι ι ℂ) :
    Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := indexEquiv ι U

theorem algebraic_indexedMatrix (U : Matrix ι ι ℂ) (hU : AlgebraicMatrix U) :
    AlgebraicMatrix (indexedMatrix U) := by
  intro i j
  exact hU ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)

/-- Interpret the returned integer matrix using the original finite indices. -/
def unindexedValue (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A : BinaryFixedComplexMatrix.Data (Fintype.card ι)) (m : ℕ) : Matrix ι ι ℂ :=
  (indexEquiv ι).symm (BinaryFixedComplexMatrix.matrixValue A m)

@[simp] theorem indexEquiv_unindexedValue (A : BinaryFixedComplexMatrix.Data (Fintype.card ι))
    (m : ℕ) : indexEquiv ι (unindexedValue ι A m) = BinaryFixedComplexMatrix.matrixValue A m :=
  (indexEquiv ι).apply_symm_apply _

theorem unindexedValue_apply (A : BinaryFixedComplexMatrix.Data (Fintype.card ι))
    (m : ℕ) (i j : ι) : unindexedValue ι A m i j =
      BinaryFixedComplexMatrix.matrixValue A m (Fintype.equivFin ι i) (Fintype.equivFin ι j) := rfl

theorem indexedMatrix_left_unitary (U : Matrix ι ι ℂ) (hleft : U.conjTranspose*U=1) :
    (indexedMatrix U).conjTranspose*indexedMatrix U=1 := by
  have h := congrArg (indexEquiv ι) hleft
  change indexEquiv ι (star U*U) = indexEquiv ι 1 at h
  change star (indexEquiv ι U)*indexEquiv ι U=1
  simpa only [map_mul,map_star,map_one] using h

theorem indexedMatrix_right_unitary (U : Matrix ι ι ℂ) (hright : U*U.conjTranspose=1) :
    indexedMatrix U*(indexedMatrix U).conjTranspose=1 := by
  have h := congrArg (indexEquiv ι) hright
  change indexEquiv ι (U*star U) = indexEquiv ι 1 at h
  change indexEquiv ι U*star (indexEquiv ι U)=1
  simpa only [map_mul,map_star,map_one] using h

theorem indexedMatrix_near_identity (U : Matrix ι ι ℂ)
    (hnear : operatorNorm (U-1) ≤ 1/2) : operatorNorm (indexedMatrix U-1) ≤ 1/2 := by
  have h := operatorNorm_reindex (Fintype.equivFin ι) (U-1)
  rw [map_sub,map_one] at h
  exact h.le.trans hnear

def algorithm (U : Matrix ι ι ℂ) (hU : AlgebraicMatrix U) : Binary → Binary :=
  BinaryFixedAlgebraicMatrixLog.algorithm (indexedMatrix U) (algebraic_indexedMatrix U hU)

theorem bitPolyTime_algorithm (U : Matrix ι ι ℂ) (hU : AlgebraicMatrix U) :
    BitPolyTime (algorithm U hU) := BinaryFixedAlgebraicMatrixLog.bitPolyTime_algorithm _ _

theorem algorithm_correct [Nonempty ι] (U : Matrix ι ι ℂ) (hU : AlgebraicMatrix U)
    (hleft : U.conjTranspose*U=1) (hright : U*U.conjTranspose=1)
    (hnear : operatorNorm (U-1) ≤ 1/2) (bits : Binary) :
    ∃ A : BinaryFixedComplexMatrix.Data (Fintype.card ι),
      algorithm U hU bits = (BinaryFixedComplexMatrix.matrixCodec (Fintype.card ι)).put A ∧
      operatorNorm (unindexedValue ι A
        (3*bits.length+FixedMatrixLogPrecision.coefficientExponent (Fintype.card ι)+12)-matrixLog U) ≤
          (2:ℝ)^(-(bits.length:ℤ)) := by
  let : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨A,hA,herror⟩ := BinaryFixedAlgebraicMatrixLog.algorithm_correct
    (indexedMatrix U) (algebraic_indexedMatrix U hU)
    (indexedMatrix_left_unitary U hleft) (indexedMatrix_right_unitary U hright)
    (indexedMatrix_near_identity U hnear) bits
  refine ⟨A,hA,?_⟩
  have hlog := matrixLog_reindex (Fintype.equivFin ι) U hleft hright hnear
  have hn := operatorNorm_reindex (Fintype.equivFin ι)
    (unindexedValue ι A (3*bits.length+FixedMatrixLogPrecision.coefficientExponent (Fintype.card ι)+12)-matrixLog U)
  change indexEquiv ι (matrixLog U) = matrixLog (indexedMatrix U) at hlog
  change operatorNorm (indexEquiv ι
      (unindexedValue ι A (3*bits.length+FixedMatrixLogPrecision.coefficientExponent (Fintype.card ι)+12)-matrixLog U)) =
    operatorNorm (unindexedValue ι A
      (3*bits.length+FixedMatrixLogPrecision.coefficientExponent (Fintype.card ι)+12)-matrixLog U) at hn
  rw [map_sub,indexEquiv_unindexedValue,hlog] at hn
  exact hn.ge.trans herror

/-- The caller supplies only the original algebraic unitary and its local
chart fact. Index transport, the log identity and norm preservation are
proved internally from the actual matrix star-algebra equivalence. -/
theorem exists_bitPolyTime_principal_log [Nonempty ι] (U : Matrix ι ι ℂ)
    (hU : AlgebraicMatrix U) (hleft : U.conjTranspose*U=1)
    (hright : U*U.conjTranspose=1) (hnear : operatorNorm (U-1) ≤ 1/2) :
    ∃ f : Binary → Binary, BitPolyTime f ∧ ∀ bits,
      ∃ A : BinaryFixedComplexMatrix.Data (Fintype.card ι),
        f bits = (BinaryFixedComplexMatrix.matrixCodec (Fintype.card ι)).put A ∧
        operatorNorm (unindexedValue ι A
          (3*bits.length+FixedMatrixLogPrecision.coefficientExponent (Fintype.card ι)+12)-matrixLog U) ≤
            (2:ℝ)^(-(bits.length:ℤ)) :=
  ⟨algorithm U hU,bitPolyTime_algorithm U hU,algorithm_correct U hU hleft hright hnear⟩

end
end AdditiveDichotomyRebuild.BinaryFiniteAlgebraicMatrixLog
