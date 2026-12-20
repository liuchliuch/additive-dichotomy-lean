import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormAdjoint
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Two opposite rank-one weights interchanged by a genuine involution
cannot occur in an alternating invariant tensor. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix NativeExtraspecialOperatorBasis

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem rank_ne_one_of_skew (C : Mat ι) (hSkew : C.transpose = -C) :
    C.rank ≠ 1 := by
  classical
  intro hr
  have hzero (i : ι) : C i i = 0 := by
    have h := congrArg (fun M : Mat ι => M i i) hSkew
    change C i i = - C i i at h
    linear_combination (1 / 2 : ℂ) * h
  have hNz : C ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨i,j,h⟩ : ∃ i j, C i j ≠ 0 := by
    by_contra! hh
    exact hNz (Matrix.ext fun i j => hh i j)
  have hh : C j i = - C i j := congrArg (fun M : Mat ι => M i j) hSkew
  let e : Fin 2 → ι := ![i,j]
  let D := C.submatrix e e
  have hD : D.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change C i i*C j j-C i j*C j i ≠ 0
    rw [hzero i,hzero j,hh,zero_mul,zero_sub,mul_neg,neg_neg]
    exact mul_ne_zero h h
  have h₂ : 2 ≤ C.rank := by
    have hsub := Matrix.rank_submatrix_le C e e
    rwa [Matrix.rank_of_det_ne_zero hD,Fintype.card_fin] at hsub
  omega

/-- If an involution interchanges the two form-adjoint weight
projections, then the given invariant alternating tensor forces even
rank, hence excludes a rank-one projection. -/
theorem no_alternating_tensor_of_opposite_rank_one_weights
    (B U : MatUnit ι) (P Q : Mat ι)
    (hSkew : (B : Mat ι).transpose = -(B : Mat ι))
    (hPres : (U : Mat ι)*(B : Mat ι)*(U : Mat ι).transpose = (B : Mat ι))
    (hInv : U*U=1) (hAdj : formAdjoint B P = Q)
    (hSwap : (U : Mat ι)*Q = P*(U : Mat ι)) (hRank : P.rank = 1) : False := by
  let C := P*(U : Mat ι)*(B : Mat ι)
  have hU : (U : Mat ι)*(U : Mat ι) = 1 := congrArg Units.val hInv
  have hB : (B : Mat ι)*(U : Mat ι).transpose = (U : Mat ι)*(B : Mat ι) := by
    calc
      _ = (U : Mat ι)*((U : Mat ι)*(B : Mat ι)*(U : Mat ι).transpose) := by
        rw [← mul_assoc,← mul_assoc,hU,one_mul]
      _ = _ := by rw [hPres]
  have hm : (B : Mat ι)*P.transpose = Q*(B : Mat ι) := by
    have h := congrArg (fun M : Mat ι => M*(B : Mat ι)) hAdj
    rw [formAdjoint_apply,mul_assoc ((B:Mat ι)*P.transpose),Units.inv_mul,mul_one] at h
    exact h
  have hC : C.transpose = -C := by
    dsimp only [C]
    rw [Matrix.transpose_mul,Matrix.transpose_mul,hSkew,neg_mul,← mul_assoc,hB,
      mul_assoc,hm,← mul_assoc,hSwap]
  have hDet (V : MatUnit ι) : IsUnit (V : Mat ι).det :=
    Matrix.isUnits_det_units V
  have hRankC : C.rank = 1 := by
    dsimp only [C]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hDet B),
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hDet U),hRank]
  exact rank_ne_one_of_skew C hC hRankC

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
