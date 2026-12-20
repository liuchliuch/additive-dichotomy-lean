import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixCoordinates
import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixRescale
import AdditiveDichotomyRebuild.NativeFixedMatrixGramError
import AdditiveDichotomyRebuild.NativeWordGramComputationSource

/-! Source perturbation for the actual common-precision trace-coordinate
program. All coefficients are explicit fixed data; the source, matrix
approximations and the input normalization error remain visible. -/
namespace AdditiveDichotomyRebuild.NativeWordCoordinateComputation
open NativeLocalMatrixLog NativeFixedMatrixGramError FixedMatrixLogPrecision
open BinaryFixedComplexMatrix NativeWordBracketCoordinates
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def sourceColumn {D r : ℕ} (E : Fin r → Matrix (Fin D) (Fin D) ℂ)
    (X : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => if j.val=0 then ((Matrix.trace ((E i).conjTranspose*X)).re:ℂ) else 0

def sourceTarget {D r : ℕ} (Γ : Matrix (Fin r) (Fin r) ℂ)
    (E : Fin r → Matrix (Fin D) (Fin D) ℂ) (X : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin r) (Fin r) ℂ := Γ*sourceColumn E X

def coordinateErrorCoefficient (D r : ℕ) (g R : ℝ) : ℝ :=
  2*(r:ℝ)^3+2*(g+1)*(r:ℝ)^2*(D:ℝ)^2+
    (r:ℝ)^2*traceBound (Fin D)*((g+1)*(R+6*(D:ℝ)^2)+2*R)

theorem sourceColumn_norm_le {D r : ℕ} (E : Fin r → Matrix (Fin D) (Fin D) ℂ)
    (X : Matrix (Fin D) (Fin D) ℂ) (R : ℝ) (hE : ∀ i, ‖E i‖ ≤ 2) (hX : ‖X‖ ≤ R) :
    ‖sourceColumn E X‖ ≤ 2*(r:ℝ)^2*traceBound (Fin D)*R := by
  have hR : 0 ≤ R := (norm_nonneg X).trans hX
  have ht := (traceBound_pos (ι := Fin D)).le
  have he (i j : Fin r) : ‖sourceColumn E X i j‖ ≤ 2*traceBound (Fin D)*R := by
    by_cases h : j.val=0
    · simp only [sourceColumn,h,ite_true,Complex.norm_real,Real.norm_eq_abs]
      have hm : ‖(E i).conjTranspose*X‖ ≤ 2*R := by
        apply (norm_mul_le _ _).trans
        rw [show ‖(E i).conjTranspose‖=‖E i‖ from norm_star _]
        exact mul_le_mul (hE i) hX (norm_nonneg _) (by norm_num)
      apply (Complex.abs_re_le_norm _).trans
      have h := (norm_trace_le ((E i).conjTranspose*X)).trans (mul_le_mul_of_nonneg_left hm ht)
      convert h using 1
      ring
    · simp only [sourceColumn,h,ite_false,norm_zero]
      positivity
  have h := NativeFixedMatrixEntryError.operatorNorm_sub_le_of_fin_entries r
    (sourceColumn E X) 0 (2*traceBound (Fin D)*R)
    (fun i j => by simpa only [Matrix.zero_apply,sub_zero] using he i j)
  rw [sub_zero] at h
  change ‖sourceColumn E X‖ ≤ _ at h
  convert h using 1
  ring

theorem traceColumnTarget_source_error {D r : ℕ}
    (E : Fin r → Matrix (Fin D) (Fin D) ℂ) (X : Matrix (Fin D) (Fin D) ℂ)
    (Fn : Fin r → Data D) (Xn : Data D) (M : ℕ) (R ε : ℝ)
    (hE : ∀ i, ‖E i‖ ≤ 2) (hX : ‖X‖ ≤ R)
    (hFerror : ∀ i, ‖matrixValue (Fn i) M-E i‖ ≤ ε)
    (hXerror : ‖matrixValue Xn M-X‖ ≤ 2*(D:ℝ)^2*ε) (hε : 0 ≤ ε) (hεone : ε ≤ 1) :
    ‖traceColumnTarget Fn Xn M-sourceColumn E X‖ ≤
      (r:ℝ)^2*traceBound (Fin D)*(R+6*(D:ℝ)^2)*ε := by
  have hR : 0 ≤ R := (norm_nonneg X).trans hX
  have ht := (traceBound_pos (ι := Fin D)).le
  have hXnum : ‖matrixValue Xn M‖ ≤ R+2*(D:ℝ)^2 := by
    have ha := norm_add_le (matrixValue Xn M-X) X
    rw [sub_add_cancel] at ha
    have hb := mul_le_mul_of_nonneg_left hεone (by positivity : 0 ≤ 2*(D:ℝ)^2)
    linarith
  have he (i j : Fin r) : ‖traceColumnTarget Fn Xn M i j-sourceColumn E X i j‖ ≤
      traceBound (Fin D)*(R+6*(D:ℝ)^2)*ε := by
    by_cases h : j.val=0
    · simp only [traceColumnTarget,sourceColumn,h,ite_true]
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      have hs := real_trace_inner_error (matrixValue (Fn i) M) (matrixValue Xn M) (E i) X
      have h1 := mul_le_mul (hFerror i) hXnum (norm_nonneg _) hε
      have h2 := mul_le_mul (hE i) hXerror (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      have hh := hs.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) ht)
      convert hh using 1
      ring
    · simp only [traceColumnTarget,sourceColumn,h,ite_false,sub_self,norm_zero]
      positivity
  have h := NativeFixedMatrixEntryError.operatorNorm_sub_le_of_fin_entries r
    (traceColumnTarget Fn Xn M) (sourceColumn E X) (traceBound (Fin D)*(R+6*(D:ℝ)^2)*ε) he
  change ‖traceColumnTarget Fn Xn M-sourceColumn E X‖ ≤ _ at h
  convert h using 1
  ring

theorem coordinatesData_source_error {D r : ℕ}
    (Γ : Matrix (Fin r) (Fin r) ℂ) (E : Fin r → Matrix (Fin D) (Fin D) ℂ)
    (X : Matrix (Fin D) (Fin D) ℂ) (Γn : Data r) (Fn : Fin r → Data D) (Xn : Data D)
    (M : ℕ) (R ε : ℝ) (hE : ∀ i, ‖E i‖ ≤ 2) (hX : ‖X‖ ≤ R)
    (hΓerror : ‖matrixValue Γn M-Γ‖ ≤ ε) (hFerror : ∀ i, ‖matrixValue (Fn i) M-E i‖ ≤ ε)
    (hXerror : ‖matrixValue Xn M-X‖ ≤ 2*(D:ℝ)^2*ε)
    (hδ : δ M ≤ ε) (hεone : ε ≤ 1) :
    operatorNorm (matrixValue (coordinatesData Γn Fn Xn M) M-sourceTarget Γ E X) ≤
      coordinateErrorCoefficient D r ‖Γ‖ R*ε := by
  have hε : 0 ≤ ε := (by unfold δ; positivity : 0 ≤ δ M).trans hδ
  let G := ‖Γ‖+1
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hΓnum : ‖matrixValue Γn M‖ ≤ G := by
    have h := norm_add_le (matrixValue Γn M-Γ) Γ
    rw [sub_add_cancel] at h
    dsimp [G]
    linarith
  have hcolumn := sourceColumn_norm_le E X R hE hX
  have hclose := traceColumnTarget_source_error E X Fn Xn M R ε hE hX hFerror hXerror hε hεone
  have hp : ‖coordinatesTarget Γn Fn Xn M-sourceTarget Γ E X‖ ≤
      (r:ℝ)^2*traceBound (Fin D)*(G*(R+6*(D:ℝ)^2)+2*R)*ε := by
    have he : coordinatesTarget Γn Fn Xn M-sourceTarget Γ E X =
        matrixValue Γn M*(traceColumnTarget Fn Xn M-sourceColumn E X)+
          (matrixValue Γn M-Γ)*sourceColumn E X := by
      unfold coordinatesTarget sourceTarget
      noncomm_ring
    rw [he]
    apply (norm_add_le _ _).trans
    have h1 := (norm_mul_le (matrixValue Γn M) (traceColumnTarget Fn Xn M-sourceColumn E X)).trans
      (mul_le_mul hΓnum hclose (norm_nonneg _) hG)
    have h2 := (norm_mul_le (matrixValue Γn M-Γ) (sourceColumn E X)).trans
      (mul_le_mul hΓerror hcolumn (norm_nonneg _) hε)
    convert add_le_add h1 h2 using 1
    ring
  have hr := coordinatesData_operator_error Γn Fn Xn M
  have hd1 : 2*(r:ℝ)^3/(2:ℝ)^M ≤ 2*(r:ℝ)^3*ε := by
    simpa only [δ,mul_one_div] using mul_le_mul_of_nonneg_left hδ
      (by positivity : 0 ≤ 2*(r:ℝ)^3)
  have hd2 : 2*(r:ℝ)^2*(D:ℝ)^2/(2:ℝ)^M ≤ 2*(r:ℝ)^2*(D:ℝ)^2*ε := by
    simpa only [δ,mul_one_div] using mul_le_mul_of_nonneg_left hδ
      (by positivity : 0 ≤ 2*(r:ℝ)^2*(D:ℝ)^2)
  have hr' : ‖matrixValue (coordinatesData Γn Fn Xn M) M-coordinatesTarget Γn Fn Xn M‖ ≤
      (2*(r:ℝ)^3+2*G*(r:ℝ)^2*(D:ℝ)^2)*ε := by
    have hh := add_le_add hd1 (mul_le_mul hΓnum hd2 (by positivity) hG)
    calc
      _ ≤ 2*(r:ℝ)^3*ε+G*(2*(r:ℝ)^2*(D:ℝ)^2*ε) := hr.trans hh
      _ = (2*(r:ℝ)^3+2*G*(r:ℝ)^2*(D:ℝ)^2)*ε := by ring
  change ‖matrixValue (coordinatesData Γn Fn Xn M) M-sourceTarget Γ E X‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (coordinatesTarget Γn Fn Xn M) _).trans
  have h := add_le_add hr' hp
  unfold coordinateErrorCoefficient
  dsimp [G] at h
  convert h using 1
  ring

open GateSemantics PositiveWordSubstitution NativeWordGramComputation
open BinaryFiniteAlgebraicMatrixLog

/-- The literal mapped inverse real Gram matrix gives exactly the original
word-bracket coordinate in the first output column. This identity does not
require nonsingularity: both sides use the same nonsingular-inverse value. -/
theorem sourceTarget_original_apply {G : GateLibrary} {n r : ℕ}
    (u v : Fin r → SignedWord G n) (Y : QubitMatrix n) (i j : Fin r) :
    sourceTarget (((realGram u v)⁻¹).map (algebraMap ℝ ℂ)) (indexedBracketFamily u v)
      (indexedMatrix Y) i j =
      if j.val=0 then (gramCoordinate (fun k => wordLogBracket (u k) (v k)) Y i:ℂ) else 0 := by
  by_cases h : j.val=0
  · simp only [sourceTarget,Matrix.mul_apply,sourceColumn,h,ite_true,indexedBracketFamily,
      indexedMatrix_adjoint_mul,trace_indexedMatrix,Matrix.map_apply,gramCoordinate,realGram,
      Complex.ofReal_sum,Complex.ofReal_mul]
    rfl
  · simp only [sourceTarget,Matrix.mul_apply,sourceColumn,h,ite_false,mul_zero,Finset.sum_const_zero]

/-- A coordinate of the genuine Euclidean matrix operator is bounded by
its operator norm, by applying it to the corresponding unit basis vector. -/
theorem norm_matrix_entry_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    ‖A i j‖ ≤ operatorNorm A := by
  let v : EuclideanSpace ℂ (Fin r) := EuclideanSpace.single j (1:ℂ)
  have he : (matrixOperator A v) i = A i j := by
    change Matrix.mulVec A (Pi.single j (1:ℂ)) i=A i j
    simp
  calc
    ‖A i j‖ = ‖(matrixOperator A v) i‖ := congrArg norm he.symm
    _ ≤ ‖matrixOperator A v‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖matrixOperator A‖*‖v‖ := (matrixOperator A).le_opNorm v
    _ = operatorNorm A := by simp [v,EuclideanSpace.single,PiLp.norm_single,operatorNorm]

end
end AdditiveDichotomyRebuild.NativeWordCoordinateComputation
