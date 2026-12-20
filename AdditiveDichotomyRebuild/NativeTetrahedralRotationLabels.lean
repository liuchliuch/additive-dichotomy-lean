import AdditiveDichotomyRebuild.NativeTetrahedralPerfectLift
import AdditiveDichotomyRebuild.NativeCanonicalWeilCentralizer
import AdditiveDichotomyRebuild.NativeCanonicalPauliFrame
import AdditiveDichotomyRebuild.BulkMultiplicityOccurrence

/-! The actual tetrahedral rotation is fixed-point-free on nontrivial
binary Pauli labels. Its negative is the order-three scalar used by the
ordinary cubic Weil lift. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower PauliSamplingCoordinates PauliNormalForm TensorFrameReflection
open NativeCanonicalPauliFrame NativeCanonicalWeilTypes NativeCanonicalWeilCentralizer
open NativePauliNormalizerTrace NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped Matrix BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem mask_square {n : ℕ} (x : BinaryMask n) : x*x = 1 := by
  apply BinaryMask.ext
  change xorBits x.bits x.bits = zeroBits n
  simp

def tetrahedralCycleLabels (n : ℕ) : MulAut (BinaryLabel n) where
  toFun p := (p.1*p.2,p.1)
  invFun p := (p.2,p.1*p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · change (p.1 * p.2) * p.1 = p.2
      rw [mul_comm p.1 p.2,mul_assoc,mask_square,mul_one]
  right_inv p := by
    apply Prod.ext
    · change p.2 * (p.1*p.2) = p.1
      rw [mul_comm p.1 p.2,← mul_assoc,mask_square,one_mul]
    · rfl
  map_mul' p q := by
    apply Prod.ext
    · change (p.1*q.1)*(p.2*q.2) = (p.1*p.2)*(q.1*q.2)
      ac_rfl
    · rfl

theorem tetrahedralCycleLabels_fixedFree {n : ℕ} (p : BinaryLabel n)
    (hp : tetrahedralCycleLabels n p = p) : p = 1 := by
  have he := congrArg Prod.fst hp
  change p.1*p.2 = p.1 at he
  have hz : p.2 = 1 := mul_left_cancel (he.trans (mul_one p.1).symm)
  have hx : p.1 = p.2 := congrArg Prod.snd hp
  exact Prod.ext (hx.trans hz) hz

private theorem rotated_maskLabel {n : ℕ} (p : BinaryLabel n) :
    maskLabel (tetrahedralCycleLabels n p).1.bits (tetrahedralCycleLabels n p).2.bits =
      labelCycle n (maskLabel p.1.bits p.2.bits) := by
  funext i
  change maskLabel (xorBits p.1.bits p.2.bits) p.1.bits i =
    axisCycle (maskLabel p.1.bits p.2.bits i)
  rcases bit_eq_zero_or_one (p.1.bits i) with hx | hx <;>
    rcases bit_eq_zero_or_one (p.2.bits i) with hz | hz <;>
    simp [maskLabel, xorBits, xorBit, flipBit, hx, hz, axisCycle, Equiv.swap_apply_def]

theorem collectiveRotation_realizes_tetrahedralCycleLabels (n : ℕ) :
    RealizesAction (standardSystem n) (collectiveRotationUnit n) (tetrahedralCycleLabels n) := by
  apply (realizesAction_iff _ _ _).mpr
  intro p
  let q := tetrahedralCycleLabels n p
  let a := maskLabel p.1.bits p.2.bits
  let b := maskLabel q.1.bits q.2.bits
  have hcycle : b = labelCycle n a := rotated_maskLabel p
  let c : ℂˣ := Units.mk0 (pauliPhase b / pauliPhase a)
    (div_ne_zero (pauliPhase_ne_zero b) (pauliPhase_ne_zero a))
  change project (collectiveRotationUnit n * standardRepresentative p * (collectiveRotationUnit n)⁻¹) =
    project (standardRepresentative q)
  apply (project_eq_iff _ _).mpr
  refine ⟨c,Units.ext ?_⟩
  change collectiveRotation n * normalMatrix 1 p.1.bits p.2.bits * (collectiveRotation n).conjTranspose =
    c.val • (1 : QubitMatrix n) * normalMatrix 1 q.1.bits q.2.bits
  rw [normalMatrix_eq_scalar_pauli, normalMatrix_eq_scalar_pauli,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, one_mul, smul_smul,
    rotation_pauli_conjugation, ← hcycle]
  congr 1
  change (1 : ℂ) / pauliPhase a = (pauliPhase b / pauliPhase a) * (1 / pauliPhase b)
  field_simp [pauliPhase_ne_zero a,pauliPhase_ne_zero b]

theorem rotation_trace_one : Matrix.trace rotation = 1 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  apply Complex.ext <;>
    norm_num [rotation, Matrix.one_apply, pauliX, pauliY, pauliZ, Complex.mul_re,
      Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem rotation_square : rotation^2 = rotation - 1 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [rotation, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two,
      pauliX, pauliY, pauliZ, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.normSq_apply]

def cubicRotation : UnaryMatrix := -rotation

theorem cubicRotation_unitary : IsUnitary cubicRotation := by
  constructor
  · simpa [cubicRotation] using (mul_eq_one_comm.mp rotation_mul_adjoint)
  · simpa [cubicRotation] using rotation_mul_adjoint

theorem cubicRotation_cube : cubicRotation^3 = 1 := by
  have h : rotation^3 = -1 := by
    calc
      rotation^3 = rotation^2 * rotation := pow_succ _ _
      _ = (rotation - 1) * rotation := by rw [rotation_square]
      _ = rotation^2 - rotation := by rw [sub_mul,one_mul,pow_two]
      _ = -1 := by rw [rotation_square, sub_right_comm, sub_self, zero_sub]
  calc
    cubicRotation^3 = -(rotation^3) := by simp [cubicRotation, pow_succ]
    _ = 1 := by rw [h,neg_neg]

theorem cubicRotation_trace : Matrix.trace cubicRotation = -1 := by
  rw [cubicRotation, Matrix.trace_neg, rotation_trace_one]

theorem project_cubicRotation_eq_rotation (n : ℕ) :
    project (collectiveUnit cubicRotation n cubicRotation_unitary) = project (collectiveRotationUnit n) := by
  apply (project_eq_iff _ _).mpr
  let c : ℂˣ := Units.mk0 ((-1 : ℂ)^n) (pow_ne_zero n (by norm_num))
  refine ⟨c,Units.ext ?_⟩
  change tensorPower (-rotation) n = (-1 : ℂ)^n • (1 : QubitMatrix n) * tensorPower rotation n
  rw [Matrix.smul_mul,one_mul, ← neg_one_smul ℂ rotation,
    BulkMultiplicityOccurrence.tensorPower_smul]

theorem collectiveCubicRotation_realizes_tetrahedralCycleLabels (n : ℕ) :
    RealizesAction (standardSystem n) (collectiveUnit cubicRotation n cubicRotation_unitary)
      (tetrahedralCycleLabels n) := by
  apply (realizesAction_iff _ _ _).mpr
  rw [project_cubicRotation_eq_rotation]
  exact (realizesAction_iff _ _ _).mp (collectiveRotation_realizes_tetrahedralCycleLabels n)

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
