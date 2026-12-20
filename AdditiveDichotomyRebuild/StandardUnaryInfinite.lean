import AdditiveDichotomyRebuild.StandardQuantumGateInverse
import AdditiveDichotomyRebuild.NativeEntryIntegrality
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! The actual one-wire H and T gates generate an infinite projective
group. The determinant of their product has order dividing eight. A
scalar power would therefore give an ordinary finite-order matrix whose
trace is integral, contrary to the explicit trace and determinant. -/
namespace AdditiveDichotomyRebuild.StandardUnaryInfinite

open GateSemantics MainDichotomySpecification StandardQuantumGateLibrary
open ProjectiveTower FiniteOrderScalarArithmetic NativeEntryIntegrality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private def tPhase : ℂ := (1 + Complex.I) * invSqrtTwo
private def inverseTPhase : ℂ := (1 - Complex.I) * invSqrtTwo

def unaryHT : UnaryMatrix := unaryH * unaryT

private theorem phase_mul_inverse : tPhase * inverseTPhase = 1 := by
  calc
    _ = (1-Complex.I^2)*invSqrtTwo^2 := by unfold tPhase inverseTPhase; ring
    _ = _ := by rw [Complex.I_sq,invSqrtTwo_sq]; norm_num

private theorem phase_add_inverse : tPhase + inverseTPhase = 2*invSqrtTwo := by
  unfold tPhase inverseTPhase
  ring

private theorem det_unaryT : unaryT.det = tPhase := by
  simp [Matrix.det_fin_two,unaryT,tPhase]

private theorem det_unaryH : unaryH.det = -1 := by
  rw [Matrix.det_fin_two]
  change invSqrtTwo*(-invSqrtTwo)-invSqrtTwo*invSqrtTwo = -1
  rw [show invSqrtTwo*(-invSqrtTwo)-invSqrtTwo*invSqrtTwo = -(2*invSqrtTwo^2) by ring,
    invSqrtTwo_sq]
  norm_num

private theorem phase_eighth : tPhase^8 = 1 := by
  have h := congrArg Matrix.det StandardQuantumGateInverse.unaryT_eighth
  simpa only [Matrix.det_pow,Matrix.det_one,det_unaryT] using h

private theorem inversePhase_eighth : inverseTPhase^8 = 1 := by
  have h := congrArg (fun z : ℂ => z^8) phase_mul_inverse
  simpa only [mul_pow,phase_eighth,one_mul,one_pow] using h

private theorem det_unaryHT : unaryHT.det = -tPhase := by
  rw [unaryHT,Matrix.det_mul,det_unaryH,det_unaryT,neg_one_mul]

theorem det_unaryHT_eighth : unaryHT.det^8 = 1 := by
  rw [det_unaryHT, show (-tPhase)^8 = tPhase^8 by rw [neg_pow]; norm_num]
  exact phase_eighth

private theorem trace_unaryHT : unaryHT.trace = invSqrtTwo*(1-tPhase) := by
  simp [unaryHT,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,unaryH,unaryT,tPhase,
    mul_add,sub_eq_add_neg]

/-- The explicit trace squared divided by the determinant, with its inverse
written as the finite-order scalar `-inverseTPhase`. -/
private theorem trace_sq_mul_inverse_det_unaryHT :
    unaryHT.trace^2 * (-inverseTPhase) = 1-invSqrtTwo := by
  rw [trace_unaryHT]
  calc
    _ = -(invSqrtTwo^2)*(inverseTPhase - 2*(tPhase*inverseTPhase) +
          tPhase*(tPhase*inverseTPhase)) := by ring
    _ = _ := by
      rw [invSqrtTwo_sq,phase_mul_inverse,mul_one,mul_one]
      linear_combination -(1/2 : ℂ) * phase_add_inverse

private theorem not_integral_half : ¬ IsIntegral ℤ (1/2 : ℂ) := by
  intro h
  have hq : (1/2:ℂ) ∈ Set.range (Rat.cast : ℚ → ℂ) := ⟨1/2, by norm_num⟩
  obtain ⟨z,hz⟩ := h.mem_range_ratCast_iff.mp hq
  have hz' : (z:ℂ) = 1/2 := hz
  have hd : ((2*z : ℤ) : ℂ) = 1 := by push_cast; rw [hz']; norm_num
  have hd' : 2*z = 1 := by exact_mod_cast hd
  omega

/-- A projective period would already produce an ordinary matrix period:
the scalar's sixteenth power is forced to be one by the determinant. -/
theorem unaryHT_pow_ne_scalar {m : ℕ} (hm : 0 < m) (z : ℂ) :
    unaryHT^m ≠ z • (1 : UnaryMatrix) := by
  intro hp
  have hdet : z^2 = unaryHT.det^m := by
    have h := congrArg Matrix.det hp
    rw [Matrix.det_pow,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin] at h
    exact h.symm
  have hz : z^16 = 1 := by
    calc
      z^16 = (z^2)^8 := by rw [← pow_mul]
      _ = 1 := by rw [hdet,pow_right_comm,det_unaryHT_eighth,one_pow]
  have hperiod : unaryHT^(m*16) = 1 := by
    rw [pow_mul,hp,smul_pow,one_pow,hz,one_smul]
  have hTrace := isIntegral_matrix_trace_of_pow_eq_one (Nat.mul_pos hm (by decide : 0 < 16)) hperiod
  have hPhase : IsIntegral ℤ inverseTPhase := isIntegral_of_pow_eq_one (by decide) inversePhase_eighth
  have hInvSqrt : IsIntegral ℤ (1-invSqrtTwo) := by
    rw [← trace_sq_mul_inverse_det_unaryHT]
    exact (hTrace.pow 2).mul hPhase.neg
  have hInvSqrt' := (isIntegral_one : IsIntegral ℤ (1:ℂ)).sub hInvSqrt
  rw [sub_sub_cancel] at hInvSqrt'
  exact not_integral_half (invSqrtTwo_sq ▸ hInvSqrt'.pow 2)

def hadamardApplication : GateApplication standardLibrary 1 where
  gate := ⟨0,by decide⟩
  placement := by
    change Placement 1 1
    exact Function.Embedding.refl (Fin 1)

def tApplication : GateApplication standardLibrary 1 where
  gate := ⟨1,by decide⟩
  placement := by
    change Placement 1 1
    exact Function.Embedding.refl (Fin 1)

def unaryReindex : UnaryMatrix ≃ₐ[ℂ] QubitMatrix 1 :=
  Matrix.reindexAlgEquiv ℂ ℂ oneBitEquiv.symm

@[simp] theorem hadamardApplication_matrix : hadamardApplication.matrix = unaryReindex unaryH := by
  change place (Function.Embedding.refl (Fin 1)) (unaryH.submatrix oneBitEquiv oneBitEquiv) =
    unaryH.submatrix oneBitEquiv oneBitEquiv
  exact place_refl (unaryH.submatrix oneBitEquiv oneBitEquiv)

@[simp] theorem tApplication_matrix : tApplication.matrix = unaryReindex unaryT := by
  change place (Function.Embedding.refl (Fin 1)) (unaryT.submatrix oneBitEquiv oneBitEquiv) =
    unaryT.submatrix oneBitEquiv oneBitEquiv
  exact place_refl (unaryT.submatrix oneBitEquiv oneBitEquiv)

def nativeHT : AmbientGroup 1 := nativeGateUnit hadamardApplication * nativeGateUnit tApplication

theorem nativeHT_mem_nativeWidthGroup : nativeHT ∈ nativeWidthGroup standardLibrary 1 :=
  (nativeWidthGroup standardLibrary 1).mul_mem (nativeGateUnit_mem_nativeWidthGroup _)
    (nativeGateUnit_mem_nativeWidthGroup _)

private theorem nativeHT_val : (nativeHT : QubitMatrix 1) = unaryReindex unaryHT := by
  simp only [nativeHT,Units.val_mul,nativeGateUnit_val,hadamardApplication_matrix,tApplication_matrix,
    unaryHT,map_mul]

theorem nativeHT_not_isOfFinOrder : ¬ IsOfFinOrder (projectivize 1 nativeHT) := by
  intro h
  let m := orderOf (projectivize 1 nativeHT)
  have hm : 0 < m := h.orderOf_pos
  have hp : projectivize 1 (nativeHT^m) = 1 := by
    rw [map_pow,pow_orderOf_eq_one]
  obtain ⟨z,hz⟩ := (projectivize_eq_one_iff _).mp hp
  have hpow : unaryHT^m = (z:ℂ) • (1:UnaryMatrix) := by
    apply unaryReindex.injective
    simpa only [Units.val_pow_eq_pow_val,nativeHT_val,map_pow,map_smul,map_one] using hz
  exact unaryHT_pow_ne_scalar hm (z:ℂ) hpow

private theorem not_finite_of_mem {H : Subgroup (ProjectiveAmbientGroup 1)}
    (hmem : projectivize 1 nativeHT ∈ H) : ¬ Finite H := by
  intro hH
  let : Finite H := hH
  let u : H := ⟨projectivize 1 nativeHT,hmem⟩
  apply nativeHT_not_isOfFinOrder
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf u, orderOf_pos u, ?_⟩
  have hu : H.subtype u = projectivize 1 nativeHT := rfl
  simpa only [map_pow,map_one,hu] using congrArg H.subtype (pow_orderOf_eq_one u)

theorem not_finite_nativeProjectiveWidthGroup :
    ¬ Finite (nativeProjectiveWidthGroup standardLibrary 1) :=
  not_finite_of_mem ⟨nativeHT,nativeHT_mem_nativeWidthGroup,rfl⟩

theorem not_finite_projectiveWidthGroup : ¬ Finite (projectiveWidthGroup standardLibrary 1) :=
  not_finite_of_mem (projectivize_mem_widthGroup
    (nativeWidthGroup_le_widthGroup _ _ nativeHT_mem_nativeWidthGroup))

theorem hasInfiniteProjectiveWidth : HasInfiniteProjectiveWidth standardLibrary :=
  ⟨1,not_finite_projectiveWidthGroup⟩

end
end AdditiveDichotomyRebuild.StandardUnaryInfinite
