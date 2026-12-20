import AdditiveDichotomyRebuild.SymmetricOccupationDimension
import AdditiveDichotomyRebuild.CoherentFrameOperator

/-! # Full coherent resolution from the actual invariant sphere measure

The frame operator has one eigenvalue on all unit coherent powers by
actual unitary covariance and the vacuum computation. Proved spanning
extends this to the actual symmetric sector. Trace and the proved exact
sector dimension determine the eigenvalue; no moment oracle is assumed.
-/
namespace AdditiveDichotomyRebuild.CoherentFullResolution
open CoherentExcitationDecay CoherentSphereResolution CoherentSphereMonomials
open PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open SymmetricCoherentSpanning SymmetricOccupationDimension
open UnitaryTensorTransport CoherentFrameOperator MeasureTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- The common eigenvalue is initially an actual diagonal sphere integral. -/
def vacuumMoment (n : ℕ) (a : α) : ℂ :=
  frameMatrix n (fun _ => a) (fun _ => a)

/-- Actual unitary covariance transports the vacuum eigenvalue to every unit pure power. -/
theorem frameAction_coherent_unit (n : ℕ) (a : α) (z : ComplexSphere α) :
    frameAction n (coherentTensor n z.val) = vacuumMoment n a • coherentTensor n z.val := by
  obtain ⟨U, hU⟩ := exists_unitary_vacuum a z.val (mem_sphere_zero_iff_norm.mp z.property)
  apply (tensorIsometry n (unitaryMatrix U) (unitaryMatrix_unitary U)).injective
  change tensorAction n (unitaryMatrix U) (frameAction n (coherentTensor n z.val)) =
    tensorAction n (unitaryMatrix U) (vacuumMoment n a • coherentTensor n z.val)
  rw [← frameAction_tensorAction, map_smul, tensorAction_coherent, unitaryMatrix_action]
  change frameAction n (coherentTensor n (U z.val)) =
    vacuumMoment n a • coherentTensor n (U z.val)
  rw [hU]
  exact frameAction_coherent_vacuum n a

/-- The actual frame has image in the actual symmetric sector. -/
def frameToSector (n : ℕ) : TensorHilbert n α →ₗ[ℂ] symmetricSector (α := α) n where
  toFun x := ⟨frameAction n x, frameAction_symmetric n x⟩
  map_add' x y := by apply Subtype.ext; exact (frameAction n).map_add _ _
  map_smul' c x := by apply Subtype.ext; exact (frameAction n).map_smul c _

def sectorFrame (n : ℕ) : Module.End ℂ (symmetricSector (α := α) n) :=
  (frameToSector n).comp (symmetricSector (α := α) n).subtype

/-- The frame is scalar on the symmetric sector, by proved unit-coherent spanning. -/
theorem sectorFrame_eq_scalar (n : ℕ) (a : α) :
    sectorFrame (α := α) n = vacuumMoment n a •
      (LinearMap.id : Module.End ℂ (symmetricSector (α := α) n)) := by
  apply LinearMap.ext_on_range (span_unit_symmetricCoherent (α := α) n)
  intro z
  apply Subtype.ext
  exact frameAction_coherent_unit n a z

/-- Cyclicity transfers the ambient trace to the symmetric-sector restriction. -/
theorem trace_sectorFrame (n : ℕ) :
    LinearMap.trace ℂ (symmetricSector (α := α) n) (sectorFrame n) = 1 := by
  have h := LinearMap.trace_comp_comm' (frameToSector (α := α) n)
    (symmetricSector (α := α) n).subtype
  have he : (symmetricSector (α := α) n).subtype.comp (frameToSector n) = frameAction n := by
    ext x w
    rfl
  rw [he, trace_frameAction] at h
  exact h.symm

lemma symmetricDimension_pos (n : ℕ) : 0 < symmetricDimension (α := α) n := by
  unfold symmetricDimension
  exact Nat.choose_pos (by omega)

/-- The actual eigenvalue is the inverse of the source's exact binomial dimension. -/
theorem vacuumMoment_eq_inv_dimension (n : ℕ) (a : α) :
    vacuumMoment n a = (symmetricDimension (α := α) n : ℂ)⁻¹ := by
  have h := trace_sectorFrame (α := α) n
  rw [sectorFrame_eq_scalar n a, map_smul, LinearMap.trace_id,
    finrank_symmetricSector_eq_dimension, smul_eq_mul] at h
  exact (mul_eq_one_iff_eq_inv₀ (by exact_mod_cast Nat.ne_of_gt (symmetricDimension_pos n))).mp h

/-- Full operator resolution on the actual symmetric Hilbert sector. -/
theorem frameAction_symmetric_scalar (n : ℕ) (x : TensorHilbert n α)
    (hx : IsSymmetric x) :
    frameAction n x = (symmetricDimension (α := α) n : ℂ)⁻¹ • x := by
  let a : α := Classical.arbitrary α
  have h := LinearMap.congr_fun (sectorFrame_eq_scalar n a) (⟨x, hx⟩ : symmetricSector n)
  have hh := congrArg Subtype.val h
  change frameAction n x = vacuumMoment n a • x at hh
  simpa only [vacuumMoment_eq_inv_dimension] using hh

/-- The manuscript's exact quadratic coherent-resolution identity, in every degree. -/
theorem coherent_resolution (n : ℕ) (x : TensorHilbert n α) (hx : IsSymmetric x) :
    (symmetricDimension (α := α) n : ℝ) *
      (∫ z : ComplexSphere α, ‖inner ℂ (coherentTensor n z.val) x‖ ^ 2 ∂sigma α) = ‖x‖ ^ 2 := by
  have h := inner_frameAction_self n x
  rw [frameAction_symmetric_scalar n x hx, inner_smul_right,
    inner_self_eq_norm_sq_to_K] at h
  have hd : (symmetricDimension (α := α) n : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (symmetricDimension_pos (α := α) n)
  apply Complex.ofReal_injective
  push_cast
  rw [← h]
  field_simp
  rfl

/-- The literal coherent density integrates to the actual tensor norm squared. -/
theorem integral_coherentDensity (n : ℕ) (x : TensorHilbert n α) (hx : IsSymmetric x) :
    (∫ z, coherentDensity n x z ∂sigma α) = ‖x‖ ^ 2 := by
  unfold coherentDensity
  rw [integral_const_mul]
  exact coherent_resolution n x hx

/-- The actual source coherent measure is a probability for every symmetric unit vector. -/
theorem coherentMeasure_isProbability (n : ℕ) (x : TensorHilbert n α)
    (hx : IsSymmetric x) (hunit : ‖x‖ = 1) :
    IsProbabilityMeasure (coherentMeasure n x) := by
  apply isProbabilityMeasure_iff.mpr
  rw [coherentMeasure_univ, integral_coherentDensity n x hx, hunit]
  norm_num

end
end AdditiveDichotomyRebuild.CoherentFullResolution
