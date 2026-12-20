import AdditiveDichotomyRebuild.CoherentSphereMonomials
import AdditiveDichotomyRebuild.UnitaryTensorTransport
import AdditiveDichotomyRebuild.ArbitraryVacuumExcitationDecay

/-!
# The actual integrated coherent frame operator

The matrix entries are integrals of literal ordered-word coherent coordinates
against the constructed Haar-cone probability measure. Covariance, the vacuum
eigenvector, and trace normalization are derived, not assumed.
-/
namespace AdditiveDichotomyRebuild.CoherentFrameOperator
open CoherentExcitationDecay CoherentSphereResolution CoherentSphereMonomials
open PolynomialExcitationRecurrence PolynomialAnnihilationBridge UnitaryTensorTransport
open MeasureTheory
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Literal integrated rank-one matrix on ordered-word Euclidean coordinates. -/
def frameMatrix (n : ℕ) : Matrix (Fin n → α) (Fin n → α) ℂ := fun u v =>
  ∫ z : ComplexSphere α,
    coherentTensor n z.val u * star (coherentTensor n z.val v) ∂sigma α

/-- The corresponding actual Euclidean linear operator. -/
def frameAction (n : ℕ) : TensorHilbert n α →ₗ[ℂ] TensorHilbert n α :=
  Matrix.toEuclideanLin (frameMatrix n)

@[simp] theorem frameAction_apply (n : ℕ) (x : TensorHilbert n α) (u : Fin n → α) :
    frameAction n x u = ∑ v, frameMatrix n u v * x v := rfl

lemma continuous_coherentCoordinate (n : ℕ) (u : Fin n → α) :
    Continuous (fun z : ComplexSphere α => coherentTensor n z.val u) :=
  (EuclideanSpace.proj u).continuous.comp (continuous_coherentTensor n)

lemma integrable_frameEntry (n : ℕ) (u v : Fin n → α) :
    Integrable (fun z : ComplexSphere α =>
      coherentTensor n z.val u * star (coherentTensor n z.val v)) (sigma α) :=
  ((continuous_coherentCoordinate n u).mul (continuous_coherentCoordinate n v).star).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integrable_frameIntegrand (n : ℕ) (x : TensorHilbert n α) :
    Integrable (fun z : ComplexSphere α =>
      inner ℂ (coherentTensor n z.val) x • coherentTensor n z.val) (sigma α) := by
  have hc : Continuous (fun z : ComplexSphere α => inner ℂ (coherentTensor n z.val) x) :=
    (continuous_coherentTensor n).inner continuous_const
  exact (hc.smul (continuous_coherentTensor n)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The coordinate matrix really is the Bochner integral of rank-one operators applied to x. -/
theorem frameAction_eq_integral (n : ℕ) (x : TensorHilbert n α) :
    frameAction n x = ∫ z : ComplexSphere α,
      inner ℂ (coherentTensor n z.val) x • coherentTensor n z.val ∂sigma α := by
  ext u
  have hi := (EuclideanSpace.proj u).integral_comp_comm (integrable_frameIntegrand n x)
  change (∫ z : ComplexSphere α,
      (inner ℂ (coherentTensor n z.val) x • coherentTensor n z.val) u ∂sigma α) =
      (∫ z : ComplexSphere α,
      inner ℂ (coherentTensor n z.val) x • coherentTensor n z.val ∂sigma α) u at hi
  rw [← hi, frameAction_apply]
  simp only [frameMatrix, ← integral_mul_const]
  rw [← integral_finsetSum _ (fun v _ => (integrable_frameEntry n u v).mul_const (x v))]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Pi.star_apply]
  ring

/-- Integration retains the actual permutation symmetry of each coherent vector. -/
theorem frameAction_symmetric (n : ℕ) (x : TensorHilbert n α) :
    IsSymmetric (frameAction n x) := by
  intro τ u
  simp only [frameAction_apply, frameMatrix, coherentTensor_symmetric]

/-- Actual unitary covariance, from change of variables in the constructed measure. -/
theorem frameAction_tensorAction (n : ℕ)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (x : TensorHilbert n α) :
    frameAction n (tensorAction n (unitaryMatrix U) x) =
      tensorAction n (unitaryMatrix U) (frameAction n x) := by
  rw [frameAction_eq_integral, frameAction_eq_integral]
  have hc := (sigma_unitarilyInvariant U).integral_comp
    (sphereHomeomorph _ (unitaryAsReal U)).measurableEmbedding
    (fun z : ComplexSphere α =>
      inner ℂ (coherentTensor n z.val) (tensorAction n (unitaryMatrix U) x) •
        coherentTensor n z.val)
  rw [← hc]
  simp only [sphereHomeomorph_coe, unitaryAsReal_apply, coherent_overlap_transport]
  have hcoh (z : ComplexSphere α) : coherentTensor n (U z.val) =
      tensorAction n (unitaryMatrix U) (coherentTensor n z.val) := by
    simp [tensorAction_coherent]
  simp_rw [hcoh, ← map_smul]
  exact (tensorIsometry n (unitaryMatrix U) (unitaryMatrix_unitary U)).integral_comp_comm _

/-- All off-occupation entries vanish in the actual frame matrix. -/
theorem frameMatrix_eq_zero (n : ℕ) (u v : Fin n → α)
    (huv : wordOccupation u ≠ wordOccupation v) : frameMatrix n u v = 0 := by
  unfold frameMatrix
  simp_rw [mul_comm (coherentTensor n _ u)]
  exact integral_coherentTensor_cross_eq_zero n v u (Ne.symm huv)

/-- The constant word is the only word having its occupation vector. -/
theorem wordOccupation_constant_eq_iff (n : ℕ) (a₀ : α) (u : Fin n → α) :
    wordOccupation u = wordOccupation (fun _ : Fin n => a₀) ↔ u = fun _ => a₀ := by
  constructor
  · intro h
    funext i
    by_contra hi
    have hz : wordOccupation u (u i) = 0 := by
      rw [h]
      simp [wordOccupation, Ne.symm hi]
    have hp : 0 < wordOccupation u (u i) :=
      Finset.card_pos.mpr ⟨i, by simp [wordOccupation]⟩
    omega
  · rintro rfl
    rfl

/-- The coordinate vacuum is an eigenvector, proved from off-occupation vanishing. -/
theorem frameAction_coherent_vacuum (n : ℕ) (a₀ : α) :
    frameAction n (coherentTensor n (EuclideanSpace.single a₀ 1)) =
      frameMatrix n (fun _ => a₀) (fun _ => a₀) •
        coherentTensor n (EuclideanSpace.single a₀ 1) := by
  rw [ArbitraryVacuumExcitationDecay.coherentTensor_single]
  ext u
  simp only [frameAction_apply, PiLp.single_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hu : u = fun _ => a₀
  · subst u
    simp
  · simp only [hu, ite_false, mul_zero]
    exact frameMatrix_eq_zero n u _ (fun h => hu ((wordOccupation_constant_eq_iff n a₀ u).mp h))

/-- The actual matrix trace equals one, using the unit norm of each coherent vector. -/
theorem trace_frameMatrix (n : ℕ) : Matrix.trace (frameMatrix (α := α) n) = 1 := by
  change (∑ w, ∫ z : ComplexSphere α,
    coherentTensor n z.val w * star (coherentTensor n z.val w) ∂sigma α) = 1
  simp_rw [mul_comm _ (star _), complex_star_mul_self, integral_complex_ofReal]
  rw [← Complex.ofReal_sum, sum_integral_coherentTensor_diagonal]
  rfl

/-- Trace one for the actual Euclidean operator, rather than a proxy matrix. -/
theorem trace_frameAction (n : ℕ) :
    LinearMap.trace ℂ (TensorHilbert n α) (frameAction n) = 1 := by
  rw [frameAction, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq,
    trace_frameMatrix]

/-- The quadratic form of the integrated frame is the actual coherent-overlap moment. -/
theorem inner_frameAction_self (n : ℕ) (x : TensorHilbert n α) :
    inner ℂ x (frameAction n x) =
      ((∫ z : ComplexSphere α, ‖inner ℂ (coherentTensor n z.val) x‖ ^ 2 ∂sigma α) : ℝ) := by
  rw [frameAction_eq_integral, ← integral_inner (integrable_frameIntegrand n x),
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [inner_smul_right, ← inner_conj_symm x (coherentTensor n z.val)]
  rw [mul_comm]
  exact complex_star_mul_self _

/-- Matrix commutation for the literal tensor-product coordinate matrix. -/
theorem frameMatrix_tensorMatrix_commute (n : ℕ)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    frameMatrix n * tensorMatrix n (unitaryMatrix U) =
      tensorMatrix n (unitaryMatrix U) * frameMatrix n := by
  apply Matrix.toEuclideanLin.injective
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  change (frameAction n).comp (tensorAction n (unitaryMatrix U)) =
    (tensorAction n (unitaryMatrix U)).comp (frameAction n)
  apply LinearMap.ext
  intro x
  exact frameAction_tensorAction n U x

/-- Genuine unitary conjugation covariance of the integrated rank-one matrix. -/
theorem frameMatrix_unitary_covariance (n : ℕ)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    tensorMatrix n (unitaryMatrix U) * frameMatrix n *
        (tensorMatrix n (unitaryMatrix U)).conjTranspose = frameMatrix n := by
  rw [← frameMatrix_tensorMatrix_commute, Matrix.mul_assoc,
    mul_eq_one_comm.mp (tensorMatrix_unitary n (unitaryMatrix U) (unitaryMatrix_unitary U)),
    Matrix.mul_one]

end
end AdditiveDichotomyRebuild.CoherentFrameOperator
