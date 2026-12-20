import AdditiveDichotomyRebuild.BellPhysicalPauliSpaces
import AdditiveDichotomyRebuild.BellNativeFormEquation

/-!
# Canonical Bell scalar kernel from conservation and local rigidity

The linearized adjoint equations determine a real unary subspace and
two complex collective observables. The structural hypotheses exclude
conservation and invariant real subspaces of the indicated types.
Jacobian injectivity is not assumed.
-/

namespace AdditiveDichotomyRebuild.BellCanonicalKernel

open BellProjectorTangentCore BellPauliVectorization BellPauliExcitation
open BellExcitationImage BellRealExcitationSpace BellPhysicalPauliSpaces BellNativeFormEquation
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {α : Type*} [Fintype α]

theorem outer_mul_right (R : Mat α) (v w : α → ℂ) :
    outer v w * R = outer v (R.conjTranspose.mulVec w) := by
  have he := congrArg Matrix.conjTranspose (mul_outer R.conjTranspose w v)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    outer_adjoint] using he

theorem fixed_column_of_commutes (R : Mat α) (v b : α → ℂ)
    (hv : pair v v = 1) (hRv : R.mulVec v = v)
    (hc : R * outer b v = outer b v * R) : R.mulVec b = b := by
  have he := congrArg (fun A : Mat α => A.mulVec v) hc
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRv, outer_mulVec,
    hv, one_smul] at he
  exact he

theorem adjoint_fixes_of_unitary [DecidableEq α] (R : Mat α) (v : α → ℂ)
    (hl : R.conjTranspose * R = 1) (hv : R.mulVec v = v) : R.conjTranspose.mulVec v = v := by
  calc
    _ = R.conjTranspose.mulVec (R.mulVec v) := by rw [hv]
    _ = (R.conjTranspose * R).mulVec v := Matrix.mulVec_mulVec _ _ _
    _ = v := by rw [hl, Matrix.one_mulVec]

theorem fixed_row_of_commutes [DecidableEq α] (R : Mat α) (v c : α → ℂ)
    (hl : R.conjTranspose * R = 1) (hr : R * R.conjTranspose = 1)
    (hv : pair v v = 1) (hRv : R.mulVec v = v)
    (hc : R * outer v c = outer v c * R) : R.mulVec c = c := by
  have he := congrArg Matrix.conjTranspose hc
  simp only [Matrix.conjTranspose_mul, outer_adjoint] at he
  have hfix := fixed_column_of_commutes R.conjTranspose v c hv
    (adjoint_fixes_of_unitary R v hl hRv) he.symm
  have he' := congrArg R.mulVec hfix
  rw [Matrix.mulVec_mulVec, hr, Matrix.one_mulVec] at he'
  exact he'.symm

theorem adjointCoordinates_adjoint {n : ℕ} (U : QubitMatrix n) :
    adjointCoordinates U.conjTranspose = (adjointCoordinates U).transpose := by
  ext p q
  simp only [adjointCoordinates, coefficient, conjugation, Matrix.conjTranspose_conjTranspose,
    Matrix.transpose_apply]
  calc
    _ = Matrix.trace ((basisMatrix p * U.conjTranspose) * (basisMatrix q * U)) := by
      simp only [mul_assoc]
    _ = Matrix.trace ((basisMatrix q * U) * (basisMatrix p * U.conjTranspose)) :=
      Matrix.trace_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

theorem adjointCoordinates_unitary {n : ℕ} (U : QubitMatrix n)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    (adjointCoordinates U).conjTranspose * adjointCoordinates U = 1 ∧
    adjointCoordinates U * (adjointCoordinates U).conjTranspose = 1 := by
  have he : (adjointCoordinates U).conjTranspose = adjointCoordinates U.conjTranspose := by
    rw [adjointCoordinates_adjoint]
    ext p q
    exact adjointCoordinates_real U q p
  rw [he]
  exact adjointCoordinates_inverse U hl hr

theorem projector_eq_localVacuum : (projector : Mat (Fin 4)) = outer localVacuum localVacuum :=
  projector_eq_outer

theorem tensorVector_localVacuum (n : ℕ) : tensorVector localVacuum n = globalVacuum n := by
  funext p
  by_cases hp : p = vacuumLabel n
  · subst p; simp [tensorVector, localVacuum, globalVacuum, vacuumLabel]
  · obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
      simpa only [vacuumLabel] using Function.ne_iff.mp hp
    rw [globalVacuum, if_neg hp]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [localVacuum, hi])

theorem localVacuum_normalized : pair localVacuum localVacuum = 1 := by simp [pair, localVacuum]

theorem canonical_projector_commutes {n : ℕ} (U : QubitMatrix n)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    adjointCoordinates U * tensorPower projector n = tensorPower projector n * adjointCoordinates U := by
  have hu := adjointCoordinates_unitary U hl hr
  have hf : (adjointCoordinates U).mulVec (tensorVector localVacuum n) =
      tensorVector localVacuum n := by
    rw [tensorVector_localVacuum]
    exact adjointCoordinates_fixes_vacuum U hr
  rw [projector_eq_localVacuum, tensorPower_outer, mul_outer, outer_mul_right,
    hf, adjoint_fixes_of_unitary _ _ hu.1 hf]

def bCoefficient (H : Mat (Fin 4)) : Fin 4 → ℂ := ((1 - projector) * H).mulVec localVacuum

def cCoefficient (H : Mat (Fin 4)) : Fin 4 → ℂ := bCoefficient H.conjTranspose

theorem lower_column_eq_outer (H : Mat (Fin 4)) :
    (1 - projector) * H * projector = outer (bCoefficient H) localVacuum := by
  conv_lhs => rhs; rw [projector_eq_localVacuum]
  rw [mul_outer]
  rfl

theorem upper_row_eq_outer (H : Mat (Fin 4)) :
    projector * H * (1 - projector) = outer localVacuum (cCoefficient H) := by
  have he := congrArg Matrix.conjTranspose (lower_column_eq_outer H.conjTranspose)
  have hp : (projector : Mat (Fin 4)).conjTranspose = projector := by
    rw [projector_eq_localVacuum, outer_hermitian]
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, hp, outer_adjoint, cCoefficient, mul_assoc] using he

theorem off_diagonal_collective_conservation {n : ℕ} (U : QubitMatrix n)
    (H : Mat (Fin 4)) (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (hlin : adjointCoordinates U * tangent projector n H =
      tangent projector n H * adjointCoordinates U) :
    U * physicalCollective (localEncode (bCoefficient H)) n =
      physicalCollective (localEncode (bCoefficient H)) n * U ∧
    U * physicalCollective (localEncode (cCoefficient H)) n =
      physicalCollective (localEncode (cCoefficient H)) n * U := by
  have hblocks := tangent_four_blocks_commute projector_idempotent H n (adjointCoordinates U)
    (canonical_projector_commutes U hl hr) hlin
  have hcol := hblocks.2.1
  have hrow := hblocks.2.2.1
  rw [lower_column_eq_outer, projector_eq_localVacuum, tangent_outer_right] at hcol
  rw [upper_row_eq_outer, projector_eq_localVacuum, tangent_outer_left] at hrow
  have hv : pair (tensorVector localVacuum n) (tensorVector localVacuum n) = 1 := by
    rw [pair_tensorVector, localVacuum_normalized, one_pow]
  have hf : (adjointCoordinates U).mulVec (tensorVector localVacuum n) = tensorVector localVacuum n := by
    rw [tensorVector_localVacuum]
    exact adjointCoordinates_fixes_vacuum U hr
  have hu := adjointCoordinates_unitary U hl hr
  exact ⟨physicalCollective_conserved_of_fixed U hl _
      (fixed_column_of_commutes _ _ _ hv hf hcol),
    physicalCollective_conserved_of_fixed U hl _
      (fixed_row_of_commutes _ _ _ hu.1 hu.2 hv hf hrow)⟩

theorem bCoefficient_zero_coordinate (H : Mat (Fin 4)) : bCoefficient H 0 = 0 := by
  rw [bCoefficient, ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, projector, eq_comm]

theorem canonical_scalar_kernel {J : Type*} (arity : J → ℕ)
    (U : (g : J) → QubitMatrix (arity g))
    (hl : ∀ g, (U g).conjTranspose * U g = 1) (hr : ∀ g, U g * (U g).conjTranspose = 1)
    (hconservation : ∀ Z : OneSitePauliAlgebra.UnaryMatrix, Matrix.trace Z = 0 →
      (∀ g, U g * physicalCollective Z (arity g) = physicalCollective Z (arity g) * U g) → Z = 0)
    (hrigidity : ∀ L : Submodule ℝ OneSitePauliAlgebra.UnaryMatrix, L ≠ ⊥ →
      (∀ P ∈ L, P.conjTranspose = P) → (∀ P ∈ L, Matrix.trace P = 0) →
      (∀ g, (physicalSiteSpace L (arity g)).map (physicalConjugation (U g)) =
        physicalSiteSpace L (arity g)) → False)
    (H : Mat (Fin 4))
    (hlin : ∀ g, adjointCoordinates (U g) * tangent projector (arity g) H =
      tangent projector (arity g) H * adjointCoordinates (U g)) :
    ∃ c : ℂ, H = c • projector := by
  have hM : lowerBlock H = 0 := by
    by_contra hm
    exact hrigidity (lowerUnarySpace H) (lowerUnarySpace_ne_bot H hm)
      (lowerUnarySpace_hermitian H) (lowerUnarySpace_traceless H)
      (fun g => lowerUnarySpace_native_invariant (U g) H (hl g) (hr g)
        (canonical_projector_commutes (U g) (hl g) (hr g)) (hlin g))
  have hc (g : J) := off_diagonal_collective_conservation (U g) H (hl g) (hr g) (hlin g)
  have hb0 : bCoefficient H = 0 := by
    apply localEncode_injective
    have he := hconservation (localEncode (bCoefficient H))
      (localEncode_trace_zero _ (bCoefficient_zero_coordinate H)) (fun g => (hc g).1)
    simpa [localEncode] using he
  have hc0 : cCoefficient H = 0 := by
    apply localEncode_injective
    have he := hconservation (localEncode (cCoefficient H))
      (localEncode_trace_zero _ (bCoefficient_zero_coordinate H.conjTranspose)) (fun g => (hc g).2)
    simpa [localEncode] using he
  have hcol : (1 - projector) * H * projector = 0 := by
    rw [lower_column_eq_outer, hb0]
    ext a b; simp [outer]
  have hrow : projector * H * (1 - projector) = 0 := by
    rw [upper_row_eq_outer, hc0]
    ext a b; simp [outer]
  have htop : projector * H * projector = pair localVacuum (H.mulVec localVacuum) • projector := by
    rw [projector_eq_localVacuum, outer_compression]
  have he := four_blocks_sum (projector : Mat (Fin 4)) H
  change _ + _ + _ + lowerBlock H = H at he
  rw [htop, hcol, hrow, hM, add_zero, add_zero, add_zero] at he
  exact ⟨_, he.symm⟩

end

end AdditiveDichotomyRebuild.BellCanonicalKernel
