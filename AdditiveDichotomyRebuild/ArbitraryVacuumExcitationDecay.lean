import AdditiveDichotomyRebuild.OriginalPolynomialExcitationDecay
import AdditiveDichotomyRebuild.PolynomialUnitaryTransport
import AdditiveDichotomyRebuild.PolynomialDirectionalDerivative

/-!
# Original polynomial decay at an arbitrary unit vacuum

The source-facing Jacobian condition is the actual derivative of the original
homogeneous constraints, injective on the Hilbert-orthogonal projective tangent.
The unitary, transformed polynomials, normalized kernels, and row budget are
all constructed in the proof. Constants are chosen before tensor width.
-/
namespace AdditiveDichotomyRebuild.ArbitraryVacuumExcitationDecay
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open UnitaryTensorTransport PolynomialUnitaryTransport PolynomialDirectionalDerivative
open HomogeneousChartReconstruction OriginalPolynomialExcitationDecay
open scoped BigOperators Matrix
noncomputable section
variable {α β ν : Type*} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν]

theorem eval_linearSubstitution (A : Matrix α α ℂ) (f : MvPolynomial α ℂ) (z : α → ℂ) :
    MvPolynomial.eval z (linearSubstitution A f) = MvPolynomial.eval (A *ᵥ z) f := by
  rw [linearSubstitution, eval_aeval]
  have h : (fun j => MvPolynomial.eval z (∑ k, A j k • MvPolynomial.X k)) = A *ᵥ z := by
    funext j
    simp [Matrix.mulVec, dotProduct]
  rw [h]

theorem derivativeAt_linearSubstitution (A : Matrix α α ℂ) (f : MvPolynomial α ℂ)
    (z v : α → ℂ) : derivativeAt (linearSubstitution A f) z v =
      derivativeAt f (A *ᵥ z) (A *ᵥ v) := by
  rw [linearSubstitution, derivativeAt_aeval]
  congr 1
  · funext j
    simp [Matrix.mulVec, dotProduct]
  · funext j
    simp [derivativeAt_sum, derivativeAt_smul, Matrix.mulVec, dotProduct]

theorem unitaryMatrix_symm_mul (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    unitaryMatrix U.symm * unitaryMatrix U = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  change (Matrix.toEuclideanLin (unitaryMatrix U.symm)).comp
    (Matrix.toEuclideanLin (unitaryMatrix U)) = LinearMap.id
  rw [unitaryMatrix_action, unitaryMatrix_action]
  apply LinearMap.ext
  intro z
  exact U.symm_apply_apply z

theorem coherentTensor_single (n : ℕ) (a₀ : α) :
    coherentTensor n (EuclideanSpace.single a₀ (1 : ℂ)) =
      EuclideanSpace.single (fun _ : Fin n => a₀) 1 := by
  ext w
  by_cases h : (fun _ : Fin n => a₀) = w
  · subst w
    simp [coherentTensor, PiLp.single_apply]
  · have hi : ∃ i, a₀ ≠ w i := by
      by_contra hn
      exact h (funext (fun i => by simpa using not_exists.mp hn i))
    obtain ⟨i, hi⟩ := hi
    simp only [PiLp.single_apply, if_neg (Ne.symm h)]
    change (∏ k, (EuclideanSpace.single a₀ (1 : ℂ)) (w k)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PiLp.single_apply, hi, Ne.symm hi])

/-- Actual projective tangent injectivity, with no coordinate Jacobian supplied. -/
def ProjectiveJacobianInjective (F : ν → MvPolynomial α ℂ) (z₀ : EuclideanSpace ℂ α) : Prop :=
  ∀ v : EuclideanSpace ℂ α, inner ℂ z₀ v = 0 →
    (∀ k, derivativeAt (F k) z₀.ofLp v.ofLp = 0) → v = 0

theorem unitary_vacuum_preimage
    (U : EuclideanSpace ℂ (Option β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option β))
    (z₀ : EuclideanSpace ℂ (Option β)) (hU : U z₀ = EuclideanSpace.single none 1) :
    unitaryMatrix U.symm *ᵥ vacuumPoint = z₀.ofLp := by
  have h := U.symm_apply_apply z₀
  rw [hU] at h
  have hh := congrArg WithLp.ofLp h
  have hvac : (EuclideanSpace.single none (1 : ℂ) : EuclideanSpace ℂ (Option β)).ofLp =
      vacuumPoint := by
    funext j
    cases j <;> simp [vacuumPoint, PiLp.single_apply]
  rw [← hvac]
  change (Matrix.toEuclideanLin (unitaryMatrix U.symm)
    (EuclideanSpace.single none 1)).ofLp = z₀.ofLp
  simpa only [unitaryMatrix_action, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] using hh

theorem transformed_chart_jacobian_injective
    (F : ν → MvPolynomial (Option β) ℂ) (z₀ : EuclideanSpace ℂ (Option β))
    (hjac : ProjectiveJacobianInjective F z₀)
    (U : EuclideanSpace ℂ (Option β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option β))
    (hU : U z₀ = EuclideanSpace.single none 1) :
    Function.Injective (PolynomialJacobianNormalForm.jacobianAtZero
      (fun k => chartRestriction (linearSubstitution (unitaryMatrix U.symm) (F k)))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let w : EuclideanSpace ℂ (Option β) := WithLp.toLp 2 (transverseDirection v)
  have horth : inner ℂ z₀ (U.symm w) = 0 := by
    rw [← U.inner_map_map z₀ (U.symm w), U.apply_symm_apply, hU,
      EuclideanSpace.inner_single_left]
    simp [w, transverseDirection]
  have hderiv : ∀ k, derivativeAt (F k) z₀.ofLp (U.symm w).ofLp = 0 := by
    intro k
    have hk := congrFun hv k
    change derivativeAt (chartRestriction (linearSubstitution (unitaryMatrix U.symm) (F k)))
      (fun _ => 0) v = 0 at hk
    rw [derivativeAt_chart, derivativeAt_linearSubstitution, unitary_vacuum_preimage U z₀ hU] at hk
    change derivativeAt (F k) z₀.ofLp
      (Matrix.toEuclideanLin (unitaryMatrix U.symm) w).ofLp = 0 at hk
    simpa only [unitaryMatrix_action, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] using hk
  have hw := hjac (U.symm w) horth hderiv
  have hw0 : w = 0 := by
    have hh := congrArg U hw
    simpa using hh
  funext j
  have hh := congrArg (fun x : EuclideanSpace ℂ (Option β) => x (some j)) hw0
  simpa [w, transverseDirection] using hh

theorem rotated_transverseMass
    (U : EuclideanSpace ℂ (Option β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option β))
    (z₀ z : EuclideanSpace ℂ (Option β))
    (hU : U z₀ = EuclideanSpace.single none 1) (hz : ‖z‖ = 1) :
    transverseMass none (U z) = 1 - ‖inner ℂ z₀ z‖ ^ 2 := by
  have hi := U.inner_map_map z₀ z
  rw [hU, EuclideanSpace.inner_single_left] at hi
  simp only [map_one, one_mul] at hi
  have hm := vacuum_add_transverseMass none (U z)
  rw [hi, U.norm_map, hz] at hm
  nlinarith

/-- Uniform fixed-cap exponential overlap decay from original homogeneous
polynomial kernels and the original projective tangent Jacobian at any unit vacuum. -/
theorem arbitrary_vacuum_fixed_cap_decay
    (d : ν → ℕ) (F : ν → MvPolynomial (Option β) ℂ)
    (hF : ∀ k, (F k).IsHomogeneous (d k))
    (z₀ : EuclideanSpace ℂ (Option β)) (hz₀ : ‖z₀‖ = 1)
    (hzero : ∀ k, MvPolynomial.eval z₀.ofLp (F k) = 0)
    (hjac : ProjectiveJacobianInjective F z₀) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (x : symmetricSector (α := Option β) N) (z : EuclideanSpace ℂ (Option β)),
        ‖x.val‖ = 1 → ‖z‖ = 1 →
        (∀ k, polynomialOperator (F k) (sectorEmbedding N x) = 0) →
        inner ℂ (coherentTensor N z₀) x.val = 0 →
        1 - ‖inner ℂ z₀ z‖ ^ 2 ≤ δ / 8 →
        ‖inner ℂ (coherentTensor N z) x.val‖ ^ 2 ≤ Real.exp (-c * N) := by
  obtain ⟨U, hU⟩ := exists_unitary_vacuum none z₀ hz₀
  let A := unitaryMatrix U
  let B := unitaryMatrix U.symm
  let F' : ν → MvPolynomial (Option β) ℂ := fun k => linearSubstitution B (F k)
  have hF' : ∀ k, (F' k).IsHomogeneous (d k) :=
    fun k => linearSubstitution_homogeneous B (d k) (F k) (hF k)
  have hzero' : ∀ k, MvPolynomial.eval vacuumPoint (F' k) = 0 := by
    intro k
    dsimp only [F', B]
    rw [eval_linearSubstitution, unitary_vacuum_preimage U z₀ hU]
    exact hzero k
  have hjac' := transformed_chart_jacobian_injective F z₀ hjac U hU
  obtain ⟨δ, c, hδ, hδ1, hc, N₀, hdecay⟩ :=
    homogeneous_constraints_fixed_cap_decay d F' hF' hzero' hjac'
  refine ⟨δ, c, hδ, hδ1, hc, N₀, ?_⟩
  intro N hN x z hx hz hker horth hcap
  have hx' : ‖(symmetricTensorAction N A x).val‖ = 1 := by
    exact (tensorAction_norm N A (unitaryMatrix_unitary U) x.val).trans hx
  have hker' : ∀ k, polynomialOperator (F' k)
      (sectorEmbedding N (symmetricTensorAction N A x)) = 0 := by
    intro k
    exact original_kernel_transport N A B (unitaryMatrix_symm_mul U) (F k) x (hker k)
  have horth' : inner ℂ (EuclideanSpace.single (fun _ : Fin N => none) 1)
      (symmetricTensorAction N A x).val = 0 := by
    have hh := coherent_overlap_transport N U z₀ x.val
    rw [hU, coherentTensor_single, horth] at hh
    exact hh
  have hcap' : transverseMass none (U z) ≤ δ / 8 := by
    rw [rotated_transverseMass U z₀ z hU hz]
    exact hcap
  have hh := hdecay N hN (symmetricTensorAction N A x) (U z)
    hx' ((U.norm_map z).trans hz) hker' horth' hcap'
  change ‖inner ℂ (coherentTensor N (U z)) (tensorAction N (unitaryMatrix U) x.val)‖ ^ 2 ≤ _ at hh
  rwa [coherent_overlap_transport] at hh

end
end AdditiveDichotomyRebuild.ArbitraryVacuumExcitationDecay
