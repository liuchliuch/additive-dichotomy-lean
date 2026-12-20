import AdditiveDichotomyRebuild.ActualTwoReplicaBulkExclusion
import AdditiveDichotomyRebuild.NativeAnnihilationIdentity
import AdditiveDichotomyRebuild.NativeBulkCoordinateTransport

/-! The actual native two-replica bulk criterion, through proved coordinate maps. -/
namespace AdditiveDichotomyRebuild.NativeTwoReplicaBulkExclusion

open scoped BigOperators Matrix Kronecker Topology
open GateSemantics ProjectiveTower ReplicaTensorEquations
open TensorMonomialReflection TensorFrameReflection NativePolynomialCommutantBridge
open NativeAnnihilationIdentity CoherentExcitationDecay PolynomialAnnihilationBridge
open TensorCoordinateRelabeling BulkPhysicalOverlap BulkTensorGeometry
open ActualTwoReplicaBulkExclusion NativeBulkCoordinateTransport ActualUnaryBulkExclusion
open RankOneSchmidtNeighborhood BulkReplicaCommutant BulkMatrixDensity BulkDensitySpectrum
open CoherentSphereResolution CoherentFiniteZeroCaps ArbitraryVacuumExcitationDecay Filter

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

/-- Original site-major bit words paired into the two actual replicas. -/
def nativeTwoWordEquiv (n : ℕ) : SiteBits n 2 ≃ GateSemantics.Bits n × GateSemantics.Bits n where
  toFun w := (fun i => w i 0, fun i => w i 1)
  invFun w := fun i => ![w.1 i, w.2 i]
  left_inv w := by funext i a; fin_cases a <;> rfl
  right_inv w := rfl

/-- The actual native matrix expressed in the physical two-replica basis. -/
def nativeTwoMatrixEquiv (n : ℕ) : SiteMatrix n 2 ≃ₗ[ℂ] TwoMatrix n :=
  Matrix.reindexLinearEquiv ℂ ℂ (nativeTwoWordEquiv n) (nativeTwoWordEquiv n)

theorem nativeTwoMatrixEquiv_apply (n : ℕ) (X : SiteMatrix n 2) :
    nativeTwoMatrixEquiv n X =
      reindex (nativeTwoWordEquiv n).symm (nativeTwoWordEquiv n).symm X := rfl

theorem nativeTwoMatrixEquiv_mul (n : ℕ) (X Y : SiteMatrix n 2) :
    nativeTwoMatrixEquiv n (X * Y) = nativeTwoMatrixEquiv n X * nativeTwoMatrixEquiv n Y :=
  reindex_mul _ _ _ _ _

/-- Native replication is exactly U ⊗ U after the explicit equivalence. -/
theorem nativeTwoMatrixEquiv_replicated (n : ℕ) (U : QubitMatrix n) :
    nativeTwoMatrixEquiv n (replicated 2 U) = U ⊗ₖ U := by
  ext y x
  change (∏ a : Fin 2, U (fun i => ![y.1 i, y.2 i] a)
    (fun i => ![x.1 i, x.2 i] a)) = U y.1 x.1 * U y.2 x.2
  simp [Fin.prod_univ_two]

/-- Full physical coefficients match the original tensor alphabet by an isometry. -/
theorem nativeTwoMatrixEquiv_coefficients (n : ℕ)
    (x : TensorHilbert n (GateSemantics.Bits 2 × GateSemantics.Bits 2)) :
    nativeTwoMatrixEquiv n (fun y z => x (fun i => (y i, z i))) =
      physicalMatrix n (tensorReindex n sourceTwoSiteEquiv x) := rfl

/-- Native matrix commutation is transported in both directions, coefficientwise. -/
theorem nativeTwo_commutation_iff (G : GateLibrary) (n : ℕ) (X : SiteMatrix n 2) :
    CommutesWithReplicatedWidthGroup G n 2 X ↔
      ∀ u : widthGroup G n,
        ((u.val : QubitMatrix n) ⊗ₖ (u.val : QubitMatrix n)) * nativeTwoMatrixEquiv n X =
          nativeTwoMatrixEquiv n X * ((u.val : QubitMatrix n) ⊗ₖ (u.val : QubitMatrix n)) := by
  rw [commutesWithReplicatedWidthGroup_iff]
  constructor
  · intro h u
    have he := congrArg (nativeTwoMatrixEquiv n) (h u.val u.property)
    simpa only [nativeTwoMatrixEquiv_mul, nativeTwoMatrixEquiv_replicated] using he
  · intro h u hu
    apply (nativeTwoMatrixEquiv n).injective
    simpa only [nativeTwoMatrixEquiv_mul, nativeTwoMatrixEquiv_replicated] using h ⟨u, hu⟩

/-- The original width group inclusion as an actual matrix monoid homomorphism. -/
def nativeWidthRepresentation (G : GateLibrary) (n : ℕ) : widthGroup G n →* QubitMatrix n where
  toFun u := u.val
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The actual native equations, only with their variables explicitly renamed. -/
def nativeTwoEquations (G : GateLibrary) (e : EquationIndex G 2) :
    MvPolynomial (Four (Fin 2)) ℂ :=
  MvPolynomial.rename sourceTwoSiteEquiv (tensorEquationPolynomial G 2 e)


/-- On the symmetric sector with four physical legs, the native
annihilation identity identifies the two-replica commutant with the
common kernel of the polynomial operators. -/
theorem nativeTwo_commonKernel (G : GateLibrary) :
    TwoReplicaCommonKernel (fun n g => nativeWidthRepresentation G n g) (nativeTwoEquations G) := by
  intro n x
  let x₀ := symmetricReindex n sourceTwoSiteEquiv.symm x
  have hx : symmetricReindex n sourceTwoSiteEquiv x₀ = x :=
    symmetricReindex_apply_symm n sourceTwoSiteEquiv x
  have hc := nativeTwo_commutation_iff G n
    (fun y z => x₀.val (fun i => (y i, z i)))
  rw [nativeTwoMatrixEquiv_coefficients] at hc
  have hm : physicalMatrix n (tensorReindex n sourceTwoSiteEquiv x₀.val) =
      physicalMatrix n x.val := congrArg (fun y => physicalMatrix n y.val) hx
  rw [hm] at hc
  refine hc.symm.trans ?_
  rw [← symmetricSector_kernels_iff_commutant G n 2 x₀]
  apply forall_congr'
  intro e
  have he := polynomial_kernel_reindex_iff n sourceTwoSiteEquiv
    (tensorEquationPolynomial G 2 e) x₀
  rw [hx] at he
  exact he.symm


variable {ι : Type*} [Fintype ι]

/-- Native t = 2 analytic bulk exclusion with the original gate equations,
original zero rays and Jacobians, and the actual invariant bulk subspace.
All native kernel and physical-coordinate hypotheses are now derived. -/
theorem native_analytic_bulk_twoReplica
    (G : GateLibrary)
    (B : ∀ n, Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n)))
    (hBinv : ∀ n, Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) (B n))
    (z : ι → EuclideanSpace ℂ (GateSemantics.Bits 2 × GateSemantics.Bits 2))
    (hzunit : ∀ i, ‖z i‖ = 1)
    (hzero : ∀ i e, MvPolynomial.eval (z i).ofLp (tensorEquationPolynomial G 2 e) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective (tensorEquationPolynomial G 2) (z i))
    (Y : Set (ComplexSphere (GateSemantics.Bits 2 × GateSemantics.Bits 2)))
    (hcover : ∀ a : ComplexSphere (GateSemantics.Bits 2 × GateSemantics.Bits 2),
      (∀ e, MvPolynomial.eval a.val.ofLp (tensorEquationPolynomial G 2 e) = 0) →
        a ∈ Y ∨ ∃ i, a ∈ phaseRay (z i))
    (hYrank : Y ⊆ rankOneLegLocus
      (fun leg : ReplicaLeg => sourceTwoSiteEquiv.trans (fourLegEquiv leg)))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n))),
      S ≤ B n → S ≠ ⊥ →
      Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop,
      compressedTwoMatrixCommutant (nativeWidthRepresentation G n) (orthogonalProjectionMatrix (B n)) =
        compressedTwoMatrixRaySpan n (orthogonalProjectionMatrix (B n))
          (fun i => coordinateReindex sourceTwoSiteEquiv (z i)) := by
  let e := sourceTwoSiteEquiv
  apply analytic_bulk_twoReplica (nativeWidthRepresentation G)
    (fun n u => (widthGroup_isUnitary u.property).1)
    (fun n u => (widthGroup_isUnitary u.property).2)
    (fun n σ => ⟨⟨physicalPermutationHom n σ, physicalPermutation_mem_widthGroup G σ⟩, rfl⟩)
    B hBinv (fun e : EquationIndex G 2 => G.arity e.1) (nativeTwoEquations G)
    (fun e => (tensorEquationPolynomial_isHomogeneous G 2 e).rename_isHomogeneous)
    (nativeTwo_commonKernel G) (fun i => coordinateReindex e (z i))
    (fun i => ((coordinateReindex e).norm_map (z i)).trans (hzunit i))
    (fun i j => by simpa only [nativeTwoEquations, e, eval_coordinateReindex] using hzero i j)
    (fun i => projectiveJacobian_reindex e (tensorEquationPolynomial G 2) (z i) (hjac i))
    ((sphereReindex e) '' Y) ?_ ?_ κ hκ hbulk
  · intro a ha
    let a₀ := (sphereReindex e).symm a
    have hae : sphereReindex e a₀ = a := (sphereReindex e).apply_symm_apply a
    have hz₀ : ∀ j, MvPolynomial.eval a₀.val.ofLp (tensorEquationPolynomial G 2 j) = 0 := by
      intro j
      have hj := ha j
      rw [← hae] at hj
      exact (eval_coordinateReindex e (tensorEquationPolynomial G 2 j) a₀.val).symm.trans hj
    rcases hcover a₀ hz₀ with hy | ⟨i, hi⟩
    · exact Or.inl ⟨a₀, hy, hae⟩
    · exact Or.inr ⟨i, hae ▸ (phaseRay_reindex_iff e (z i) a₀).mpr hi⟩
  · rintro a ⟨a₀, ha₀, rfl⟩
    exact (rankOneLegLocus_reindex_iff e (fun leg : ReplicaLeg => fourLegEquiv leg) a₀).mpr
      (hYrank ha₀)


/-- The original native compressed matrix commutant, in its original site basis. -/
def nativeCompressedCommutant (G : GateLibrary) (n : ℕ) (P : QubitMatrix n) :
    Submodule ℂ (SiteMatrix n 2) :=
  (compressedTwoMatrixCommutant (nativeWidthRepresentation G n) P).comap
    (nativeTwoMatrixEquiv n).toLinearMap

/-- Membership is exactly original native commutation and literal P^⊗2 support. -/
theorem mem_nativeCompressedCommutant (G : GateLibrary) (n : ℕ) (P : QubitMatrix n)
    (X : SiteMatrix n 2) : X ∈ nativeCompressedCommutant G n P ↔
      CommutesWithReplicatedWidthGroup G n 2 X ∧
      replicated 2 P * X = X ∧ X * replicated 2 P = X := by
  change ((∀ u : widthGroup G n,
      ((u.val : QubitMatrix n) ⊗ₖ (u.val : QubitMatrix n)) * nativeTwoMatrixEquiv n X =
        nativeTwoMatrixEquiv n X * ((u.val : QubitMatrix n) ⊗ₖ (u.val : QubitMatrix n))) ∧
      (P ⊗ₖ P) * nativeTwoMatrixEquiv n X = nativeTwoMatrixEquiv n X ∧
      nativeTwoMatrixEquiv n X * (P ⊗ₖ P) = nativeTwoMatrixEquiv n X) ↔ _
  rw [← nativeTwo_commutation_iff]
  have hl : (P ⊗ₖ P) * nativeTwoMatrixEquiv n X = nativeTwoMatrixEquiv n X ↔
      replicated 2 P * X = X := by
    rw [← nativeTwoMatrixEquiv_replicated, ← nativeTwoMatrixEquiv_mul]
    exact (nativeTwoMatrixEquiv n).injective.eq_iff
  have hr : nativeTwoMatrixEquiv n X * (P ⊗ₖ P) = nativeTwoMatrixEquiv n X ↔
      X * replicated 2 P = X := by
    rw [← nativeTwoMatrixEquiv_replicated, ← nativeTwoMatrixEquiv_mul]
    exact (nativeTwoMatrixEquiv n).injective.eq_iff
  rw [hl, hr]

/-- The source span of compressed n-fold powers in the original native matrix basis. -/
def nativeCompressedRaySpan (n : ℕ) (P : QubitMatrix n)
    (z : ι → EuclideanSpace ℂ (GateSemantics.Bits 2 × GateSemantics.Bits 2)) :
    Submodule ℂ (SiteMatrix n 2) :=
  Submodule.span ℂ (Set.range fun i => replicated 2 P *
    homogeneous (legMatrix (Equiv.refl _) (z i)) n * replicated 2 P)

/-- The coherent n-fold power has exactly the original native homogeneous matrix entries. -/
theorem nativeTwoMatrixEquiv_homogeneous (n : ℕ)
    (z : EuclideanSpace ℂ (GateSemantics.Bits 2 × GateSemantics.Bits 2)) :
    nativeTwoMatrixEquiv n (homogeneous (legMatrix (Equiv.refl _) z) n) =
      physicalMatrix n (coherentTensor n (coordinateReindex sourceTwoSiteEquiv z)) := rfl

/-- Both compressed spans match under the proved full matrix equivalence. -/
theorem map_nativeCompressedRaySpan (n : ℕ) (P : QubitMatrix n)
    (z : ι → EuclideanSpace ℂ (GateSemantics.Bits 2 × GateSemantics.Bits 2)) :
    (nativeCompressedRaySpan n P z).map (nativeTwoMatrixEquiv n).toLinearMap =
      compressedTwoMatrixRaySpan n P (fun i => coordinateReindex sourceTwoSiteEquiv (z i)) := by
  rw [nativeCompressedRaySpan, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℂ)
  apply congrArg Set.range
  funext i
  change nativeTwoMatrixEquiv n (replicated 2 P *
      homogeneous (legMatrix (Equiv.refl _) (z i)) n * replicated 2 P) = _
  rw [nativeTwoMatrixEquiv_mul, nativeTwoMatrixEquiv_mul,
    nativeTwoMatrixEquiv_replicated, nativeTwoMatrixEquiv_homogeneous]
  rfl

/-- The actual original native compressed commutant is exactly the displayed
span of compressed homogeneous powers. No common-kernel or coordinate oracle
is a hypothesis, and the literal native P^⊗2 support is retained. -/
theorem native_analytic_bulk_twoReplica_original_matrices
    (G : GateLibrary)
    (B : ∀ n, Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n)))
    (hBinv : ∀ n, Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) (B n))
    (z : ι → EuclideanSpace ℂ (GateSemantics.Bits 2 × GateSemantics.Bits 2))
    (hzunit : ∀ i, ‖z i‖ = 1)
    (hzero : ∀ i e, MvPolynomial.eval (z i).ofLp (tensorEquationPolynomial G 2 e) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective (tensorEquationPolynomial G 2) (z i))
    (Y : Set (ComplexSphere (GateSemantics.Bits 2 × GateSemantics.Bits 2)))
    (hcover : ∀ a : ComplexSphere (GateSemantics.Bits 2 × GateSemantics.Bits 2),
      (∀ e, MvPolynomial.eval a.val.ofLp (tensorEquationPolynomial G 2 e) = 0) →
        a ∈ Y ∨ ∃ i, a ∈ phaseRay (z i))
    (hYrank : Y ⊆ rankOneLegLocus
      (fun leg : ReplicaLeg => sourceTwoSiteEquiv.trans (fourLegEquiv leg)))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n))),
      S ≤ B n → S ≠ ⊥ →
      Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop,
      nativeCompressedCommutant G n (orthogonalProjectionMatrix (B n)) =
        nativeCompressedRaySpan n (orthogonalProjectionMatrix (B n)) z := by
  filter_upwards [native_analytic_bulk_twoReplica G B hBinv z hzunit hzero hjac Y hcover hYrank
    κ hκ hbulk] with n hn
  change (compressedTwoMatrixCommutant (nativeWidthRepresentation G n)
    (orthogonalProjectionMatrix (B n))).comap (nativeTwoMatrixEquiv n).toLinearMap = _
  rw [hn, ← map_nativeCompressedRaySpan]
  exact Submodule.comap_map_eq_of_injective (nativeTwoMatrixEquiv n).injective _


/-- Empty residual locus: all original native zero rays regular implies exact
compressed span equality without any bulk-dimension growth assumption. -/
theorem native_analytic_bulk_twoReplica_all_zeros_regular
    (G : GateLibrary)
    (B : ∀ n, Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n)))
    (hBinv : ∀ n, Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) (B n))
    (z : ι → EuclideanSpace ℂ (GateSemantics.Bits 2 × GateSemantics.Bits 2))
    (hzunit : ∀ i, ‖z i‖ = 1)
    (hzero : ∀ i e, MvPolynomial.eval (z i).ofLp (tensorEquationPolynomial G 2 e) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective (tensorEquationPolynomial G 2) (z i))
    (hcover : ∀ a : ComplexSphere (GateSemantics.Bits 2 × GateSemantics.Bits 2),
      (∀ e, MvPolynomial.eval a.val.ofLp (tensorEquationPolynomial G 2 e) = 0) →
        ∃ i, a ∈ phaseRay (z i)) :
    ∀ᶠ n in atTop,
      nativeCompressedCommutant G n (orthogonalProjectionMatrix (B n)) =
        nativeCompressedRaySpan n (orthogonalProjectionMatrix (B n)) z := by
  let e := sourceTwoSiteEquiv
  have ht := analytic_bulk_twoReplica_all_zeros_regular (nativeWidthRepresentation G)
    (fun n u => (widthGroup_isUnitary u.property).1)
    (fun n σ => ⟨⟨physicalPermutationHom n σ, physicalPermutation_mem_widthGroup G σ⟩, rfl⟩)
    B hBinv (fun e : EquationIndex G 2 => G.arity e.1) (nativeTwoEquations G)
    (fun e => (tensorEquationPolynomial_isHomogeneous G 2 e).rename_isHomogeneous)
    (nativeTwo_commonKernel G) (fun i => coordinateReindex e (z i))
    (fun i => ((coordinateReindex e).norm_map (z i)).trans (hzunit i))
    (fun i j => by simpa only [nativeTwoEquations, e, eval_coordinateReindex] using hzero i j)
    (fun i => projectiveJacobian_reindex e (tensorEquationPolynomial G 2) (z i) (hjac i))
  have hc : ∀ a : ComplexSphere (Four (Fin 2)),
      (∀ j, MvPolynomial.eval a.val.ofLp (nativeTwoEquations G j) = 0) →
        ∃ i, a ∈ phaseRay (coordinateReindex e (z i)) := by
    intro a ha
    let a₀ := (sphereReindex e).symm a
    have hae : sphereReindex e a₀ = a := (sphereReindex e).apply_symm_apply a
    have hz₀ : ∀ j, MvPolynomial.eval a₀.val.ofLp (tensorEquationPolynomial G 2 j) = 0 := by
      intro j
      have hj := ha j
      rw [← hae] at hj
      exact (eval_coordinateReindex e (tensorEquationPolynomial G 2 j) a₀.val).symm.trans hj
    obtain ⟨i, hi⟩ := hcover a₀ hz₀
    exact ⟨i, hae ▸ (phaseRay_reindex_iff e (z i) a₀).mpr hi⟩
  filter_upwards [ht hc] with n hn
  change (compressedTwoMatrixCommutant (nativeWidthRepresentation G n)
    (orthogonalProjectionMatrix (B n))).comap (nativeTwoMatrixEquiv n).toLinearMap = _
  rw [hn, ← map_nativeCompressedRaySpan]
  exact Submodule.comap_map_eq_of_injective (nativeTwoMatrixEquiv n).injective _

end
end AdditiveDichotomyRebuild.NativeTwoReplicaBulkExclusion
