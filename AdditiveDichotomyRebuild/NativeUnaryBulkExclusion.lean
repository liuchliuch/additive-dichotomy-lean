import AdditiveDichotomyRebuild.ActualUnaryBulkExclusion
import AdditiveDichotomyRebuild.NativeAnnihilationIdentity
import AdditiveDichotomyRebuild.NativeBulkCoordinateTransport
import AdditiveDichotomyRebuild.NativeCompressedRayOrthogonality

/-! The unary analytic bulk theorem for the literal native width group and
original equation polynomials. Every coordinate change below is explicit. -/
namespace AdditiveDichotomyRebuild.NativeUnaryBulkExclusion
open scoped BigOperators Matrix Topology
open GateSemantics ProjectiveTower ReplicaTensorEquations
open TensorMonomialReflection TensorFrameReflection SymmetricCommutantContractions
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open BulkTensorGeometry BulkUnaryOverlap BulkMatrixDensity BulkDensitySpectrum
open TensorCoordinateRelabeling NativeBulkCoordinateTransport
open NativePolynomialCommutantBridge NativeAnnihilationIdentity ActualUnaryBulkExclusion
open CoherentSphereResolution CoherentFiniteZeroCaps RankOneSchmidtNeighborhood
open ArbitraryVacuumExcitationDecay Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-- Evaluation of the single replica bit at every physical site. -/
def unarySiteBitsEquiv (n : ℕ) : SiteBits n 1 ≃ GateSemantics.Bits n :=
  wordReindex n bitsOneBit

/-- Literal native site-matrix to physical unary-matrix coordinates. -/
def unarySiteMatrixEquiv (n : ℕ) : SiteMatrix n 1 ≃ₗ[ℂ] QubitMatrix n :=
  matrixReindexLinearEquiv (unarySiteBitsEquiv n).symm

@[simp] theorem unarySiteMatrixEquiv_apply (n : ℕ) (X : SiteMatrix n 1)
    (y x : GateSemantics.Bits n) :
    unarySiteMatrixEquiv n X y x = X (fun i _ => y i) (fun i _ => x i) := rfl

theorem unarySiteMatrixEquiv_mul (n : ℕ) (X Y : SiteMatrix n 1) :
    unarySiteMatrixEquiv n (X * Y) = unarySiteMatrixEquiv n X * unarySiteMatrixEquiv n Y :=
  reindex_mul _ _ _ _ _

@[simp] theorem unarySiteMatrixEquiv_replicated (n : ℕ) (U : QubitMatrix n) :
    unarySiteMatrixEquiv n (replicated 1 U) = U := by
  ext y x
  simp [unarySiteMatrixEquiv_apply, replicated_apply]

/-- Native replicated commutation is exactly physical unary commutation. -/
theorem unary_commutant_iff (G : GateLibrary) (n : ℕ) (X : SiteMatrix n 1) :
    CommutesWithReplicatedWidthGroup G n 1 X ↔
      ∀ u : widthGroup G n,
        (u.val : QubitMatrix n) * unarySiteMatrixEquiv n X =
          unarySiteMatrixEquiv n X * (u.val : QubitMatrix n) := by
  rw [commutesWithReplicatedWidthGroup_iff]
  constructor
  · intro h u
    have hm := congrArg (unarySiteMatrixEquiv n) (h u.val u.property)
    simpa only [unarySiteMatrixEquiv_mul, unarySiteMatrixEquiv_replicated] using hm
  · intro h u hu
    apply (unarySiteMatrixEquiv n).injective
    simpa only [unarySiteMatrixEquiv_mul, unarySiteMatrixEquiv_replicated] using h ⟨u, hu⟩

/-- The original native sector, relabeled by the single-bit evaluation map. -/
theorem unary_sector_matrix (n : ℕ)
    (x : symmetricSector (α := GateSemantics.Bits 1 × GateSemantics.Bits 1) n) :
    unarySiteMatrixEquiv n (fun y z => x.val (fun i => (y i, z i))) =
      unaryPhysicalMatrix n (symmetricReindex n sourceUnarySiteEquiv x).val := rfl

/-- The actual defining representation of the native width group. -/
def widthRepresentation (G : GateLibrary) (n : ℕ) : widthGroup G n →* QubitMatrix n where
  toFun u := u.val.val
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem widthRepresentation_apply (G : GateLibrary) (n : ℕ)
    (u : widthGroup G n) : widthRepresentation G n u = (u.val : QubitMatrix n) := rfl

/-- The native annihilation identity gives the common kernel after
an explicit renaming of the original polynomials. -/
theorem native_unary_commonKernel (G : GateLibrary) :
    UnaryCommonKernel (fun n u => widthRepresentation G n u)
      (fun e => MvPolynomial.rename sourceUnarySiteEquiv (tensorEquationPolynomial G 1 e)) := by
  intro n x
  let y := symmetricReindex n sourceUnarySiteEquiv.symm x
  have hy : symmetricReindex n sourceUnarySiteEquiv y = x :=
    symmetricReindex_apply_symm n sourceUnarySiteEquiv x
  have hnative := symmetricSector_kernels_iff_commutant G n 1 y
  rw [unary_commutant_iff, unary_sector_matrix, hy] at hnative
  constructor
  · intro h e
    have hk := hnative.mpr h e
    have hr := (polynomial_kernel_reindex_iff n sourceUnarySiteEquiv
      (tensorEquationPolynomial G 1 e) y).mpr hk
    simpa only [hy] using hr
  · intro h
    apply hnative.mp
    intro e
    apply (polynomial_kernel_reindex_iff n sourceUnarySiteEquiv
      (tensorEquationPolynomial G 1 e) y).mp
    simpa only [hy] using h e


variable {ι : Type*} [Fintype ι]

/-- Original native coherent matrices, explicitly read in the physical
one-replica basis before compression. -/
def nativeUnaryCompressedRaySpan (n : ℕ) (P : QubitMatrix n)
    (z : ι → EuclideanSpace ℂ (GateSemantics.Bits 1 × GateSemantics.Bits 1)) :
    Submodule ℂ (QubitMatrix n) :=
  Submodule.span ℂ (Set.range fun i => P * unarySiteMatrixEquiv n
    (homogeneous (fun y x => z i (y, x)) n) * P)

/-- The displayed native ray span and the physical analytic span coincide
entry by entry; no ray-identification premise is used. -/
theorem nativeUnaryCompressedRaySpan_eq (n : ℕ) (P : QubitMatrix n)
    (z : ι → EuclideanSpace ℂ (GateSemantics.Bits 1 × GateSemantics.Bits 1)) :
    nativeUnaryCompressedRaySpan n P z =
      compressedMatrixRaySpan n P (fun i => coordinateReindex sourceUnarySiteEquiv (z i)) := rfl

/-- Native one-replica analytic bulk exclusion. Its only hypotheses are the
original zero geometry, an invariant actual bulk subspace, and the exponential
dimension bound. The native kernel, homogeneity, group unitarity, physical
permutations, projection support and coefficient transport are all derived. -/
theorem analytic_bulk_native_unary (G : GateLibrary)
    (B : ∀ n, Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n)))
    (hBinv : ∀ n, Invariant (fun u : widthGroup G n =>
      (flattening (widthRepresentation G n u)).toLinearMap) (B n))
    (z : ι → EuclideanSpace ℂ (GateSemantics.Bits 1 × GateSemantics.Bits 1))
    (hzunit : ∀ i, ‖z i‖ = 1)
    (hzero : ∀ i e, MvPolynomial.eval (z i).ofLp (tensorEquationPolynomial G 1 e) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective (tensorEquationPolynomial G 1) (z i))
    (Y : Set (ComplexSphere (GateSemantics.Bits 1 × GateSemantics.Bits 1)))
    (hcover : ∀ a : ComplexSphere (GateSemantics.Bits 1 × GateSemantics.Bits 1),
      (∀ e, MvPolynomial.eval a.val.ofLp (tensorEquationPolynomial G 1 e) = 0) →
        a ∈ Y ∨ ∃ i, a ∈ phaseRay (z i))
    (hYrank : Y ⊆ rankOneLegLocus (fun leg : UnaryLeg =>
      sourceUnarySiteEquiv.trans (unaryLegEquiv leg)))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n))),
      S ≤ B n → S ≠ ⊥ →
      Invariant (fun u : widthGroup G n => (flattening (widthRepresentation G n u)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop,
      compressedMatrixCommutant (fun u => widthRepresentation G n u)
          (orthogonalProjectionMatrix (B n)) =
        nativeUnaryCompressedRaySpan n (orthogonalProjectionMatrix (B n)) z := by
  let e := sourceUnarySiteEquiv
  let F := fun j => MvPolynomial.rename e (tensorEquationPolynomial G 1 j)
  let z' := fun i => coordinateReindex e (z i)
  let Y' := sphereReindex e '' Y
  have hcover' : ∀ a : ComplexSphere (Fin 2 × Fin 2),
      (∀ j, MvPolynomial.eval a.val.ofLp (F j) = 0) →
        a ∈ Y' ∨ ∃ i, a ∈ phaseRay (z' i) := by
    intro a ha
    let b := (sphereReindex e).symm a
    have hb : sphereReindex e b = a := (sphereReindex e).apply_symm_apply a
    have hbzero : ∀ j, MvPolynomial.eval b.val.ofLp (tensorEquationPolynomial G 1 j) = 0 := by
      intro j
      have h := ha j
      rw [← hb] at h
      exact (eval_coordinateReindex e (tensorEquationPolynomial G 1 j) b.val).symm.trans h
    rcases hcover b hbzero with hY | ⟨i, hi⟩
    · exact Or.inl ⟨b, hY, hb⟩
    · right
      exact ⟨i, hb ▸ (phaseRay_reindex_iff e (z i) b).mpr hi⟩
  have hYrank' : Y' ⊆ rankOneLegLocus (fun leg : UnaryLeg => unaryLegEquiv leg) := by
    rintro a ⟨b, hb, rfl⟩
    exact (rankOneLegLocus_reindex_iff e (fun leg : UnaryLeg => unaryLegEquiv leg) b).mpr
      (hYrank hb)
  have h := analytic_bulk_unary (widthRepresentation G)
    (fun n u => (widthGroup_isUnitary u.property).1)
    (fun n u => (widthGroup_isUnitary u.property).2)
    (fun n σ => ⟨⟨physicalPermutationHom n σ, physicalPermutation_mem_widthGroup G σ⟩, rfl⟩)
    B hBinv (fun j : EquationIndex G 1 => G.arity j.1) F
    (fun j => (tensorEquationPolynomial_isHomogeneous G 1 j).rename_isHomogeneous)
    (native_unary_commonKernel G) z'
    (fun i => (coordinateReindex e).norm_map (z i) |>.trans (hzunit i))
    (fun i j => (eval_coordinateReindex e (tensorEquationPolynomial G 1 j) (z i)).trans (hzero i j))
    (fun i => projectiveJacobian_reindex e (tensorEquationPolynomial G 1) (z i) (hjac i))
    Y' hcover' hYrank' κ hκ hbulk
  simpa only [nativeUnaryCompressedRaySpan_eq] using h


/-- The literal supported native commutant in site-major matrix indices. -/
def nativeCompressedCommutant (G : GateLibrary) (n : ℕ) (P : QubitMatrix n) :
    Submodule ℂ (SiteMatrix n 1) where
  carrier := {X | CommutesWithReplicatedWidthGroup G n 1 X ∧
    replicated 1 P * X = X ∧ X * replicated 1 P = X}
  zero_mem' := by simp [CommutesWithReplicatedWidthGroup]
  add_mem' := by
    rintro X Y ⟨hX, hXl, hXr⟩ ⟨hY, hYl, hYr⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      simp only [mul_add, add_mul, hX u hu, hY u hu]
    · simp only [mul_add, hXl, hYl]
    · simp only [add_mul, hXr, hYr]
  smul_mem' := by
    rintro c X ⟨hX, hXl, hXr⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      simp only [mul_smul_comm, smul_mul_assoc, hX u hu]
    · simp only [mul_smul_comm, hXl]
    · simp only [smul_mul_assoc, hXr]

/-- Literal native compression of the original homogeneous matrices. -/
def nativeCompressedRaySpan (n : ℕ) (P : QubitMatrix n)
    (z : ι → EuclideanSpace ℂ (GateSemantics.Bits 1 × GateSemantics.Bits 1)) :
    Submodule ℂ (SiteMatrix n 1) :=
  Submodule.span ℂ (Set.range fun i =>
    replicated 1 P * homogeneous (fun y x => z i (y, x)) n * replicated 1 P)

theorem nativeCompressedCommutant_eq_comap (G : GateLibrary) (n : ℕ) (P : QubitMatrix n) :
    nativeCompressedCommutant G n P =
      (compressedMatrixCommutant (fun u => widthRepresentation G n u) P).comap
        (unarySiteMatrixEquiv n).toLinearMap := by
  ext X
  change (CommutesWithReplicatedWidthGroup G n 1 X ∧ _ ∧ _) ↔
    (∀ u, widthRepresentation G n u * unarySiteMatrixEquiv n X =
      unarySiteMatrixEquiv n X * widthRepresentation G n u) ∧ _ ∧ _
  rw [unary_commutant_iff]
  have hl : replicated 1 P * X = X ↔ P * unarySiteMatrixEquiv n X = unarySiteMatrixEquiv n X := by
    rw [← (unarySiteMatrixEquiv n).injective.eq_iff]
    simp only [unarySiteMatrixEquiv_mul, unarySiteMatrixEquiv_replicated]
  have hr : X * replicated 1 P = X ↔ unarySiteMatrixEquiv n X * P = unarySiteMatrixEquiv n X := by
    rw [← (unarySiteMatrixEquiv n).injective.eq_iff]
    simp only [unarySiteMatrixEquiv_mul, unarySiteMatrixEquiv_replicated]
  exact and_congr Iff.rfl (and_congr hl hr)

theorem map_nativeCompressedCommutant (G : GateLibrary) (n : ℕ) (P : QubitMatrix n) :
    (nativeCompressedCommutant G n P).map (unarySiteMatrixEquiv n).toLinearMap =
      compressedMatrixCommutant (fun u => widthRepresentation G n u) P := by
  rw [nativeCompressedCommutant_eq_comap,
    Submodule.map_comap_eq_of_surjective (unarySiteMatrixEquiv n).surjective]

theorem map_nativeCompressedRaySpan (n : ℕ) (P : QubitMatrix n)
    (z : ι → EuclideanSpace ℂ (GateSemantics.Bits 1 × GateSemantics.Bits 1)) :
    (nativeCompressedRaySpan n P z).map (unarySiteMatrixEquiv n).toLinearMap =
      nativeUnaryCompressedRaySpan n P z := by
  rw [nativeCompressedRaySpan, nativeUnaryCompressedRaySpan,
    Submodule.map_span, ← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext i
  simp only [Function.comp_apply, LinearEquiv.coe_coe,
    unarySiteMatrixEquiv_mul, unarySiteMatrixEquiv_replicated]

/-- The same native bulk conclusion in the original `SiteMatrix n 1`
coordinates, with literal replicated projection and original homogeneous rays. -/
theorem analytic_bulk_native_unary_site (G : GateLibrary)
    (B : ∀ n, Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n)))
    (hBinv : ∀ n, Invariant (fun u : widthGroup G n =>
      (flattening (widthRepresentation G n u)).toLinearMap) (B n))
    (z : ι → EuclideanSpace ℂ (GateSemantics.Bits 1 × GateSemantics.Bits 1))
    (hzunit : ∀ i, ‖z i‖ = 1)
    (hzero : ∀ i e, MvPolynomial.eval (z i).ofLp (tensorEquationPolynomial G 1 e) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective (tensorEquationPolynomial G 1) (z i))
    (Y : Set (ComplexSphere (GateSemantics.Bits 1 × GateSemantics.Bits 1)))
    (hcover : ∀ a : ComplexSphere (GateSemantics.Bits 1 × GateSemantics.Bits 1),
      (∀ e, MvPolynomial.eval a.val.ofLp (tensorEquationPolynomial G 1 e) = 0) →
        a ∈ Y ∨ ∃ i, a ∈ phaseRay (z i))
    (hYrank : Y ⊆ rankOneLegLocus (fun leg : UnaryLeg =>
      sourceUnarySiteEquiv.trans (unaryLegEquiv leg)))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n))),
      S ≤ B n → S ≠ ⊥ →
      Invariant (fun u : widthGroup G n => (flattening (widthRepresentation G n u)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop,
      nativeCompressedCommutant G n (orthogonalProjectionMatrix (B n)) =
        nativeCompressedRaySpan n (orthogonalProjectionMatrix (B n)) z := by
  filter_upwards [analytic_bulk_native_unary G B hBinv z hzunit hzero hjac Y hcover hYrank κ hκ hbulk]
    with n hn
  apply Submodule.map_injective_of_injective (unarySiteMatrixEquiv n).injective
  simpa only [map_nativeCompressedCommutant, map_nativeCompressedRaySpan] using hn

end
end AdditiveDichotomyRebuild.NativeUnaryBulkExclusion
