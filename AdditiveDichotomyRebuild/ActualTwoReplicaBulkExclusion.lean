import AdditiveDichotomyRebuild.ActualUnaryBulkExclusion
import AdditiveDichotomyRebuild.NativeCompressedRayOrthogonality

/-!
# Actual two-replica analytic bulk exclusion

Literal two-copy matrices and the projection P ⊗ P are used throughout.
The common-kernel equivalence is the original source hypothesis, not an
assumed native coefficient identity. This module asserts t = 2 only.
-/
namespace AdditiveDichotomyRebuild.ActualTwoReplicaBulkExclusion

open scoped BigOperators Matrix Kronecker Topology
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open PolynomialEnergyCommutator PolynomialAdjointWordRepresentation
open BulkTensorGeometry BulkPhysicalOverlap BulkReplicaCommutant BulkMatrixDensity BulkDensitySpectrum
open RankOneSchmidtNeighborhood CoherentSphereResolution CoherentFiniteZeroCaps
open ArbitraryVacuumExcitationDecay BulkLocalizationContradiction
open GateSemantics ProjectiveTower Filter CompressedRayOrthogonality ReplicaTensorEquations
open ActualUnaryBulkExclusion

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

abbrev TwoMatrix (n : ℕ) := Matrix (GateSemantics.Bits n × GateSemantics.Bits n)
  (GateSemantics.Bits n × GateSemantics.Bits n) ℂ

/-- Literal matrix coefficients in the four-leg physical alphabet. -/
def twoMatrixEquiv (n : ℕ) : TensorHilbert n (Four (Fin 2)) ≃ₗ[ℂ] TwoMatrix n :=
  legMatrixLinearEquiv (fourWordEquiv n)

@[simp] theorem twoMatrixEquiv_apply (n : ℕ) (x : TensorHilbert n (Four (Fin 2))) :
    twoMatrixEquiv n x = physicalMatrix n x := rfl

/-- Two physical permutations are the actual permutation on paired bit words. -/
theorem physicalPermutation_kronecker {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    physicalPermutation σ ⊗ₖ physicalPermutation σ =
      basisPermutation (Equiv.prodCongr (wireAction σ) (wireAction σ)) := by
  ext y x
  simp only [physicalPermutation, basisPermutation]
  by_cases h1 : y.1 = wireAction σ x.1 <;>
    by_cases h2 : y.2 = wireAction σ x.2 <;> simp [ProjectiveTower.permutationMatrix, h1, h2, Prod.ext_iff]

/-- Actual diagonal wire permutations force symmetry of all four coefficients. -/
theorem symmetric_of_commutes_wirePermutations (n : ℕ)
    (x : TensorHilbert n (Four (Fin 2)))
    (hx : ∀ σ : Equiv.Perm (Fin n),
      (physicalPermutation σ ⊗ₖ physicalPermutation σ) * physicalMatrix n x =
        physicalMatrix n x * (physicalPermutation σ ⊗ₖ physicalPermutation σ)) :
    IsSymmetric x := by
  intro σ w
  let y : GateSemantics.Bits n × GateSemantics.Bits n :=
    (fun i => (w i).1.1, fun i => (w i).1.2)
  let z : GateSemantics.Bits n × GateSemantics.Bits n :=
    (fun i => (w i).2.1, fun i => (w i).2.2)
  let e := Equiv.prodCongr (wireAction σ) (wireAction σ)
  have h := congrArg (fun M : TwoMatrix n => M y (e.symm z)) (hx σ)
  rw [physicalPermutation_kronecker, basisPermutation_left, basisPermutation_right] at h
  simpa [physicalMatrix, legMatrix, fourWordEquiv, wireAction, y, z, e,
    Function.comp_def] using h

/-- The actual two-copy commutant, extended by zero off B ⊗ B. -/
def compressedTwoMatrixCommutant {G : Type*} {n : ℕ}
    (U : G → QubitMatrix n) (P : QubitMatrix n) : Submodule ℂ (TwoMatrix n) where
  carrier := {X | (∀ g, (U g ⊗ₖ U g) * X = X * (U g ⊗ₖ U g)) ∧
    (P ⊗ₖ P) * X = X ∧ X * (P ⊗ₖ P) = X}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hX, hXl, hXr⟩ ⟨hY, hYl, hYr⟩
    refine ⟨fun g => ?_, ?_, ?_⟩
    · simp only [mul_add, add_mul, hX g, hY g]
    · simp only [mul_add, hXl, hYl]
    · simp only [add_mul, hXr, hYr]
  smul_mem' := by
    rintro c X ⟨hX, hXl, hXr⟩
    refine ⟨fun g => ?_, ?_, ?_⟩
    · simp only [mul_smul_comm, smul_mul_assoc, hX g]
    · simp only [mul_smul_comm, hXl]
    · simp only [smul_mul_assoc, hXr]

/-- The same literal matrix subspace in coherent tensor coordinates. -/
def compressedTwoTensorCommutant {G : Type*} {n : ℕ}
    (U : G → QubitMatrix n) (P : QubitMatrix n) :
    Submodule ℂ (TensorHilbert n (Four (Fin 2))) :=
  (compressedTwoMatrixCommutant U P).comap (twoMatrixEquiv n).toLinearMap

@[simp] theorem mem_compressedTwoTensorCommutant {G : Type*} {n : ℕ}
    (U : G → QubitMatrix n) (P : QubitMatrix n)
    (x : TensorHilbert n (Four (Fin 2))) :
    x ∈ compressedTwoTensorCommutant U P ↔
      (∀ g, (U g ⊗ₖ U g) * physicalMatrix n x = physicalMatrix n x * (U g ⊗ₖ U g)) ∧
      (P ⊗ₖ P) * physicalMatrix n x = physicalMatrix n x ∧
      physicalMatrix n x * (P ⊗ₖ P) = physicalMatrix n x := Iff.rfl

/-- Compression preserves the two-copy commutant because P commutes with U. -/
theorem compression_mem_two_commutant {G : Type*} {n : ℕ}
    (U : G → QubitMatrix n) (P : QubitMatrix n) (A : TwoMatrix n)
    (hPi : P * P = P) (hPc : ∀ g, U g * P = P * U g)
    (hA : ∀ g, (U g ⊗ₖ U g) * A = A * (U g ⊗ₖ U g)) :
    (P ⊗ₖ P) * A * (P ⊗ₖ P) ∈ compressedTwoMatrixCommutant U P := by
  have hQi : (P ⊗ₖ P) * (P ⊗ₖ P) = (P ⊗ₖ P) := by
    rw [← Matrix.mul_kronecker_mul, hPi]
  have hQc : ∀ g, (U g ⊗ₖ U g) * (P ⊗ₖ P) = (P ⊗ₖ P) * (U g ⊗ₖ U g) := by
    intro g
    simp only [← Matrix.mul_kronecker_mul, hPc g]
  refine ⟨?_, ?_, ?_⟩
  · intro g
    exact ((show Commute (U g ⊗ₖ U g) (P ⊗ₖ P) from hQc g).mul_right
      (show Commute (U g ⊗ₖ U g) A from hA g)).mul_right (hQc g)
  · calc
      (P ⊗ₖ P) * ((P ⊗ₖ P) * A * (P ⊗ₖ P)) =
        ((P ⊗ₖ P) * (P ⊗ₖ P)) * A * (P ⊗ₖ P) := by simp only [mul_assoc]
      _ = _ := by rw [hQi]
  · calc
      ((P ⊗ₖ P) * A * (P ⊗ₖ P)) * (P ⊗ₖ P) =
        (P ⊗ₖ P) * A * ((P ⊗ₖ P) * (P ⊗ₖ P)) := by simp only [mul_assoc]
      _ = _ := by rw [hQi]


variable {ν ι : Type*} [Fintype ν] [DecidableEq ν] [Fintype ι]

/-- The original common-kernel hypothesis, only on the original symmetric
sector. Both directions are required; no geometry or overlap is hidden here. -/
def TwoReplicaCommonKernel {G : ℕ → Type*}
    (U : ∀ n, G n → QubitMatrix n) (F : ν → MvPolynomial (Four (Fin 2)) ℂ) : Prop :=
  ∀ n (x : symmetricSector (α := Four (Fin 2)) n),
    (∀ g, (U n g ⊗ₖ U n g) * physicalMatrix n x.val = physicalMatrix n x.val * (U n g ⊗ₖ U n g)) ↔
      ∀ j, polynomialOperator (F j) (sectorEmbedding n x) = 0

/-- The displayed compressed ray span is actually contained in the original
compressed commutant. Zero evaluation, homogeneous annihilation and invariant
projection suffice; no inclusion assumption is imposed. -/
theorem compressedRaySpan_le_two_commutant {G : ℕ → Type*}
    (U : ∀ n, G n → QubitMatrix n) (P : ∀ n, QubitMatrix n)
    (hPi : ∀ n, P n * P n = P n) (hPc : ∀ n g, U n g * P n = P n * U n g)
    (deg : ν → ℕ) (F : ν → MvPolynomial (Four (Fin 2)) ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (deg j)) (hkernel : TwoReplicaCommonKernel U F)
    (z : ι → EuclideanSpace ℂ (Four (Fin 2)))
    (hz : ∀ i j, MvPolynomial.eval (z i).ofLp (F j) = 0) (n : ℕ) :
    twoReplicaCompressedRaySpan n (P n) z ≤ compressedTwoTensorCommutant (U n) (P n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change physicalMatrix n (twoReplicaCompression n (P n) (coherentTensor n (z i))) ∈
    compressedTwoMatrixCommutant (U n) (P n)
  rw [physicalMatrix_compression]
  apply compression_mem_two_commutant (U n) (P n) _ (hPi n) (hPc n)
  exact (hkernel n (symmetricCoherentTensor n (z i))).mpr
    (fun j => coherent_polynomial_kernel (deg j) (F j) (hF j) (z i) (hz i j) n)

/-- Permutations in the original group force symmetry even after the
operator on B is extended by zero. -/
theorem compressedTwoTensorCommutant_le_symmetric {G : ℕ → Type*}
    (U : ∀ n, G n → QubitMatrix n) (P : ∀ n, QubitMatrix n)
    (hperm : ∀ n (σ : Equiv.Perm (Fin n)), ∃ g, U n g = physicalPermutation σ)
    (n : ℕ) : compressedTwoTensorCommutant (U n) (P n) ≤
      symmetricSector (α := Four (Fin 2)) n := by
  intro x hx
  apply symmetric_of_commutes_wirePermutations n x
  intro σ
  obtain ⟨g, hg⟩ := hperm n σ
  have hc := (mem_compressedTwoTensorCommutant (U n) (P n) x).mp hx |>.1 g
  simpa only [hg] using hc

/-- The displayed source span in the actual n-qubit matrix space. -/
def compressedTwoMatrixRaySpan (n : ℕ) (P : QubitMatrix n)
    (z : ι → EuclideanSpace ℂ (Four (Fin 2))) : Submodule ℂ (TwoMatrix n) :=
  Submodule.span ℂ (Set.range fun i =>
    (P ⊗ₖ P) * (Matrix.of fun y x => matrixPower n (legMatrix (Equiv.refl _) (z i))
      ((pairWordEquiv n).symm y) ((pairWordEquiv n).symm x) : TwoMatrix n) * (P ⊗ₖ P))

/-- Coefficient transport sends the actual compressed tensor span onto the
literal matrix span appearing in source `analytic:bulk`. -/
theorem map_compressedTwoRaySpan (n : ℕ) (P : QubitMatrix n)
    (z : ι → EuclideanSpace ℂ (Four (Fin 2))) :
    (twoReplicaCompressedRaySpan n P z).map (twoMatrixEquiv n).toLinearMap =
      compressedTwoMatrixRaySpan n P z := by
  rw [twoReplicaCompressedRaySpan, compressedSpan, Submodule.map_span, ← Set.range_comp]
  congr 1

/-- Two-replica analytic bulk exclusion in the original tensor coefficients.
All orthogonal witnesses, original coherent-ray orthogonality, rank-one
neighborhoods, spectral overlap estimates and mass limits are derived.
The only polynomial-kernel premise is exactly the original source hypothesis. -/
theorem eventually_twoReplica_tensor_commutant_eq_span
    {G : ℕ → Type*} (U : ∀ n, G n → QubitMatrix n)
    (hUl : ∀ n g, (U n g)ᴴ * U n g = 1)
    (hUr : ∀ n g, U n g * (U n g)ᴴ = 1)
    (hperm : ∀ n (σ : Equiv.Perm (Fin n)), ∃ g, U n g = physicalPermutation σ)
    (P : ∀ n, QubitMatrix n) (hPh : ∀ n, (P n)ᴴ = P n)
    (hPi : ∀ n, P n * P n = P n)
    (hPc : ∀ n g, U n g * P n = P n * U n g)
    (deg : ν → ℕ) (F : ν → MvPolynomial (Four (Fin 2)) ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (deg j)) (hkernel : TwoReplicaCommonKernel U F)
    (z : ι → EuclideanSpace ℂ (Four (Fin 2))) (hzunit : ∀ i, ‖z i‖ = 1)
    (hzero : ∀ i j, MvPolynomial.eval (z i).ofLp (F j) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z i))
    (Y : Set (ComplexSphere (Four (Fin 2))))
    (hcover : ∀ a : ComplexSphere (Four (Fin 2)),
      (∀ j, MvPolynomial.eval a.val.ofLp (F j) = 0) →
        a ∈ Y ∨ ∃ i, a ∈ phaseRay (z i))
    (hYrank : Y ⊆ rankOneLegLocus (fun leg : ReplicaLeg => fourLegEquiv leg))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n))),
      S ≤ LinearMap.range (flattening (P n)).toLinearMap → S ≠ ⊥ →
      Invariant (fun g => (flattening (U n g)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop, twoReplicaCompressedRaySpan n (P n) z =
      compressedTwoTensorCommutant (U n) (P n) := by
  let η := bulkSchmidtThreshold κ
  apply eventually_submodule_eq_of_localization ((0, 0), (0, 0)) deg F hF z hzunit hzero hjac Y hcover
    (twoReplicaSphereNeighborhood η) (twoReplicaSphereNeighborhood_isOpen η)
    (fun a ha => rankOne_mem_twoReplicaSphereNeighborhood η (bulkSchmidtThreshold_pos κ hκ) a (hYrank ha))
    (fun n => twoReplicaCompressedRaySpan n (P n) z)
    (fun n => compressedTwoTensorCommutant (U n) (P n))
    (compressedRaySpan_le_two_commutant U P hPi hPc deg F hF hkernel z hzero)
    (compressedTwoTensorCommutant_le_symmetric U P hperm)
    (fun n x hx => (hkernel n x).mp ((mem_compressedTwoTensorCommutant (U n) (P n) x.val).mp hx).1)
    (fun n x hx ho => twoReplica_coherent_orthogonal_of_mem_orthogonal n (P n) z x (hPh n)
      ((mem_compressedTwoTensorCommutant (U n) (P n) x).mp hx).2.1
      ((mem_compressedTwoTensorCommutant (U n) (P n) x).mp hx).2.2 ho)
    (Real.exp κ) (Real.exp (κ / 4)) (Real.exp_pos κ) (Real.exp_pos _).le
    (Real.exp_lt_exp.mpr (by linarith)) (fun n => (Real.exp κ) ^ n)
    (Eventually.of_forall fun n => le_rfl)
  apply Eventually.of_forall
  intro n x hx hxunit a ha
  obtain ⟨leg, hleg⟩ := mem_twoReplicaSphereNeighborhood_small η a ha
  have hx' := (mem_compressedTwoTensorCommutant (U n) (P n) x).mp hx
  have hb := twoReplica_neighborhood_overlap n x hxunit (U n) (hUl n) (hUr n) hx'.1
    (P n) (hPi n) (hPh n) hx'.2.1 hx'.2.2 ((Real.exp κ) ^ n) (pow_pos (Real.exp_pos κ) n)
    (fun S hS hS0 hSinv => by
      simpa only [mul_comm κ (n : ℝ), Real.exp_nat_mul] using hbulk n S hS hS0 hSinv)
    a.val (mem_sphere_zero_iff_norm.mp a.property) η leg hleg
  have hfactor : 1 + 2 * Real.sqrt η = Real.exp (κ / 4) :=
    bulkSchmidtThreshold_factor κ hκ.le
  simpa only [coherentTensor_eq_productVector, norm_inner_symm, hfactor] using hb

/-- The actual t = 2 conclusion of source analytic:bulk, as an equality
of matrix subspaces. No final orthogonality or overlap claim is a premise. -/
theorem eventually_twoReplica_matrix_commutant_eq_span
    {G : ℕ → Type*} (U : ∀ n, G n → QubitMatrix n)
    (hUl : ∀ n g, (U n g)ᴴ * U n g = 1)
    (hUr : ∀ n g, U n g * (U n g)ᴴ = 1)
    (hperm : ∀ n (σ : Equiv.Perm (Fin n)), ∃ g, U n g = physicalPermutation σ)
    (P : ∀ n, QubitMatrix n) (hPh : ∀ n, (P n)ᴴ = P n)
    (hPi : ∀ n, P n * P n = P n)
    (hPc : ∀ n g, U n g * P n = P n * U n g)
    (deg : ν → ℕ) (F : ν → MvPolynomial (Four (Fin 2)) ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (deg j)) (hkernel : TwoReplicaCommonKernel U F)
    (z : ι → EuclideanSpace ℂ (Four (Fin 2))) (hzunit : ∀ i, ‖z i‖ = 1)
    (hzero : ∀ i j, MvPolynomial.eval (z i).ofLp (F j) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z i))
    (Y : Set (ComplexSphere (Four (Fin 2))))
    (hcover : ∀ a : ComplexSphere (Four (Fin 2)),
      (∀ j, MvPolynomial.eval a.val.ofLp (F j) = 0) →
        a ∈ Y ∨ ∃ i, a ∈ phaseRay (z i))
    (hYrank : Y ⊆ rankOneLegLocus (fun leg : ReplicaLeg => fourLegEquiv leg))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n))),
      S ≤ LinearMap.range (flattening (P n)).toLinearMap → S ≠ ⊥ →
      Invariant (fun g => (flattening (U n g)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop, compressedTwoMatrixCommutant (U n) (P n) =
      compressedTwoMatrixRaySpan n (P n) z := by
  filter_upwards [eventually_twoReplica_tensor_commutant_eq_span U hUl hUr hperm P hPh hPi hPc
    deg F hF hkernel z hzunit hzero hjac Y hcover hYrank κ hκ hbulk] with n hn
  have hm := congrArg (Submodule.map (twoMatrixEquiv n).toLinearMap) hn
  rw [map_compressedTwoRaySpan, compressedTwoTensorCommutant,
    Submodule.map_comap_eq_of_surjective (twoMatrixEquiv n).surjective] at hm
  exact hm.symm



/-- Source-facing two-replica analytic:bulk with an actual invariant bulk subspace
B and its canonical orthogonal projection. Projection commutation is derived
from group invariance; the conclusion is literal matrix-subspace equality. -/
theorem analytic_bulk_twoReplica
    {G : ℕ → Type*} [∀ n, Group (G n)] (U : ∀ n, G n →* QubitMatrix n)
    (hUl : ∀ n g, (U n g)ᴴ * U n g = 1)
    (hUr : ∀ n g, U n g * (U n g)ᴴ = 1)
    (hperm : ∀ n (σ : Equiv.Perm (Fin n)), ∃ g, U n g = physicalPermutation σ)
    (B : ∀ n, Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n)))
    (hBinv : ∀ n, Invariant (fun g => (flattening (U n g)).toLinearMap) (B n))
    (deg : ν → ℕ) (F : ν → MvPolynomial (Four (Fin 2)) ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (deg j))
    (hkernel : TwoReplicaCommonKernel (fun n g => U n g) F)
    (z : ι → EuclideanSpace ℂ (Four (Fin 2))) (hzunit : ∀ i, ‖z i‖ = 1)
    (hzero : ∀ i j, MvPolynomial.eval (z i).ofLp (F j) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z i))
    (Y : Set (ComplexSphere (Four (Fin 2))))
    (hcover : ∀ a : ComplexSphere (Four (Fin 2)),
      (∀ j, MvPolynomial.eval a.val.ofLp (F j) = 0) →
        a ∈ Y ∨ ∃ i, a ∈ phaseRay (z i))
    (hYrank : Y ⊆ rankOneLegLocus (fun leg : ReplicaLeg => fourLegEquiv leg))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n))),
      S ≤ B n → S ≠ ⊥ → Invariant (fun g => (flattening (U n g)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop,
      compressedTwoMatrixCommutant (fun g => U n g) (orthogonalProjectionMatrix (B n)) =
        compressedTwoMatrixRaySpan n (orthogonalProjectionMatrix (B n)) z := by
  apply eventually_twoReplica_matrix_commutant_eq_span (fun n g => U n g) hUl hUr hperm
    (fun n => orthogonalProjectionMatrix (B n))
    (fun n => orthogonalProjectionMatrix_selfAdjoint (B n))
    (fun n => orthogonalProjectionMatrix_idempotent (B n))
    (fun n => invariant_projection_commutes (U n) (hUl n) _
      (orthogonalProjectionMatrix_selfAdjoint (B n))
      (orthogonalProjectionMatrix_idempotent (B n)) (by
        simpa only [range_orthogonalProjectionMatrix] using hBinv n))
    deg F hF hkernel z hzunit hzero hjac Y hcover hYrank κ hκ
  intro n S hS hS0 hSinv
  exact hbulk n S (by simpa only [range_orthogonalProjectionMatrix] using hS) hS0 hSinv

/-- The Y = ∅ clause of source analytic:bulk, for t = 2. No invariant
subspace dimension lower bound is needed when every zero ray is regular. -/
theorem analytic_bulk_twoReplica_all_zeros_regular
    {G : ℕ → Type*} [∀ n, Group (G n)] (U : ∀ n, G n →* QubitMatrix n)
    (hUl : ∀ n g, (U n g)ᴴ * U n g = 1)
    (hperm : ∀ n (σ : Equiv.Perm (Fin n)), ∃ g, U n g = physicalPermutation σ)
    (B : ∀ n, Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n)))
    (hBinv : ∀ n, Invariant (fun g => (flattening (U n g)).toLinearMap) (B n))
    (deg : ν → ℕ) (F : ν → MvPolynomial (Four (Fin 2)) ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (deg j))
    (hkernel : TwoReplicaCommonKernel (fun n g => U n g) F)
    (z : ι → EuclideanSpace ℂ (Four (Fin 2))) (hzunit : ∀ i, ‖z i‖ = 1)
    (hzero : ∀ i j, MvPolynomial.eval (z i).ofLp (F j) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z i))
    (hcover : ∀ a : ComplexSphere (Four (Fin 2)),
      (∀ j, MvPolynomial.eval a.val.ofLp (F j) = 0) → ∃ i, a ∈ phaseRay (z i)) :
    ∀ᶠ n in atTop,
      compressedTwoMatrixCommutant (fun g => U n g) (orthogonalProjectionMatrix (B n)) =
        compressedTwoMatrixRaySpan n (orthogonalProjectionMatrix (B n)) z := by
  let P := fun n => orthogonalProjectionMatrix (B n)
  have hPh := fun n => orthogonalProjectionMatrix_selfAdjoint (B n)
  have hPi := fun n => orthogonalProjectionMatrix_idempotent (B n)
  have hPc : ∀ n g, U n g * P n = P n * U n g := by
    intro n
    exact invariant_projection_commutes (U n) (hUl n) (P n) (hPh n) (hPi n) (by
      simpa only [P, range_orthogonalProjectionMatrix] using hBinv n)
  have ht := eventually_submodule_eq_when_all_zeros_regular ((0, 0), (0, 0)) deg F hF z hzunit hzero hjac hcover
    (fun n => twoReplicaCompressedRaySpan n (P n) z)
    (fun n => compressedTwoTensorCommutant (fun g => U n g) (P n))
    (compressedRaySpan_le_two_commutant (fun n g => U n g) P hPi hPc deg F hF hkernel z hzero)
    (compressedTwoTensorCommutant_le_symmetric (fun n g => U n g) P hperm)
    (fun n x hx => (hkernel n x).mp
      ((mem_compressedTwoTensorCommutant (fun g => U n g) (P n) x.val).mp hx).1)
    (fun n x hx ho => twoReplica_coherent_orthogonal_of_mem_orthogonal n (P n) z x (hPh n)
      ((mem_compressedTwoTensorCommutant (fun g => U n g) (P n) x).mp hx).2.1
      ((mem_compressedTwoTensorCommutant (fun g => U n g) (P n) x).mp hx).2.2 ho)
  filter_upwards [ht] with n hn
  have hm := congrArg (Submodule.map (twoMatrixEquiv n).toLinearMap) hn
  rw [map_compressedTwoRaySpan, compressedTwoTensorCommutant,
    Submodule.map_comap_eq_of_surjective (twoMatrixEquiv n).surjective] at hm
  exact hm.symm

end
end AdditiveDichotomyRebuild.ActualTwoReplicaBulkExclusion
