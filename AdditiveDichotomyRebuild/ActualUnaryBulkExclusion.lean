import AdditiveDichotomyRebuild.BulkLocalizationContradiction
import AdditiveDichotomyRebuild.RankOneSchmidtNeighborhood
import AdditiveDichotomyRebuild.ProjectiveTower
import AdditiveDichotomyRebuild.CompressedRayOrthogonality

/-!
# The actual unary specialization of analytic bulk exclusion

This module uses actual n-qubit matrices, actual coordinate annihilators and
actual coherent powers. The common-kernel description is the original
hypothesis of source `analytic:bulk`, not a claim about an arbitrary native
library. The theorem is unary (t = 1), not the arbitrary-replica proposition.
-/
namespace AdditiveDichotomyRebuild.ActualUnaryBulkExclusion

open scoped BigOperators Matrix Topology
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open PolynomialEnergyCommutator PolynomialAdjointWordRepresentation
open BulkTensorGeometry BulkUnaryOverlap BulkMatrixDensity BulkDensitySpectrum
open RankOneSchmidtNeighborhood CoherentSphereResolution CoherentFiniteZeroCaps
open ArbitraryVacuumExcitationDecay BulkLocalizationContradiction
open GateSemantics ProjectiveTower Filter CompressedRayOrthogonality

noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

/-- Every coherent power of a zero of a homogeneous polynomial is in its
actual bosonic kernel, including widths below the polynomial degree. -/
theorem coherent_polynomial_kernel
    {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (f : MvPolynomial α ℂ) (hf : f.IsHomogeneous r)
    (z : EuclideanSpace ℂ α) (hz : MvPolynomial.eval z.ofLp f = 0) (N : ℕ) :
    polynomialOperator f (sectorEmbedding N (symmetricCoherentTensor N z)) = 0 := by
  obtain ⟨v, hv⟩ := homogeneous_word_presentation r f hf
  rw [← hv]
  funext k
  apply Subtype.ext
  by_cases h : k + r = N
  · subst N
    change (polynomialSectorOperator k r _ (symmetricCoherentTensor (k + r) z)).val = 0
    rw [polynomialSectorOperator_coherent_word_sum, hv]
    simp [hz]
  · rw [polynomialOperator_word_sum_component]
    have he : sectorEmbedding N (symmetricCoherentTensor N z) (k + r) = 0 := by
      simp [sectorEmbedding, h]
    rw [he]
    exact map_zero _

/-- Physical wire permutations force symmetry of the actual matrix-unit
coefficients. The conclusion is not assumed in the common-kernel premise. -/
theorem symmetric_of_commutes_wirePermutations (n : ℕ)
    (x : TensorHilbert n (Fin 2 × Fin 2))
    (hx : ∀ σ : Equiv.Perm (Fin n),
      physicalPermutation σ * unaryPhysicalMatrix n x =
        unaryPhysicalMatrix n x * physicalPermutation σ) : IsSymmetric x := by
  intro σ w
  let y : GateSemantics.Bits n := fun i => (w i).1
  let z : GateSemantics.Bits n := fun i => (w i).2
  have h := congrArg (fun M : QubitMatrix n => M y ((wireAction σ).symm z)) (hx σ)
  rw [physicalPermutation_left_apply, physicalPermutation, permutationMatrix_right_apply] at h
  simpa [unaryPhysicalMatrix, wholeLegMatrix, legMatrix, wholeLegEquiv,
    wireAction, y, z, Function.comp_def] using h

/-- Literal coefficient-to-matrix equivalence, preserving every endpoint. -/
def unaryMatrixEquiv (n : ℕ) :
    TensorHilbert n (Fin 2 × Fin 2) ≃ₗ[ℂ] QubitMatrix n where
  toFun := unaryPhysicalMatrix n
  invFun A := WithLp.toLp 2 (fun w => A (fun i => (w i).1) (fun i => (w i).2))
  left_inv x := by ext w; rfl
  right_inv A := by ext y z; rfl
  map_add' x y := rfl
  map_smul' c x := rfl

@[simp] theorem unaryMatrixEquiv_apply (n : ℕ) (x : TensorHilbert n (Fin 2 × Fin 2)) :
    unaryMatrixEquiv n x = unaryPhysicalMatrix n x := rfl

/-- The actual compressed matrix commutant, realized by extending operators
on the range of P by zero. Left and right support are both retained. -/
def compressedMatrixCommutant {G : Type*} {n : ℕ}
    (U : G → QubitMatrix n) (P : QubitMatrix n) : Submodule ℂ (QubitMatrix n) where
  carrier := {X | (∀ g, U g * X = X * U g) ∧ P * X = X ∧ X * P = X}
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

@[simp] theorem mem_compressedMatrixCommutant {G : Type*} {n : ℕ}
    (U : G → QubitMatrix n) (P X : QubitMatrix n) :
    X ∈ compressedMatrixCommutant U P ↔
      (∀ g, U g * X = X * U g) ∧ P * X = X ∧ X * P = X := Iff.rfl

/-- The same actual commutant in the isometric tensor coefficient coordinates
used by coherent sphere localization. -/
def compressedTensorCommutant {G : Type*} {n : ℕ}
    (U : G → QubitMatrix n) (P : QubitMatrix n) :
    Submodule ℂ (TensorHilbert n (Fin 2 × Fin 2)) :=
  (compressedMatrixCommutant U P).comap (unaryMatrixEquiv n).toLinearMap

@[simp] theorem mem_compressedTensorCommutant {G : Type*} {n : ℕ}
    (U : G → QubitMatrix n) (P : QubitMatrix n)
    (x : TensorHilbert n (Fin 2 × Fin 2)) :
    x ∈ compressedTensorCommutant U P ↔
      (∀ g, U g * unaryPhysicalMatrix n x = unaryPhysicalMatrix n x * U g) ∧
      P * unaryPhysicalMatrix n x = unaryPhysicalMatrix n x ∧
      unaryPhysicalMatrix n x * P = unaryPhysicalMatrix n x := Iff.rfl

/-- PAP is supported on P and commutes with every original U whenever A
commutes and P is the invariant projection. -/
theorem compression_mem_commutant {G : Type*} {n : ℕ}
    (U : G → QubitMatrix n) (P A : QubitMatrix n)
    (hPi : P * P = P) (hPc : ∀ g, U g * P = P * U g)
    (hA : ∀ g, U g * A = A * U g) :
    P * A * P ∈ compressedMatrixCommutant U P := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    exact ((show Commute (U g) P from hPc g).mul_right
      (show Commute (U g) A from hA g)).mul_right (hPc g)
  · calc
      P * (P * A * P) = (P * P) * A * P := by simp only [mul_assoc]
      _ = P * A * P := by rw [hPi]
  · calc
      (P * A * P) * P = P * A * (P * P) := by simp only [mul_assoc]
      _ = P * A * P := by rw [hPi]

variable {ν ι : Type*} [Fintype ν] [DecidableEq ν] [Fintype ι]

/-- The original common-kernel hypothesis, only on the original symmetric
sector. Both directions are required; no geometry or overlap is hidden here. -/
def UnaryCommonKernel {G : ℕ → Type*}
    (U : ∀ n, G n → QubitMatrix n) (F : ν → MvPolynomial (Fin 2 × Fin 2) ℂ) : Prop :=
  ∀ n (x : symmetricSector (α := Fin 2 × Fin 2) n),
    (∀ g, U n g * unaryPhysicalMatrix n x.val = unaryPhysicalMatrix n x.val * U n g) ↔
      ∀ j, polynomialOperator (F j) (sectorEmbedding n x) = 0

/-- The displayed compressed ray span is actually contained in the original
compressed commutant. Zero evaluation, homogeneous annihilation and invariant
projection suffice; no inclusion assumption is imposed. -/
theorem compressedRaySpan_le_commutant {G : ℕ → Type*}
    (U : ∀ n, G n → QubitMatrix n) (P : ∀ n, QubitMatrix n)
    (hPi : ∀ n, P n * P n = P n) (hPc : ∀ n g, U n g * P n = P n * U n g)
    (deg : ν → ℕ) (F : ν → MvPolynomial (Fin 2 × Fin 2) ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (deg j)) (hkernel : UnaryCommonKernel U F)
    (z : ι → EuclideanSpace ℂ (Fin 2 × Fin 2))
    (hz : ∀ i j, MvPolynomial.eval (z i).ofLp (F j) = 0) (n : ℕ) :
    unaryCompressedRaySpan n (P n) z ≤ compressedTensorCommutant (U n) (P n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change unaryPhysicalMatrix n (unaryCompression n (P n) (coherentTensor n (z i))) ∈
    compressedMatrixCommutant (U n) (P n)
  rw [unaryPhysicalMatrix_compression]
  apply compression_mem_commutant (U n) (P n) _ (hPi n) (hPc n)
  exact (hkernel n (symmetricCoherentTensor n (z i))).mpr
    (fun j => coherent_polynomial_kernel (deg j) (F j) (hF j) (z i) (hz i j) n)

/-- Permutations in the original group force symmetry even after the
operator on B is extended by zero. -/
theorem compressedTensorCommutant_le_symmetric {G : ℕ → Type*}
    (U : ∀ n, G n → QubitMatrix n) (P : ∀ n, QubitMatrix n)
    (hperm : ∀ n (σ : Equiv.Perm (Fin n)), ∃ g, U n g = physicalPermutation σ)
    (n : ℕ) : compressedTensorCommutant (U n) (P n) ≤
      symmetricSector (α := Fin 2 × Fin 2) n := by
  intro x hx
  apply symmetric_of_commutes_wirePermutations n x
  intro σ
  obtain ⟨g, hg⟩ := hperm n σ
  have hc := (mem_compressedTensorCommutant (U n) (P n) x).mp hx |>.1 g
  simpa only [hg] using hc

/-- The displayed source span in the actual n-qubit matrix space. -/
def compressedMatrixRaySpan (n : ℕ) (P : QubitMatrix n)
    (z : ι → EuclideanSpace ℂ (Fin 2 × Fin 2)) : Submodule ℂ (QubitMatrix n) :=
  Submodule.span ℂ (Set.range fun i =>
    P * matrixPower n (legMatrix (Equiv.refl _) (z i)) * P)

/-- Coefficient transport sends the actual compressed tensor span onto the
literal matrix span appearing in source `analytic:bulk`. -/
theorem map_compressedRaySpan (n : ℕ) (P : QubitMatrix n)
    (z : ι → EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    (unaryCompressedRaySpan n P z).map (unaryMatrixEquiv n).toLinearMap =
      compressedMatrixRaySpan n P z := by
  rw [unaryCompressedRaySpan, compressedSpan, Submodule.map_span, ← Set.range_comp]
  congr 1

/-- Unary analytic bulk exclusion in the original tensor coefficients.
All orthogonal witnesses, original coherent-ray orthogonality, rank-one
neighborhoods, spectral overlap estimates and mass limits are derived.
The only polynomial-kernel premise is exactly the original source hypothesis. -/
theorem eventually_unary_tensor_commutant_eq_span
    {G : ℕ → Type*} (U : ∀ n, G n → QubitMatrix n)
    (hUl : ∀ n g, (U n g)ᴴ * U n g = 1)
    (hUr : ∀ n g, U n g * (U n g)ᴴ = 1)
    (hperm : ∀ n (σ : Equiv.Perm (Fin n)), ∃ g, U n g = physicalPermutation σ)
    (P : ∀ n, QubitMatrix n) (hPh : ∀ n, (P n)ᴴ = P n)
    (hPi : ∀ n, P n * P n = P n)
    (hPc : ∀ n g, U n g * P n = P n * U n g)
    (deg : ν → ℕ) (F : ν → MvPolynomial (Fin 2 × Fin 2) ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (deg j)) (hkernel : UnaryCommonKernel U F)
    (z : ι → EuclideanSpace ℂ (Fin 2 × Fin 2)) (hzunit : ∀ i, ‖z i‖ = 1)
    (hzero : ∀ i j, MvPolynomial.eval (z i).ofLp (F j) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z i))
    (Y : Set (ComplexSphere (Fin 2 × Fin 2)))
    (hcover : ∀ a : ComplexSphere (Fin 2 × Fin 2),
      (∀ j, MvPolynomial.eval a.val.ofLp (F j) = 0) →
        a ∈ Y ∨ ∃ i, a ∈ phaseRay (z i))
    (hYrank : Y ⊆ rankOneLegLocus (fun leg : UnaryLeg => unaryLegEquiv leg))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n))),
      S ≤ LinearMap.range (flattening (P n)).toLinearMap → S ≠ ⊥ →
      Invariant (fun g => (flattening (U n g)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop, unaryCompressedRaySpan n (P n) z =
      compressedTensorCommutant (U n) (P n) := by
  let η := bulkSchmidtThreshold κ
  apply eventually_submodule_eq_of_localization (0, 0) deg F hF z hzunit hzero hjac Y hcover
    (unarySphereNeighborhood η) (unarySphereNeighborhood_isOpen η)
    (fun a ha => rankOne_mem_unarySphereNeighborhood η (bulkSchmidtThreshold_pos κ hκ) a (hYrank ha))
    (fun n => unaryCompressedRaySpan n (P n) z)
    (fun n => compressedTensorCommutant (U n) (P n))
    (compressedRaySpan_le_commutant U P hPi hPc deg F hF hkernel z hzero)
    (compressedTensorCommutant_le_symmetric U P hperm)
    (fun n x hx => (hkernel n x).mp ((mem_compressedTensorCommutant (U n) (P n) x.val).mp hx).1)
    (fun n x hx ho => unary_coherent_orthogonal_of_mem_orthogonal n (P n) z x (hPh n)
      ((mem_compressedTensorCommutant (U n) (P n) x).mp hx).2.1
      ((mem_compressedTensorCommutant (U n) (P n) x).mp hx).2.2 ho)
    (Real.exp κ) (Real.exp (κ / 4)) (Real.exp_pos κ) (Real.exp_pos _).le
    (Real.exp_lt_exp.mpr (by linarith)) (fun n => (Real.exp κ) ^ n)
    (Eventually.of_forall fun n => le_rfl)
  apply Eventually.of_forall
  intro n x hx hxunit a ha
  obtain ⟨leg, hleg⟩ := mem_unarySphereNeighborhood_small η a ha
  have hx' := (mem_compressedTensorCommutant (U n) (P n) x).mp hx
  have hb := unary_neighborhood_overlap n x hxunit (U n) (hUl n) (hUr n) hx'.1
    (P n) hx'.2.1 ((Real.exp κ) ^ n) (pow_pos (Real.exp_pos κ) n)
    (fun S hS hS0 hSinv => by
      simpa only [mul_comm κ (n : ℝ), Real.exp_nat_mul] using hbulk n S hS hS0 hSinv)
    a.val (mem_sphere_zero_iff_norm.mp a.property) η leg hleg
  have hfactor : 1 + 2 * Real.sqrt η = Real.exp (κ / 4) :=
    bulkSchmidtThreshold_factor κ hκ.le
  simpa only [coherentTensor_eq_productVector, norm_inner_symm, hfactor] using hb

/-- The actual t = 1 conclusion of source analytic:bulk, as an equality
of matrix subspaces. No final orthogonality or overlap claim is a premise. -/
theorem eventually_unary_matrix_commutant_eq_span
    {G : ℕ → Type*} (U : ∀ n, G n → QubitMatrix n)
    (hUl : ∀ n g, (U n g)ᴴ * U n g = 1)
    (hUr : ∀ n g, U n g * (U n g)ᴴ = 1)
    (hperm : ∀ n (σ : Equiv.Perm (Fin n)), ∃ g, U n g = physicalPermutation σ)
    (P : ∀ n, QubitMatrix n) (hPh : ∀ n, (P n)ᴴ = P n)
    (hPi : ∀ n, P n * P n = P n)
    (hPc : ∀ n g, U n g * P n = P n * U n g)
    (deg : ν → ℕ) (F : ν → MvPolynomial (Fin 2 × Fin 2) ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (deg j)) (hkernel : UnaryCommonKernel U F)
    (z : ι → EuclideanSpace ℂ (Fin 2 × Fin 2)) (hzunit : ∀ i, ‖z i‖ = 1)
    (hzero : ∀ i j, MvPolynomial.eval (z i).ofLp (F j) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z i))
    (Y : Set (ComplexSphere (Fin 2 × Fin 2)))
    (hcover : ∀ a : ComplexSphere (Fin 2 × Fin 2),
      (∀ j, MvPolynomial.eval a.val.ofLp (F j) = 0) →
        a ∈ Y ∨ ∃ i, a ∈ phaseRay (z i))
    (hYrank : Y ⊆ rankOneLegLocus (fun leg : UnaryLeg => unaryLegEquiv leg))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n))),
      S ≤ LinearMap.range (flattening (P n)).toLinearMap → S ≠ ⊥ →
      Invariant (fun g => (flattening (U n g)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop, compressedMatrixCommutant (U n) (P n) =
      compressedMatrixRaySpan n (P n) z := by
  filter_upwards [eventually_unary_tensor_commutant_eq_span U hUl hUr hperm P hPh hPi hPc
    deg F hF hkernel z hzunit hzero hjac Y hcover hYrank κ hκ hbulk] with n hn
  have hm := congrArg (Submodule.map (unaryMatrixEquiv n).toLinearMap) hn
  rw [map_compressedRaySpan, compressedTensorCommutant,
    Submodule.map_comap_eq_of_surjective (unaryMatrixEquiv n).surjective] at hm
  exact hm.symm

/-- Literal matrix flattening is injective, as witnessed by its actual columns. -/
theorem flattening_injective {r c : Type*} [Fintype r] [DecidableEq r]
    [Fintype c] [DecidableEq c] :
    Function.Injective (flattening (m := r) (n := c)) := by
  intro A B h
  ext i j
  have he := congrArg (fun T : EuclideanSpace ℂ c →L[ℂ] EuclideanSpace ℂ r =>
    T (EuclideanSpace.basisFun c ℂ j) i) h
  simpa only [flattening_column] using he

/-- Idempotence makes an actual matrix projection the identity on its range. -/
theorem projection_fixes_range {r : Type*} [Fintype r] [DecidableEq r]
    (P : Matrix r r ℂ) (hPi : P * P = P)
    (x : EuclideanSpace ℂ r) (hx : x ∈ LinearMap.range (flattening P).toLinearMap) :
    flattening P x = x := by
  obtain ⟨v, rfl⟩ := hx
  have he := congrArg flattening hPi
  rw [flattening_mul] at he
  exact congrArg (fun T : EuclideanSpace ℂ r →L[ℂ] EuclideanSpace ℂ r => T v) he

/-- Invariance of the actual range gives the first projection identity. -/
theorem projection_mul_of_range_invariant {r : Type*} [Fintype r] [DecidableEq r]
    (P U : Matrix r r ℂ) (hPi : P * P = P)
    (hinv : ∀ x, x ∈ LinearMap.range (flattening P).toLinearMap →
      flattening U x ∈ LinearMap.range (flattening P).toLinearMap) :
    P * U * P = U * P := by
  apply flattening_injective
  apply ContinuousLinearMap.ext
  intro x
  simp only [flattening_mul, ContinuousLinearMap.comp_apply]
  exact projection_fixes_range P hPi _
    (hinv _ (LinearMap.mem_range_self (flattening P).toLinearMap x))

/-- Orthogonal projection onto an invariant subspace of an actual unitary
group commutes with that group. Invariance, not commutation, is the premise. -/
theorem invariant_projection_commutes {r G : Type*}
    [Fintype r] [DecidableEq r] [Group G]
    (U : G →* Matrix r r ℂ) (hUl : ∀ g, (U g)ᴴ * U g = 1)
    (P : Matrix r r ℂ) (hPh : Pᴴ = P) (hPi : P * P = P)
    (hinv : Invariant (fun g => (flattening (U g)).toLinearMap)
      (LinearMap.range (flattening P).toLinearMap)) :
    ∀ g, U g * P = P * U g := by
  intro g
  have hi : U g⁻¹ = (U g)ᴴ := by
    have he : U g * U g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc
      U g⁻¹ = 1 * U g⁻¹ := (one_mul _).symm
      _ = ((U g)ᴴ * U g) * U g⁻¹ := by rw [hUl]
      _ = (U g)ᴴ := by rw [mul_assoc, he, mul_one]
  have hleft := projection_mul_of_range_invariant P (U g) hPi (hinv g)
  have hright := projection_mul_of_range_invariant P (U g⁻¹) hPi (hinv g⁻¹)
  rw [hi] at hright
  have hadj := congrArg Matrix.conjTranspose hright
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh] at hadj
  calc
    U g * P = P * U g * P := hleft.symm
    _ = P * (U g * P) := mul_assoc _ _ _
    _ = P * U g := hadj

/-- The actual matrix of the canonical Hilbert orthogonal projection onto B. -/
def orthogonalProjectionMatrix {r : Type*} [Fintype r] [DecidableEq r]
    (B : Submodule ℂ (EuclideanSpace ℂ r)) : Matrix r r ℂ :=
  Matrix.toEuclideanLin.symm B.starProjection.toLinearMap

@[simp] theorem flattening_orthogonalProjectionMatrix
    {r : Type*} [Fintype r] [DecidableEq r]
    (B : Submodule ℂ (EuclideanSpace ℂ r)) :
    flattening (orthogonalProjectionMatrix B) = B.starProjection := by
  unfold flattening orthogonalProjectionMatrix
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem orthogonalProjectionMatrix_selfAdjoint
    {r : Type*} [Fintype r] [DecidableEq r]
    (B : Submodule ℂ (EuclideanSpace ℂ r)) :
    (orthogonalProjectionMatrix B)ᴴ = orthogonalProjectionMatrix B := by
  apply flattening_injective
  rw [flattening_conjTranspose, flattening_orthogonalProjectionMatrix]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr B.starProjection_isSymmetric

@[simp] theorem orthogonalProjectionMatrix_idempotent
    {r : Type*} [Fintype r] [DecidableEq r]
    (B : Submodule ℂ (EuclideanSpace ℂ r)) :
    orthogonalProjectionMatrix B * orthogonalProjectionMatrix B = orthogonalProjectionMatrix B := by
  apply flattening_injective
  rw [flattening_mul, flattening_orthogonalProjectionMatrix]
  exact B.isIdempotentElem_starProjection

@[simp] theorem range_orthogonalProjectionMatrix
    {r : Type*} [Fintype r] [DecidableEq r]
    (B : Submodule ℂ (EuclideanSpace ℂ r)) :
    LinearMap.range (flattening (orthogonalProjectionMatrix B)).toLinearMap = B := by
  rw [flattening_orthogonalProjectionMatrix]
  exact B.range_starProjection

/-- Source-facing unary analytic:bulk with an actual invariant bulk subspace
B and its canonical orthogonal projection. Projection commutation is derived
from group invariance; the conclusion is literal matrix-subspace equality. -/
theorem analytic_bulk_unary
    {G : ℕ → Type*} [∀ n, Group (G n)] (U : ∀ n, G n →* QubitMatrix n)
    (hUl : ∀ n g, (U n g)ᴴ * U n g = 1)
    (hUr : ∀ n g, U n g * (U n g)ᴴ = 1)
    (hperm : ∀ n (σ : Equiv.Perm (Fin n)), ∃ g, U n g = physicalPermutation σ)
    (B : ∀ n, Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n)))
    (hBinv : ∀ n, Invariant (fun g => (flattening (U n g)).toLinearMap) (B n))
    (deg : ν → ℕ) (F : ν → MvPolynomial (Fin 2 × Fin 2) ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (deg j))
    (hkernel : UnaryCommonKernel (fun n g => U n g) F)
    (z : ι → EuclideanSpace ℂ (Fin 2 × Fin 2)) (hzunit : ∀ i, ‖z i‖ = 1)
    (hzero : ∀ i j, MvPolynomial.eval (z i).ofLp (F j) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z i))
    (Y : Set (ComplexSphere (Fin 2 × Fin 2)))
    (hcover : ∀ a : ComplexSphere (Fin 2 × Fin 2),
      (∀ j, MvPolynomial.eval a.val.ofLp (F j) = 0) →
        a ∈ Y ∨ ∃ i, a ∈ phaseRay (z i))
    (hYrank : Y ⊆ rankOneLegLocus (fun leg : UnaryLeg => unaryLegEquiv leg))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n))),
      S ≤ B n → S ≠ ⊥ → Invariant (fun g => (flattening (U n g)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop,
      compressedMatrixCommutant (fun g => U n g) (orthogonalProjectionMatrix (B n)) =
        compressedMatrixRaySpan n (orthogonalProjectionMatrix (B n)) z := by
  apply eventually_unary_matrix_commutant_eq_span (fun n g => U n g) hUl hUr hperm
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

/-- The Y = ∅ clause of source analytic:bulk, for t = 1. No invariant
subspace dimension lower bound is needed when every zero ray is regular. -/
theorem analytic_bulk_unary_all_zeros_regular
    {G : ℕ → Type*} [∀ n, Group (G n)] (U : ∀ n, G n →* QubitMatrix n)
    (hUl : ∀ n g, (U n g)ᴴ * U n g = 1)
    (hperm : ∀ n (σ : Equiv.Perm (Fin n)), ∃ g, U n g = physicalPermutation σ)
    (B : ∀ n, Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n)))
    (hBinv : ∀ n, Invariant (fun g => (flattening (U n g)).toLinearMap) (B n))
    (deg : ν → ℕ) (F : ν → MvPolynomial (Fin 2 × Fin 2) ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (deg j))
    (hkernel : UnaryCommonKernel (fun n g => U n g) F)
    (z : ι → EuclideanSpace ℂ (Fin 2 × Fin 2)) (hzunit : ∀ i, ‖z i‖ = 1)
    (hzero : ∀ i j, MvPolynomial.eval (z i).ofLp (F j) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z i))
    (hcover : ∀ a : ComplexSphere (Fin 2 × Fin 2),
      (∀ j, MvPolynomial.eval a.val.ofLp (F j) = 0) → ∃ i, a ∈ phaseRay (z i)) :
    ∀ᶠ n in atTop,
      compressedMatrixCommutant (fun g => U n g) (orthogonalProjectionMatrix (B n)) =
        compressedMatrixRaySpan n (orthogonalProjectionMatrix (B n)) z := by
  let P := fun n => orthogonalProjectionMatrix (B n)
  have hPh := fun n => orthogonalProjectionMatrix_selfAdjoint (B n)
  have hPi := fun n => orthogonalProjectionMatrix_idempotent (B n)
  have hPc : ∀ n g, U n g * P n = P n * U n g := by
    intro n
    exact invariant_projection_commutes (U n) (hUl n) (P n) (hPh n) (hPi n) (by
      simpa only [P, range_orthogonalProjectionMatrix] using hBinv n)
  have ht := eventually_submodule_eq_when_all_zeros_regular (0, 0) deg F hF z hzunit hzero hjac hcover
    (fun n => unaryCompressedRaySpan n (P n) z)
    (fun n => compressedTensorCommutant (fun g => U n g) (P n))
    (compressedRaySpan_le_commutant (fun n g => U n g) P hPi hPc deg F hF hkernel z hzero)
    (compressedTensorCommutant_le_symmetric (fun n g => U n g) P hperm)
    (fun n x hx => (hkernel n x).mp
      ((mem_compressedTensorCommutant (fun g => U n g) (P n) x.val).mp hx).1)
    (fun n x hx ho => unary_coherent_orthogonal_of_mem_orthogonal n (P n) z x (hPh n)
      ((mem_compressedTensorCommutant (fun g => U n g) (P n) x).mp hx).2.1
      ((mem_compressedTensorCommutant (fun g => U n g) (P n) x).mp hx).2.2 ho)
  filter_upwards [ht] with n hn
  have hm := congrArg (Submodule.map (unaryMatrixEquiv n).toLinearMap) hn
  rw [map_compressedRaySpan, compressedTensorCommutant,
    Submodule.map_comap_eq_of_surjective (unaryMatrixEquiv n).surjective] at hm
  exact hm.symm

end
end AdditiveDichotomyRebuild.ActualUnaryBulkExclusion
