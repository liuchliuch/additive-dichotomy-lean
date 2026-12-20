import AdditiveDichotomyRebuild.TwoReplicaChannelCovariance
import AdditiveDichotomyRebuild.TwoReplicaGramSpectrum

/-!
# Tensor eigenbases for the Gram operator

Adjoining the identity to a real eigenbasis of the traceless Hermitian
matrices gives a complex basis of all one-qubit matrices. Tensoring
this basis diagonalizes the tensor powers of the Gram operator.
Suppose the largest eigenvalue `r` on the traceless subspace satisfies
`0 < r < 1`. The tensor eigenspace for `r` is spanned by tensors with
a single traceless eigenvector for `r` and identities at all other sites.
-/

namespace AdditiveDichotomyRebuild.TwoReplicaTensorEigenbasis

open GateSemantics TwoReplicaUnitaryRigidity
open OneSitePauliAlgebra hiding UnaryMatrix
open TwoReplicaChannelCovariance TwoReplicaGramSpectrum
open PauliSamplingCoordinates LocalAdjointProductRigidity
open scoped BigOperators Matrix

noncomputable section

/-! ## The literal Pauli bases and functorial tensorization of any unary basis -/

theorem unaryBasis_linearIndependent : LinearIndependent ℂ unaryBasis := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have h := congrArg (fun X : UnaryMatrix => Matrix.trace (unaryBasis j * X)) hc
  simp only [Finset.mul_sum, Matrix.trace_sum, mul_smul_comm, Matrix.trace_smul,
    smul_eq_mul, unaryBasis_trace_orthogonal, mul_zero, Matrix.trace_zero] at h
  simpa [mul_ite] using h

def unaryPauliBasis : Module.Basis (Fin 4) ℂ UnaryMatrix :=
  Module.Basis.mk unaryBasis_linearIndependent (by
    intro X hX
    rw [unaryBasis_complete X]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩)))

@[simp] theorem unaryPauliBasis_apply (j : Fin 4) : unaryPauliBasis j = unaryBasis j :=
  Module.Basis.mk_apply _ _ _

theorem basisMatrix_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (@basisMatrix n) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc p
  have h := congrArg (fun X : QubitMatrix n => Matrix.trace (basisMatrix p * X)) hc
  simp only [Finset.mul_sum, Matrix.trace_sum, mul_smul_comm, Matrix.trace_smul,
    smul_eq_mul, basisMatrix_trace_orthogonal, mul_zero, Matrix.trace_zero] at h
  simpa [mul_ite] using h

def pauliMatrixBasis (n : ℕ) : Module.Basis (Label n) ℂ (QubitMatrix n) :=
  Module.Basis.mk (basisMatrix_linearIndependent n) (by
    intro X hX
    rw [pauli_complete X]
    exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨p, rfl⟩)))

@[simp] theorem pauliMatrixBasis_apply (n : ℕ) (p : Label n) :
    pauliMatrixBasis n p = basisMatrix p := Module.Basis.mk_apply _ _ _

/-- Tensorization preserves an actual linear equivalence because the
identity and composition laws were proved for the constructed tensor map. -/
def tensorLinearEquiv (e : UnaryMatrix ≃ₗ[ℂ] UnaryMatrix) (n : ℕ) :
    QubitMatrix n ≃ₗ[ℂ] QubitMatrix n where
  toLinearMap := tensorPowerLinear e.toLinearMap n
  invFun := tensorPowerLinear e.symm.toLinearMap n
  left_inv X := by
    have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      ext Y : 1
      exact e.symm_apply_apply Y
    calc
      tensorPowerLinear e.symm.toLinearMap n (tensorPowerLinear e.toLinearMap n X) =
          tensorPowerLinear (e.symm.toLinearMap.comp e.toLinearMap) n X :=
        (congrArg (fun f : QubitMatrix n →ₗ[ℂ] QubitMatrix n => f X)
          (tensorPowerLinear_comp e.symm.toLinearMap e.toLinearMap n)).symm
      _ = X := by rw [hid, tensorPowerLinear_id]; rfl
  right_inv X := by
    have hid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext Y : 1
      exact e.apply_symm_apply Y
    calc
      tensorPowerLinear e.toLinearMap n (tensorPowerLinear e.symm.toLinearMap n X) =
          tensorPowerLinear (e.toLinearMap.comp e.symm.toLinearMap) n X :=
        (congrArg (fun f : QubitMatrix n →ₗ[ℂ] QubitMatrix n => f X)
          (tensorPowerLinear_comp e.toLinearMap e.symm.toLinearMap n)).symm
      _ = X := by rw [hid, tensorPowerLinear_id]; rfl

/-- Tensor products of an arbitrary actual unary basis form an actual
basis of all n-qubit matrices. This includes n=0. -/
def matrixTensorBasis (B : Module.Basis (Fin 4) ℂ UnaryMatrix) (n : ℕ) :
    Module.Basis (Label n) ℂ (QubitMatrix n) :=
  (pauliMatrixBasis n).map
    (tensorLinearEquiv (unaryPauliBasis.equiv B (Equiv.refl (Fin 4))) n)

@[simp] theorem matrixTensorBasis_apply (B : Module.Basis (Fin 4) ℂ UnaryMatrix)
    (n : ℕ) (p : Label n) :
    matrixTensorBasis B n p = tensor (fun i => B (p i)) := by
  rw [matrixTensorBasis, Module.Basis.map_apply, pauliMatrixBasis_apply]
  change tensorPowerLinear (unaryPauliBasis.equiv B (Equiv.refl (Fin 4))).toLinearMap n
    (tensor (fun i => unaryBasis (p i))) = _
  rw [tensorPowerLinear_tensor]
  congr 1
  funext i
  change unaryPauliBasis.equiv B (Equiv.refl (Fin 4)) (unaryBasis (p i)) = B (p i)
  rw [← unaryPauliBasis_apply, Module.Basis.equiv_apply]
  rfl

theorem tensor_family_smul {n : ℕ} (c : Fin n → ℂ) (A : Fin n → UnaryMatrix) :
    tensor (fun i => c i • A i) = (∏ i, c i) • tensor A := by
  ext y x
  simp [tensor, Finset.prod_mul_distrib]

/-! ## I plus the actual traceless eigenbasis is a complex unary basis -/

def fullGramFamily (T : PairMatrix) (hT : IsUnitary T) : Fin 4 → UnaryMatrix :=
  Fin.cases 1 (fun j => (gramEigenbasis T hT j : UnaryMatrix))

@[simp] theorem fullGramFamily_zero (T : PairMatrix) (hT : IsUnitary T) :
    fullGramFamily T hT 0 = 1 := rfl

@[simp] theorem fullGramFamily_succ (T : PairMatrix) (hT : IsUnitary T) (j : Fin 3) :
    fullGramFamily T hT j.succ = (gramEigenbasis T hT j : UnaryMatrix) := rfl

theorem fullGramFamily_hermitian (T : PairMatrix) (hT : IsUnitary T) (j : Fin 4) :
    (fullGramFamily T hT j).conjTranspose = fullGramFamily T hT j := by
  refine Fin.cases ?_ (fun k => (gramEigenbasis T hT k).property.1) j
  simp

theorem fullGramFamily_real_independent (T : PairMatrix) (hT : IsUnitary T) :
    LinearIndependent ℝ (fullGramFamily T hT) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have htrace (j : Fin 3) : Matrix.trace (gramEigenbasis T hT j : UnaryMatrix) = 0 :=
    (gramEigenbasis T hT j).property.2
  have h1 : Matrix.trace (1 : UnaryMatrix) = (2 : ℂ) := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hc0 : c 0 = 0 := by
    have ht := congrArg (fun X : UnaryMatrix => (Matrix.trace X).re) hc
    simp [Fin.sum_univ_succ, fullGramFamily, Matrix.trace_add, Matrix.trace_sum,
      Matrix.trace_smul, htrace, h1] at ht
    linarith
  have hsub : (∑ j : Fin 3, c j.succ • gramEigenbasis T hT j) = 0 := by
    apply Subtype.ext
    simpa only [Fin.sum_univ_succ, fullGramFamily_zero, fullGramFamily_succ,
      hc0, zero_smul, zero_add, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_add,
      ZeroMemClass.coe_zero] using hc
  have hcs := Fintype.linearIndependent_iff.mp (gramEigenbasis T hT).linearIndependent
    (fun j : Fin 3 => c j.succ) hsub
  intro a
  exact Fin.cases hc0 hcs a

theorem fullGramFamily_complex_independent (T : PairMatrix) (hT : IsUnitary T) :
    LinearIndependent ℂ (fullGramFamily T hT) :=
  OneSiteCoefficientExtraction.hermitian_linearIndependent_complex_of_real
    (fullGramFamily T hT) (fullGramFamily_hermitian T hT)
    (fullGramFamily_real_independent T hT)

def fullGramBasis (T : PairMatrix) (hT : IsUnitary T) :
    Module.Basis (Fin 4) ℂ UnaryMatrix :=
  basisOfLinearIndependentOfCardEqFinrank (fullGramFamily_complex_independent T hT)
    (by simp [GateSemantics.UnaryMatrix, GateSemantics.Bit, Module.finrank_matrix])

@[simp] theorem fullGramBasis_apply (T : PairMatrix) (hT : IsUnitary T) (j : Fin 4) :
    fullGramBasis T hT j = fullGramFamily T hT j := by
  simp [fullGramBasis]

def fullGramEigenvalues (T : PairMatrix) (hT : IsUnitary T) : Fin 4 → ℝ :=
  Fin.cases 1 (gramEigenvalues T hT)

@[simp] theorem fullGramEigenvalues_zero (T : PairMatrix) (hT : IsUnitary T) :
    fullGramEigenvalues T hT 0 = 1 := rfl

@[simp] theorem fullGramEigenvalues_succ (T : PairMatrix) (hT : IsUnitary T) (j : Fin 3) :
    fullGramEigenvalues T hT j.succ = gramEigenvalues T hT j := rfl

theorem fullGramBasis_eigen (T : PairMatrix) (hT : IsUnitary T) (a : Fin 4) :
    channelGram T (fullGramBasis T hT a) =
      (fullGramEigenvalues T hT a : ℂ) • fullGramBasis T hT a := by
  rw [fullGramBasis_apply]
  refine Fin.cases ?_ (fun j => gramEigenbasis_actual_eigen T hT j) a
  simpa only [fullGramFamily_zero, fullGramEigenvalues_zero, Complex.ofReal_one,
    one_smul] using channelGram_one hT

/-! ## The actual whole-width tensor eigenbasis and its real coefficients -/

def gramTensorBasis (T : PairMatrix) (hT : IsUnitary T) (n : ℕ) :
    Module.Basis (Label n) ℂ (QubitMatrix n) := matrixTensorBasis (fullGramBasis T hT) n

@[simp] theorem gramTensorBasis_apply (T : PairMatrix) (hT : IsUnitary T)
    (n : ℕ) (p : Label n) :
    gramTensorBasis T hT n p = tensor (fun i => fullGramBasis T hT (p i)) :=
  matrixTensorBasis_apply _ _ _

theorem gramTensorBasis_eigen (T : PairMatrix) (hT : IsUnitary T)
    (n : ℕ) (p : Label n) :
    tensorPowerLinear (channelGram T) n (gramTensorBasis T hT n p) =
      (TensorSpectralSeparation.tensorEigenvalue (fullGramEigenvalues T hT) p : ℂ) •
        gramTensorBasis T hT n p := by
  rw [gramTensorBasis_apply, tensorPowerLinear_tensor]
  simp only [fullGramBasis_eigen, tensor_family_smul]
  congr 1
  simp only [TensorSpectralSeparation.tensorEigenvalue, Complex.ofReal_prod]

theorem gramTensorBasis_hermitian (T : PairMatrix) (hT : IsUnitary T)
    (n : ℕ) (p : Label n) :
    (gramTensorBasis T hT n p).conjTranspose = gramTensorBasis T hT n p := by
  simp only [gramTensorBasis_apply, tensor_conjTranspose, fullGramBasis_apply,
    fullGramFamily_hermitian]

/-- Reality of coordinates is derived from Hermiticity and an actual
Hermitian complex basis; no orthonormal-coordinate premise is needed. -/
theorem hermitian_basis_coordinate_star {ι κ : Type*} [Fintype ι]
    (B : Module.Basis ι ℂ (Matrix κ κ ℂ))
    (hB : ∀ i, (B i).conjTranspose = B i)
    {X : Matrix κ κ ℂ} (hX : X.conjTranspose = X) (i : ι) :
    star (B.repr X i) = B.repr X i := by
  classical
  have hs := congrArg Matrix.conjTranspose (B.sum_repr X)
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hB, hX] at hs
  have h := congrArg (B.coord i) hs
  simpa [map_sum, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self_apply, Finsupp.single_apply, mul_ite] using h

theorem gramTensorBasis_coordinate_real (T : PairMatrix) (hT : IsUnitary T)
    (n : ℕ) {X : QubitMatrix n} (hX : X.conjTranspose = X) (p : Label n) :
    (((gramTensorBasis T hT n).repr X p).re : ℂ) =
      (gramTensorBasis T hT n).repr X p := by
  have h := hermitian_basis_coordinate_star (gramTensorBasis T hT n)
    (gramTensorBasis_hermitian T hT n) hX p
  have hi := congrArg Complex.im h
  apply Complex.ext
  · rfl
  · simp only [Complex.star_def, Complex.conj_im] at hi
    change 0 = ((gramTensorBasis T hT n).repr X p).im
    linarith

/-- Coordinate support is derived for the actual tensor Gram operator and
its constructed tensor basis, rather than supplied as spectral input. -/
theorem gram_tensor_eigenvector_support (T : PairMatrix) (hT : IsUnitary T)
    (n : ℕ) {X : QubitMatrix n} {r : ℝ}
    (hX : tensorPowerLinear (channelGram T) n X = (r : ℂ) • X)
    (p : Label n)
    (hp : TensorSpectralSeparation.tensorEigenvalue (fullGramEigenvalues T hT) p ≠ r) :
    (gramTensorBasis T hT n).repr X p = 0 := by
  let B := gramTensorBasis T hT n
  let F := tensorPowerLinear (channelGram T) n
  have hx : F X = ∑ q : Label n, B.repr X q •
      ((TensorSpectralSeparation.tensorEigenvalue (fullGramEigenvalues T hT) q : ℂ) • B q) := by
    conv_lhs => rw [← B.sum_repr X]
    simp only [F, B, map_sum, map_smul, gramTensorBasis_eigen]
  have hcoord := congrArg (B.coord p) hX
  rw [hx] at hcoord
  simp only [map_sum, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self_apply, smul_eq_mul] at hcoord
  have he : (TensorSpectralSeparation.tensorEigenvalue (fullGramEigenvalues T hT) p : ℂ) *
      B.repr X p = (r : ℂ) * B.repr X p := by
    simpa [mul_ite, mul_comm] using hcoord
  have hz : ((TensorSpectralSeparation.tensorEigenvalue (fullGramEigenvalues T hT) p : ℂ) -
      (r : ℂ)) * B.repr X p = 0 := by linear_combination he
  have hne : (TensorSpectralSeparation.tensorEigenvalue (fullGramEigenvalues T hT) p : ℂ) -
      (r : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hp)
  exact (mul_eq_zero.mp hz).resolve_left hne

/-- This is the source's strict spectral separation for the actual Gram
channel, including repeated maximal eigenvalues and zero local eigenvalues. -/
theorem strict_gram_tensor_support (T : PairMatrix) (hT : IsUnitary T)
    (j : Fin 3) (hmax : ∀ k, gramEigenvalues T hT k ≤ gramEigenvalues T hT j)
    (hr0 : 0 < gramEigenvalues T hT j) (hr1 : gramEigenvalues T hT j < 1)
    (n : ℕ) {X : QubitMatrix n}
    (hX : tensorPowerLinear (channelGram T) n X =
      (gramEigenvalues T hT j : ℂ) • X) (p : Label n)
    (hp : ¬ TensorSpectralSeparation.OneActiveAtTop (fullGramEigenvalues T hT)
      (gramEigenvalues T hT j) p) :
    (gramTensorBasis T hT n).repr X p = 0 := by
  have hb : ∀ a : Fin 4, a ≠ 0 →
      0 ≤ fullGramEigenvalues T hT a ∧
        fullGramEigenvalues T hT a ≤ gramEigenvalues T hT j := by
    intro a
    refine Fin.cases ?_ (fun k _ => ?_) a
    · intro ha
      exact False.elim (ha rfl)
    · exact ⟨(gramEigenvalues_bounds T hT k).1, hmax k⟩
  apply gram_tensor_eigenvector_support T hT n hX p
  intro he
  exact hp ((TensorSpectralSeparation.tensorEigenvalue_eq_top_iff hr0 hr1
    (fullGramEigenvalues_zero T hT) hb p).mp he)

end
end AdditiveDichotomyRebuild.TwoReplicaTensorEigenbasis
