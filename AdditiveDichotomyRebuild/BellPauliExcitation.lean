import AdditiveDichotomyRebuild.BellPauliVectorization

/-!
# Vacuum and one-excitation Pauli coordinates

The normalized identity Pauli vector is the Bell vector. Using this
vector at all but one tensor factor gives a single-site observable
with an explicit nonzero normalization. This determines the corresponding
collective operators.
-/

namespace AdditiveDichotomyRebuild.BellPauliExcitation

open BellPauliVectorization
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- The identity basis coefficient, without choosing a physical frame. -/
def localVacuum : Fin 4 → ℂ := fun a => if a = 0 then 1 else 0

def vacuumLabel (n : ℕ) : Label n := fun _ => 0

def globalVacuum (n : ℕ) : Label n → ℂ := fun p => if p = vacuumLabel n then 1 else 0

theorem normalized_identity_is_bell :
    vec (unaryBasis 0) = BellProjectorTangentCore.bellVector := by
  funext x
  simp [vec, unaryBasis, unaryPauli, rootTwo,
    BellProjectorTangentCore.bellVector, Matrix.one_apply]

theorem basisMatrix_vacuum (n : ℕ) :
    basisMatrix (vacuumLabel n) = rootTwo⁻¹ ^ n • (1 : QubitMatrix n) := by
  rw [basisMatrix_eq_scale_pauli]
  congr 1
  change tensor (fun _ : Fin n => unaryPauli 0) = 1
  simpa [unaryPauli] using tensor_one n

theorem coefficient_vacuum_basis (n : ℕ) :
    coefficient (basisMatrix (vacuumLabel n)) = globalVacuum n := by
  funext p
  simp [coefficient, basisMatrix_trace_orthogonal, globalVacuum]

/-- An actual unitary fixes the identity coordinate of its adjoint action. -/
theorem adjointCoordinates_fixes_vacuum {n : ℕ} (U : QubitMatrix n)
    (hr : U * U.conjTranspose = 1) :
    (adjointCoordinates U).mulVec (globalVacuum n) = globalVacuum n := by
  have he := adjointCoordinates_mulVec U (basisMatrix (vacuumLabel n))
  have hf : conjugation U (basisMatrix (vacuumLabel n)) = basisMatrix (vacuumLabel n) := by
    simp only [basisMatrix_vacuum, conjugation, mul_smul_comm, mul_one, smul_mul_assoc, hr]
  simpa only [hf, coefficient_vacuum_basis] using he

/-- The actual column basis taking normalized Pauli coordinates to vec space. -/
def pauliColumns : Matrix BellProjectorTangentCore.TwoBits (Fin 4) ℂ :=
  fun y a => unaryBasis a y.1 y.2

theorem pauliColumns_left_inverse : pauliColumns.conjTranspose * pauliColumns = 1 := by
  ext a b
  have hstar (i j : Bit) : star (unaryBasis a i j) = unaryBasis a j i :=
    congrFun (congrFun (show (unaryBasis a).conjTranspose = unaryBasis a by
      simp [unaryBasis, Matrix.conjTranspose_smul]) j) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliColumns,
    Fintype.sum_prod_type, hstar]
  rw [Finset.sum_comm]
  change Matrix.trace (unaryBasis a * unaryBasis b) = (1 : Matrix (Fin 4) (Fin 4) ℂ) a b
  rw [unaryBasis_trace_orthogonal, Matrix.one_apply]

theorem pauliColumns_right_inverse : pauliColumns * pauliColumns.conjTranspose = 1 := by
  ext y x
  have hstar (a : Fin 4) : star (unaryBasis a x.1 x.2) = unaryBasis a x.2 x.1 :=
    congrFun (congrFun (show (unaryBasis a).conjTranspose = unaryBasis a by
      simp [unaryBasis, Matrix.conjTranspose_smul]) x.2) x.1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliColumns, hstar,
    unaryBasis_kernel, Matrix.one_apply]
  simp only [Prod.ext_iff]

theorem pauliColumns_vacuum : pauliColumns.mulVec localVacuum =
    BellProjectorTangentCore.bellVector := by
  funext y
  have he := congrFun normalized_identity_is_bell y
  simpa [Matrix.mulVec, dotProduct, pauliColumns, localVacuum, vec] using he

/-- The physical normalized Bell projector is exactly the vacuum-coordinate
projector conjugated by the explicit normalized Hermitian Pauli basis. -/
theorem pauliColumns_bell_projector :
    pauliColumns * BellProjectorTangentCore.outer localVacuum localVacuum *
        pauliColumns.conjTranspose = BellProjectorTangentCore.bellProjector := by
  ext y x
  have hy := congrFun normalized_identity_is_bell y
  have hx := congrFun normalized_identity_is_bell x
  simp only [vec] at hy hx
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliColumns,
    BellProjectorTangentCore.outer, localVacuum, BellProjectorTangentCore.bellProjector,
    hy, hx]

/-! ## Exact physical collective operators -/

def localEncode (b : Fin 4 → ℂ) : OneSitePauliAlgebra.UnaryMatrix :=
  ∑ a, b a • unaryBasis a

@[simp] theorem localEncode_vacuum : localEncode localVacuum = unaryBasis 0 := by
  simp [localEncode, localVacuum]

/-- Tensor multilinearity in literal finite Pauli coordinates. -/
theorem tensor_localEncode {n : ℕ} (b : Fin n → Fin 4 → ℂ) :
    tensor (fun i => localEncode (b i)) = encode (fun p => ∏ i, b i (p i)) := by
  ext y x
  simp only [tensor, localEncode, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    encode, basisMatrix]
  rw [Fintype.prod_sum (fun (i : Fin n) (a : Fin 4) => b i a * unaryBasis a (y i) (x i))]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.prod_mul_distrib]

def oneExcitation {n : ℕ} (i : Fin n) (b : Fin 4 → ℂ) : Label n → ℂ :=
  fun p => (∏ j ∈ Finset.univ.erase i, localVacuum (p j)) * b (p i)

def tensorExcitation {n : ℕ} (i : Fin n) (b : Fin 4 → ℂ) : QubitMatrix n :=
  tensor (fun j => if j = i then localEncode b else unaryBasis 0)

theorem encode_oneExcitation {n : ℕ} (i : Fin n) (b : Fin 4 → ℂ) :
    encode (oneExcitation i b) = tensorExcitation i b := by
  have he := tensor_localEncode (fun j => if j = i then b else localVacuum)
  have hf : (fun p : Label n => ∏ j, (if j = i then b else localVacuum) (p j)) =
      oneExcitation i b := by
    funext p
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
    simp only [ite_true, oneExcitation]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  rw [hf] at he
  simpa only [tensorExcitation, apply_ite localEncode, localEncode_vacuum] using he.symm

theorem encode_sum {κ : Type*} [Fintype κ] {n : ℕ} (b : κ → Label n → ℂ) :
    encode (∑ i, b i) = ∑ i, encode (b i) :=
  map_sum (coordinates n).symm b Finset.univ

theorem encode_collectiveVector (b : Fin 4 → ℂ) (n : ℕ) :
    encode (BellProjectorTangentCore.collectiveVector localVacuum b n) =
      ∑ i : Fin n, tensorExcitation i b := by
  have he : BellProjectorTangentCore.collectiveVector localVacuum b n =
      ∑ i : Fin n, oneExcitation i b := by
    funext p
    simp [BellProjectorTangentCore.collectiveVector, oneExcitation]
  rw [he, encode_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact encode_oneExcitation i b

/-- Physical single-site insertion with identity on every untouched site. -/
def physicalSite {n : ℕ} (i : Fin n) (B : OneSitePauliAlgebra.UnaryMatrix) : QubitMatrix n :=
  fun y x => (∏ j ∈ Finset.univ.erase i, (1 : OneSitePauliAlgebra.UnaryMatrix) (y j) (x j)) *
    B (y i) (x i)

def physicalCollective (B : OneSitePauliAlgebra.UnaryMatrix) (n : ℕ) : QubitMatrix n :=
  ∑ i : Fin n, physicalSite i B

theorem tensorExcitation_eq_scaled_site {n : ℕ} (i : Fin n) (b : Fin 4 → ℂ) :
    tensorExcitation i b = rootTwo⁻¹ ^ (n - 1) • physicalSite i (localEncode b) := by
  ext y x
  change (∏ j : Fin n, (if j = i then localEncode b else unaryBasis 0) (y j) (x j)) = _
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  simp only [ite_true]
  have hp : (∏ j ∈ Finset.univ.erase i,
      (if j = i then localEncode b else unaryBasis 0) (y j) (x j)) =
      rootTwo⁻¹ ^ (n - 1) *
        ∏ j ∈ Finset.univ.erase i, (1 : OneSitePauliAlgebra.UnaryMatrix) (y j) (x j) := by
    calc
      _ = ∏ j ∈ Finset.univ.erase i, rootTwo⁻¹ *
          (1 : OneSitePauliAlgebra.UnaryMatrix) (y j) (x j) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [(Finset.mem_erase.mp hj).1, unaryBasis, unaryPauli, Matrix.smul_apply]
      _ = _ := by simp [Finset.prod_mul_distrib]
  rw [hp]
  simp only [physicalSite, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- Exact nonzero normalization relating the collective excitation vector to
the original physical collective unary observable, at every width. -/
theorem encode_collective_eq_scaled (b : Fin 4 → ℂ) (n : ℕ) :
    encode (BellProjectorTangentCore.collectiveVector localVacuum b n) =
      rootTwo⁻¹ ^ (n - 1) • physicalCollective (localEncode b) n := by
  rw [encode_collectiveVector]
  simp only [tensorExcitation_eq_scaled_site, physicalCollective, Finset.smul_sum]

theorem collective_normalization_ne_zero (n : ℕ) : rootTwo⁻¹ ^ (n - 1) ≠ 0 :=
  pow_ne_zero _ (inv_ne_zero rootTwo_ne_zero)

/-- Fixed one-excitation coordinates genuinely give collective conservation.
The premise is a vector equation; no conservation dictionary is assumed. -/
theorem physicalCollective_conserved_of_fixed {n : ℕ} (U : QubitMatrix n)
    (hl : U.conjTranspose * U = 1) (b : Fin 4 → ℂ)
    (hf : (adjointCoordinates U).mulVec
      (BellProjectorTangentCore.collectiveVector localVacuum b n) =
        BellProjectorTangentCore.collectiveVector localVacuum b n) :
    U * physicalCollective (localEncode b) n = physicalCollective (localEncode b) n * U := by
  have he := congrArg encode hf
  rw [encode_adjointCoordinates, encode_collective_eq_scaled] at he
  have hconj : conjugation U (physicalCollective (localEncode b) n) =
      physicalCollective (localEncode b) n := by
    have he' : rootTwo⁻¹ ^ (n - 1) • conjugation U (physicalCollective (localEncode b) n) =
        rootTwo⁻¹ ^ (n - 1) • physicalCollective (localEncode b) n := by
      simpa only [conjugation, mul_smul_comm, smul_mul_assoc] using he
    exact (smul_right_injective _ (collective_normalization_ne_zero n)) he'
  have hr := congrArg (fun A : QubitMatrix n => A * U) hconj
  simpa only [conjugation, mul_assoc, hl, mul_one] using hr

end

end AdditiveDichotomyRebuild.BellPauliExcitation
