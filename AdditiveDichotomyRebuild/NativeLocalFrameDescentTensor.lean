import AdditiveDichotomyRebuild.NativeLocalFrameDescentPauli

/-! Exact reflection of Clifford membership through an actual unary product,
and the support of conjugated physical swaps. -/
namespace AdditiveDichotomyRebuild.NativeLocalFrameDescent

open GateSemantics ProjectiveTower PauliSamplingCoordinates
open GlobalCommonDiagonal PortTensorFactorization
open TensorFrameReflection TensorMonomialReflection
open NativeFiniteTowerCliffordAssemblyLibrary
open NativeFiniteTowerCliffordAssemblyUnaryRays (siteOperator_conjTranspose)
open LocalAdjointProductRigidity (siteOperator_mul siteOperator_one)
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

def UnaryClifford (V : UnaryMatrix) : Prop :=
  IsCliffordUnitary (unaryQubitMatrix V)

private def unaryBitsEquiv : Bits 1 ≃ Bit where
  toFun x := x 0
  invFun b _ := b
  left_inv x := by funext i; fin_cases i; rfl
  right_inv _ := rfl

theorem unaryClifford_one : UnaryClifford 1 := by
  change IsCliffordUnitary (reindex unaryBitsEquiv unaryBitsEquiv (1 : UnaryMatrix))
  rw [reindex_one]
  exact isCliffordUnitary_one 1

theorem unary_matrix_unitary {V : UnaryMatrix} (hV : IsUnitary V) :
    IsUnitary (unaryQubitMatrix V) := reindex_isUnitary unaryBitsEquiv hV

private theorem unary_matrix_mul (V W : UnaryMatrix) :
    unaryQubitMatrix (V * W) = unaryQubitMatrix V * unaryQubitMatrix W :=
  reindex_mul unaryBitsEquiv unaryBitsEquiv unaryBitsEquiv V W

private theorem unary_matrix_adjoint (V : UnaryMatrix) :
    unaryQubitMatrix V.conjTranspose = (unaryQubitMatrix V).conjTranspose := rfl

theorem clifford_adjoint {n : ℕ} {U : QubitMatrix n} (h : IsCliffordUnitary U) :
    IsCliffordUnitary U.conjTranspose := by
  obtain ⟨hU,hN⟩ := h
  refine ⟨conjTranspose_isUnitary hU, ?_⟩
  have he : toMatrixUnit U.conjTranspose (conjTranspose_isUnitary hU) =
      (toMatrixUnit U hU)⁻¹ := Units.ext rfl
  rw [he]
  exact (Subgroup.normalizer (pauliSubgroup n : Set (AmbientGroup n))).inv_mem hN

theorem unaryClifford_adjoint {V : UnaryMatrix} (h : UnaryClifford V) :
    UnaryClifford V.conjTranspose := by
  unfold UnaryClifford
  rw [unary_matrix_adjoint]
  exact clifford_adjoint h

theorem unaryClifford_mul {V W : UnaryMatrix} (hV : UnaryClifford V) (hW : UnaryClifford W) :
    UnaryClifford (V * W) := by
  unfold UnaryClifford
  rw [unary_matrix_mul]
  exact CliffordCircuitEstimator.clifford_mul hV hW

private theorem site_unitary {n : ℕ} (i : Fin n) {V : UnaryMatrix} (hV : IsUnitary V) :
    IsUnitary (siteOperator i V) := by
  rw [siteOperator_eq_place]
  exact place_isUnitary _ (unary_matrix_unitary hV)

private theorem site_conj_site {n : ℕ} (i j : Fin n) {V : UnaryMatrix} (hV : IsUnitary V)
    (A : UnaryMatrix) :
    siteOperator i V * siteOperator j A * (siteOperator i V).conjTranspose =
      siteOperator j ((siteFactors i V j) * A * (siteFactors i V j).conjTranspose) := by
  exact tensor_conj_site (siteFactors i V) (fun k => by
    by_cases h : k = i <;> simp [siteFactors, h, hV]) j A

theorem site_clifford_iff {n : ℕ} (i : Fin n) {V : UnaryMatrix} (hV : IsUnitary V) :
    IsCliffordUnitary (siteOperator i V) ↔ UnaryClifford V := by
  rw [siteOperator_eq_place, isCliffordUnitary_place_iff _ (unary_matrix_unitary hV)]
  rfl

theorem tensor_clifford_iff {n : ℕ} (v : Fin n → UnaryMatrix) (hv : ∀ i, IsUnitary (v i)) :
    IsCliffordUnitary (tensor v) ↔ ∀ i, UnaryClifford (v i) := by
  classical
  let U := toMatrixUnit (tensor v) (tensor_unitary v hv)
  let P (i : Fin n) := toMatrixUnit (siteOperator i (v i)) (site_unitary i (hv i))
  have hon (i : Fin n) (z : Bool) :
      P i * sitePauli z i * (P i)⁻¹ = U * sitePauli z i * U⁻¹ := by
    apply Units.ext
    change siteOperator i (v i) * (sitePauli z i).val * (siteOperator i (v i)).conjTranspose =
      tensor v * (sitePauli z i).val * (tensor v).conjTranspose
    rw [sitePauli_val, site_conj_site i i (hv i), tensor_conj_site v hv]
    simp [siteFactors]
  have hoff (i j : Fin n) (z : Bool) (hij : j ≠ i) :
      P i * sitePauli z j * (P i)⁻¹ = sitePauli z j := by
    apply Units.ext
    change siteOperator i (v i) * (sitePauli z j).val * (siteOperator i (v i)).conjTranspose =
      (sitePauli z j).val
    rw [sitePauli_val, site_conj_site i j (hv i)]
    simp [siteFactors, hij]
  constructor
  · rintro ⟨hU,h⟩ i
    apply (site_clifford_iff i (hv i)).mp
    refine ⟨site_unitary i (hv i), ?_⟩
    change P i ∈ Subgroup.normalizer (pauliSubgroup n : Set (AmbientGroup n))
    apply normalizer_of_sites
    intro j z
    by_cases he : j = i
    · subst j
      rw [hon]
      exact (Subgroup.mem_normalizer_iff.mp h _).mp (sitePauli_mem z i)
    · rw [hoff _ _ _ he]
      exact sitePauli_mem z j
  · intro h
    refine ⟨tensor_unitary v hv, ?_⟩
    change U ∈ Subgroup.normalizer (pauliSubgroup n : Set (AmbientGroup n))
    apply normalizer_of_sites
    intro i z
    rw [← hon]
    obtain ⟨hu,hn⟩ := (site_clifford_iff i (hv i)).mpr (h i)
    exact (Subgroup.mem_normalizer_iff.mp hn _).mp (sitePauli_mem z i)

theorem permutation_conj_tensor {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → UnaryMatrix) :
    physicalPermutation σ * tensor v * (physicalPermutation σ).conjTranspose =
      tensor (v ∘ σ.symm) := by
  classical
  ext y x
  rw [physicalPermutation, permutationMatrix_conjTranspose, permutationMatrix_conjugate_apply]
  change (∏ i : Fin n, v i (y (σ i)) (x (σ i))) =
    ∏ i : Fin n, v (σ.symm i) (y i) (x i)
  simpa only [σ.symm_apply_apply] using
    Equiv.prod_comp σ (fun i => v (σ.symm i) (y i) (x i))

theorem tensor_conj_permutation {n : ℕ} (σ : Equiv.Perm (Fin n))
    (v : Fin n → UnaryMatrix) :
    tensor v * physicalPermutation σ * (tensor v).conjTranspose =
      tensor (fun i => v i * (v (σ.symm i)).conjTranspose) * physicalPermutation σ := by
  have he : tensor (fun i => v (σ.symm i)) =
      physicalPermutation σ * tensor v * (physicalPermutation σ).conjTranspose :=
    (permutation_conj_tensor σ v).symm
  rw [tensor_mul, ← tensor_conjTranspose, he, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hp := (permutationMatrix_isUnitary (wireAction σ)).1
  change (physicalPermutation σ).conjTranspose * physicalPermutation σ = 1 at hp
  calc
    _ = tensor v * physicalPermutation σ * (tensor v).conjTranspose *
      ((physicalPermutation σ).conjTranspose * physicalPermutation σ) := by rw [hp,mul_one]
    _ = _ := by simp only [mul_assoc]

theorem tensor_commutes_site_of_identity {n : ℕ} (v : Fin n → UnaryMatrix) (i : Fin n)
    (hi : v i = 1) (A : UnaryMatrix) :
    Commute (tensor v) (siteOperator i A) := by
  classical
  change tensor v * tensor (siteFactors i A) = tensor (siteFactors i A) * tensor v
  rw [← tensor_mul, ← tensor_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp [siteFactors, hi]
  · simp [siteFactors, h]

theorem permutation_commutes_site {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : σ i = i) (z : Bool) :
    Commute (physicalPermutation σ) (siteOperator i (axis z)) := by
  have h := sitePauli_permutation σ z i
  rw [hi] at h
  have he := congrArg (fun a : AmbientGroup n => a * physicalPermutationHom n σ) h
  simp only [mul_assoc, inv_mul_cancel, mul_one] at he
  have hm := congrArg Units.val he
  change physicalPermutation σ * siteOperator i (axis z) =
    siteOperator i (axis z) * physicalPermutation σ
  simpa only [Units.val_mul, physicalPermutationHom_val, sitePauli_val] using hm

theorem tensor_swap_commutes_spectator {n : ℕ} (v : Fin n → UnaryMatrix)
    (hv : ∀ i, IsUnitary (v i)) (i j l : Fin n) (hli : l ≠ i) (hlj : l ≠ j) (z : Bool) :
    Commute (tensor v * physicalPermutation (Equiv.swap i j) * (tensor v).conjTranspose)
      (siteOperator l (axis z)) := by
  classical
  rw [tensor_conj_permutation]
  apply Commute.mul_left
  · apply tensor_commutes_site_of_identity
    simp [Equiv.swap_apply_of_ne_of_ne hli hlj, (hv l).2]
  · exact permutation_commutes_site (Equiv.swap_apply_of_ne_of_ne hli hlj) z

theorem swap_unary_difference_clifford {n : ℕ} (v : Fin n → UnaryMatrix)
    (hv : ∀ i, IsUnitary (v i)) (i j : Fin n)
    (h : IsCliffordUnitary (tensor v * physicalPermutation (Equiv.swap i j) *
      (tensor v).conjTranspose)) :
    UnaryClifford (v j * (v i).conjTranspose) := by
  classical
  let σ := Equiv.swap i j
  rw [tensor_conj_permutation] at h
  have hc := CliffordCircuitEstimator.clifford_mul h
    (clifford_adjoint (physicalPermutation_clifford σ))
  have hu : physicalPermutation σ * (physicalPermutation σ).conjTranspose = 1 :=
    (permutationMatrix_isUnitary (wireAction σ)).2
  change IsCliffordUnitary
    ((tensor fun k => v k * (v (σ.symm k)).conjTranspose) * physicalPermutation σ *
      (physicalPermutation σ).conjTranspose) at hc
  rw [mul_assoc, hu, mul_one] at hc
  have hv' (k : Fin n) : IsUnitary (v k * (v (σ.symm k)).conjTranspose) :=
    (hv k).mul (conjTranspose_isUnitary (hv _))
  have hj := (tensor_clifford_iff (fun k => v k * (v (σ.symm k)).conjTranspose) hv').mp hc j
  simpa [σ] using hj

end
end AdditiveDichotomyRebuild.NativeLocalFrameDescent
