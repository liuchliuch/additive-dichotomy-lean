import AdditiveDichotomyRebuild.PauliTensorCore
import AdditiveDichotomyRebuild.PauliNormalForm
import AdditiveDichotomyRebuild.OneSitePauliAlgebra
import AdditiveDichotomyRebuild.MonomialCircuitEstimator
import AdditiveDichotomyRebuild.MixtureSamplerBridge

/-!
# Hermitian Pauli coordinates and the signed Clifford action

Tensor products of `I`, `X`, `Y` and `Z` give the Pauli coordinates.
An entrywise finite sum establishes completeness. Conjugation by a
unitary normalizing `GateSemantics.pauliSubgroup` permutes the Hermitian
Paulis up to signs, using the description in `PauliNormalForm`.

Assuming the full circuit matrix is Clifford in the chosen frame, the
Pauli overlap gives a bounded unbiased estimator for the transition
probability and a tail bound for its empirical mean. The framed endpoints
may be nonstabilizer states, and width zero is allowed. The results
concern the sampling distribution and its moments, without a bit-cost
bound for implementing the sampler.
-/

namespace AdditiveDichotomyRebuild.PauliSamplingCoordinates

open GateSemantics PauliNormalForm TensorFrameReflection
open MixtureEstimator MonomialCircuitEstimator
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Actual pure states, normalization, and product sampling factors -/

def density {ι : Type*} (a : ι → ℂ) : Matrix ι ι ℂ :=
  fun y x => a y * star (a x)

@[simp] theorem density_hermitian {ι : Type*} (a : ι → ℂ) :
    (density a).conjTranspose = density a := by
  ext y x
  simp [density, Matrix.conjTranspose_apply, mul_comm]

theorem density_trace {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    Matrix.trace (density a) = ((∑ x, ‖a x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, density, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro x hx
  simpa only [Complex.star_def] using Complex.mul_conj' (a x)

theorem density_square {ι : Type*} [Fintype ι] (a : ι → ℂ)
    (ha : IsUnitVector a) : density a * density a = density a := by
  have hsum : (∑ x, a x * star (a x)) = 1 := by
    change Matrix.trace (density a) = 1
    rw [density_trace, ha]
    norm_num
  ext y x
  calc
    (density a * density a) y x = (a y * star (a x)) *
        (∑ z, a z * star (a z)) := by
      simp only [Matrix.mul_apply, density, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      ring
    _ = density a y x := by rw [hsum, mul_one]; rfl

def coordinates {n : ℕ} (a : State n) : Label n → ℂ := coefficient (density a)

theorem coordinates_real {n : ℕ} (a : State n) (p : Label n) :
    (realCoefficient (density a) p : ℂ) = coordinates a p :=
  realCoefficient_cast _ (density_hermitian a) p

theorem coordinates_unit {n : ℕ} (a : State n) (ha : IsUnitVector a) :
    IsUnitVector (coordinates a) := by
  have h := pauli_parseval (density a) (density a)
  rw [density_square a ha, density_trace, ha] at h
  have hterm (p : Label n) :
      coefficient (density a) p * coefficient (density a) p =
        ((‖coordinates a p‖ ^ 2 : ℝ) : ℂ) := by
    calc
      coefficient (density a) p * coefficient (density a) p =
          coefficient (density a) p * star (coefficient (density a) p) := by
        rw [coefficient_star _ (density_hermitian a) p]
      _ = _ := by simpa only [coordinates, Complex.star_def, Complex.ofReal_pow] using
        Complex.mul_conj' (coefficient (density a) p)
  simp only [hterm] at h
  exact_mod_cast h.symm

/-- The actual real coordinates form a real Euclidean unit vector too. -/
theorem real_coordinates_unit {n : ℕ} (a : State n) (ha : IsUnitVector a) :
    (∑ p : Label n, realCoefficient (density a) p ^ 2) = 1 := by
  have h := coordinates_unit a ha
  unfold IsUnitVector at h
  have ht (p : Label n) : ‖coordinates a p‖ ^ 2 = realCoefficient (density a) p ^ 2 := by
    rw [← coordinates_real a p]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [ht] using h

def unaryCoordinates (a : UnaryState) (j : Fin 4) : ℂ :=
  Matrix.trace (unaryBasis j * density a)

theorem tensor_density {n : ℕ} (a : Fin n → UnaryState) :
    density (tensorState a) = tensor (fun i => density (a i)) := by
  ext y x
  simp [density, tensorState, tensor, Finset.prod_mul_distrib]

theorem coordinates_product {n : ℕ} (a : Fin n → UnaryState) (p : Label n) :
    coordinates (tensorState a) p = ∏ i, unaryCoordinates (a i) (p i) := by
  unfold coordinates coefficient basisMatrix
  rw [tensor_density, tensor_trace_mul]
  rfl

theorem coordinates_mass_product {n : ℕ} (a : Fin n → UnaryState) (p : Label n) :
    ‖coordinates (tensorState a) p‖ ^ 2 =
      ∏ i, ‖unaryCoordinates (a i) (p i)‖ ^ 2 := by
  rw [coordinates_product, norm_prod, Finset.prod_pow]

theorem unaryCoordinate_mass (a : UnaryState) (j : Fin 4) :
    ‖unaryCoordinates a j‖ ^ 2 = ‖Matrix.trace (unaryPauli j * density a)‖ ^ 2 / 2 := by
  have hs : ‖rootTwo‖ ^ 2 = 2 := by
    simp only [rootTwo, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact Real.sq_sqrt (by norm_num)
  simp only [unaryCoordinates, unaryBasis, smul_mul_assoc, Matrix.trace_smul,
    smul_eq_mul, norm_mul, norm_inv, mul_pow, inv_pow, hs]
  ring

def singleFunctionEquiv (α : Type*) : (Fin 1 → α) ≃ α where
  toFun f := f 0
  invFun a := fun _ => a
  left_inv f := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp only [hi]
  right_inv _ := rfl

theorem unaryCoordinates_unit (a : UnaryState) (ha : UnaryNormalized a) :
    (∑ j : Fin 4, ‖unaryCoordinates a j‖ ^ 2) = 1 := by
  let v : Fin 1 → UnaryState := fun _ => a
  have hv : IsUnitVector (tensorState v) := by
    change (∑ x : Bits 1, ‖tensorState v x‖ ^ 2) = 1
    calc
      (∑ x : Bits 1, ‖tensorState v x‖ ^ 2) =
          ∑ x : Bits 1, ‖a (x 0)‖ ^ 2 := by
        simp [tensorState, v, Fin.prod_univ_succ]
      _ = ∑ b : Bit, ‖a b‖ ^ 2 :=
        sum_equiv (singleFunctionEquiv Bit) (fun b => ‖a b‖ ^ 2)
      _ = 1 := ha
  have h := coordinates_unit (tensorState v) hv
  unfold IsUnitVector at h
  simp only [coordinates_product] at h
  have ht (p : Label 1) :
      (∏ i : Fin 1, unaryCoordinates (v i) (p i)) = unaryCoordinates a (p 0) := by
    simp [v, Fin.prod_univ_succ]
  simp only [ht] at h
  calc
    (∑ j : Fin 4, ‖unaryCoordinates a j‖ ^ 2) =
        ∑ p : Label 1, ‖unaryCoordinates a (p 0)‖ ^ 2 :=
      (sum_equiv (singleFunctionEquiv (Fin 4)) (fun j => ‖unaryCoordinates a j‖ ^ 2)).symm
    _ = 1 := h

/-- Every local factor in the product law is itself a normalized four-outcome
distribution. This is derived from unary purity, not an extra sampler input. -/
theorem unaryExpectation_mass_sum (a : UnaryState) (ha : UnaryNormalized a) :
    (∑ j : Fin 4, ‖Matrix.trace (unaryPauli j * density a)‖ ^ 2 / 2) = 1 := by
  simpa only [unaryCoordinate_mass] using unaryCoordinates_unit a ha

def endpointCoordinates (V : UnaryFrame) {n : ℕ} (x : Bits n) : Label n → ℂ :=
  coordinates (framedEndpoint V x)

theorem endpointCoordinates_unit (V : UnaryFrame) {n : ℕ} (x : Bits n) :
    IsUnitVector (endpointCoordinates V x) :=
  coordinates_unit _ (framedEndpoint_isUnitVector V x)

theorem endpointCoordinates_real (V : UnaryFrame) {n : ℕ} (x : Bits n) (p : Label n) :
    (realCoefficient (density (framedEndpoint V x)) p : ℂ) = endpointCoordinates V x p :=
  coordinates_real _ _

theorem endpointCoordinates_real_unit (V : UnaryFrame) {n : ℕ} (x : Bits n) :
    (∑ p : Label n, realCoefficient (density (framedEndpoint V x)) p ^ 2) = 1 :=
  real_coordinates_unit _ (framedEndpoint_isUnitVector V x)

theorem endpoint_unary_mass_sum (V : UnaryFrame) {n : ℕ}
    (x : Bits n) (i : Fin n) :
    (∑ j : Fin 4, ‖Matrix.trace (unaryPauli j * density (endpointFactor V x i))‖ ^ 2 / 2) = 1 :=
  unaryExpectation_mass_sum _ (endpointFactor_normalized V x i)

theorem endpointCoordinates_mass_product (V : UnaryFrame) {n : ℕ}
    (x : Bits n) (p : Label n) :
    ‖endpointCoordinates V x p‖ ^ 2 =
      ∏ i, ‖Matrix.trace (unaryPauli (p i) * density (endpointFactor V x i))‖ ^ 2 / 2 := by
  unfold endpointCoordinates
  rw [framedEndpoint_eq_tensorState, coordinates_mass_product]
  apply Finset.prod_congr rfl
  intro i hi
  exact unaryCoordinate_mass _ _

@[simp] theorem endpointCoordinates_zero (V : UnaryFrame) (x : Bits 0) (p : Label 0) :
    endpointCoordinates V x p = 1 := by
  unfold endpointCoordinates
  rw [framedEndpoint_eq_tensorState, coordinates_product]
  simp

/-! ## The basis belongs to the ORIGINAL generated Pauli group -/

def xMask : Fin 4 → Bit := ![0, 1, 1, 0]
def zMask : Fin 4 → Bit := ![0, 0, 1, 1]
def localPhase : Fin 4 → ℂ := ![1, 1, Complex.I, 1]

def maskLabel {n : ℕ} (a b : Bits n) : Label n :=
  fun i => if a i = 0 then (if b i = 0 then 0 else 3)
    else (if b i = 0 then 1 else 2)

@[simp] theorem xMask_maskLabel {n : ℕ} (a b : Bits n) (i : Fin n) :
    xMask (maskLabel a b i) = a i := by
  rcases bit_eq_zero_or_one (a i) with ha | ha <;>
    rcases bit_eq_zero_or_one (b i) with hb | hb <;>
      simp [maskLabel, xMask, ha, hb]

@[simp] theorem zMask_maskLabel {n : ℕ} (a b : Bits n) (i : Fin n) :
    zMask (maskLabel a b i) = b i := by
  rcases bit_eq_zero_or_one (a i) with ha | ha <;>
    rcases bit_eq_zero_or_one (b i) with hb | hb <;>
      simp [maskLabel, zMask, ha, hb]

def pauliPhase {n : ℕ} (p : Label n) : ℂ := ∏ i, localPhase (p i)

theorem localPhase_fourth (j : Fin 4) : localPhase j ^ 4 = 1 := by
  fin_cases j <;> norm_num [localPhase, pow_succ]

theorem pauliPhase_fourth {n : ℕ} (p : Label n) : pauliPhase p ^ 4 = 1 := by
  simp only [pauliPhase, ← Finset.prod_pow, localPhase_fourth, Finset.prod_const_one]

theorem pauliPhase_ne_zero {n : ℕ} (p : Label n) : pauliPhase p ≠ 0 :=
  fourthRoot_ne_zero (pauliPhase_fourth p)

theorem unaryPauli_normal (j : Fin 4) (y x : Bit) :
    unaryPauli j y x = if y = xorBit (xMask j) x then
      localPhase j * bitSign (zMask j) x else 0 := by
  fin_cases j <;> fin_cases y <;> fin_cases x <;>
    simp [unaryPauli, pauliX, pauliY, pauliZ, xMask, zMask, localPhase,
      xorBit, flipBit, bitSign, Matrix.one_apply]

/-- Fixes the Y phase as iXZ, rather than incorrectly identifying Y with XZ. -/
theorem pauli_normal {n : ℕ} (p : Label n) :
    pauli p = normalMatrix (pauliPhase p) (fun i => xMask (p i))
      (fun i => zMask (p i)) := by
  ext y x
  by_cases h : y = xorBits (fun i => xMask (p i)) x
  · have he (i : Fin n) : y i = xorBit (xMask (p i)) (x i) := congrFun h i
    simp only [pauli, tensor, unaryPauli_normal, he, ite_true, normalMatrix,
      ite_eq_left h, pauliPhase, character, Finset.prod_mul_distrib]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    change y i ≠ xorBit (xMask (p i)) (x i) at hi
    simp only [normalMatrix, if_neg h, pauli, tensor, unaryPauli_normal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

def pauliUnit {n : ℕ} (p : Label n) : (QubitMatrix n)ˣ :=
  toMatrixUnit (pauli p) ⟨by simp, by simp⟩

theorem pauliUnit_mem {n : ℕ} (p : Label n) : pauliUnit p ∈ pauliSubgroup n := by
  apply (mem_pauliSubgroup_iff (pauliUnit p)).mpr
  exact ⟨pauliPhase p, (fun i => xMask (p i)), (fun i => zMask (p i)),
    pauliPhase_fourth p, pauli_normal p⟩

theorem normalMatrix_smul {n : ℕ} (d c : ℂ) (a b : Bits n) :
    d • normalMatrix c a b = normalMatrix (d * c) a b := by
  ext y x
  by_cases h : y = xorBits a x <;> simp [normalMatrix, h, mul_assoc]

theorem normalMatrix_eq_scalar_pauli {n : ℕ} (c : ℂ) (a b : Bits n) :
    normalMatrix c a b = (c / pauliPhase (maskLabel a b)) • pauli (maskLabel a b) := by
  rw [pauli_normal, normalMatrix_smul]
  simp only [xMask_maskLabel, zMask_maskLabel]
  congr 1
  exact (div_mul_cancel₀ c (pauliPhase_ne_zero _)).symm

/-! ## Derive, rather than assume, the actual signed permutation -/

def conjugate {n : ℕ} (U A : QubitMatrix n) : QubitMatrix n := U * A * U.conjTranspose

theorem conjugate_smul {n : ℕ} (U A : QubitMatrix n) (c : ℂ) :
    conjugate U (c • A) = c • conjugate U A := by
  simp only [conjugate, mul_smul_comm, smul_mul_assoc]

theorem conjugate_mul {n : ℕ} (U : QubitMatrix n) (hU : IsUnitary U)
    (A B : QubitMatrix n) : conjugate U A * conjugate U B = conjugate U (A * B) := by
  unfold conjugate
  calc
    (U * A * U.conjTranspose) * (U * B * U.conjTranspose) =
        U * A * (U.conjTranspose * U) * B * U.conjTranspose := by
      simp only [mul_assoc]
    _ = U * (A * B) * U.conjTranspose := by
      rw [hU.1]
      simp only [mul_one, mul_assoc]

theorem trace_conjugate {n : ℕ} (U : QubitMatrix n) (hU : IsUnitary U)
    (A : QubitMatrix n) : Matrix.trace (conjugate U A) = Matrix.trace A := by
  unfold conjugate
  rw [Matrix.trace_mul_comm]
  rw [← mul_assoc, hU.1, one_mul]

theorem trace_conjugate_pair {n : ℕ} (U : QubitMatrix n) (hU : IsUnitary U)
    (A B : QubitMatrix n) :
    Matrix.trace (conjugate U A * conjugate U B) = Matrix.trace (A * B) := by
  rw [conjugate_mul U hU, trace_conjugate U hU]

/-- Generated Pauli membership gives a scalar Pauli; its square being I
forces precisely a real sign. No abstract permutation representation enters. -/
theorem exists_signed_pauli_image {n : ℕ} (U : QubitMatrix n)
    (hU : IsCliffordUnitary U) (p : Label n) :
    ∃ q : Label n, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      conjugate U (pauli p) = (s : ℂ) • pauli q := by
  rcases hU with ⟨hunit, hnormal⟩
  let u := toMatrixUnit U hunit
  have hmem : u * pauliUnit p * u⁻¹ ∈ pauliSubgroup n :=
    (Subgroup.mem_normalizer_iff.mp hnormal (pauliUnit p)).mp (pauliUnit_mem p)
  obtain ⟨c, a, b, hc, he⟩ := (mem_pauliSubgroup_iff _).mp hmem
  change conjugate U (pauli p) = normalMatrix c a b at he
  rw [normalMatrix_eq_scalar_pauli] at he
  let q := maskLabel a b
  let d := c / pauliPhase q
  change conjugate U (pauli p) = d • pauli q at he
  have hd : d ^ 2 = 1 := by
    have hs : (d ^ 2) • (1 : QubitMatrix n) = 1 := by
      calc
        (d ^ 2) • (1 : QubitMatrix n) =
            (d • pauli q) * (d • pauli q) := by
          simp [smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]
        _ = conjugate U (pauli p) * conjugate U (pauli p) := by rw [he]
        _ = 1 := by
          rw [conjugate_mul U hunit, pauli_square]
          simpa [conjugate] using hunit.2
    have hz := congrFun (congrFun hs (zeroBits n)) (zeroBits n)
    simpa using hz
  have hz : (d - 1) * (d + 1) = 0 := by
    calc
      _ = d ^ 2 - 1 := by ring
      _ = 0 := by rw [hd]; ring
  rcases mul_eq_zero.mp hz with hplus | hminus
  · have h : d = 1 := sub_eq_zero.mp hplus
    exact ⟨q, 1, Or.inl rfl, by simpa only [h, Complex.ofReal_one] using he⟩
  · have h : d = -1 := add_eq_zero_iff_eq_neg.mp hminus
    exact ⟨q, -1, Or.inr rfl, by simpa only [h, Complex.ofReal_neg, Complex.ofReal_one] using he⟩

def imageLabel {n : ℕ} (U : QubitMatrix n) (hU : IsCliffordUnitary U)
    (p : Label n) : Label n := Classical.choose (exists_signed_pauli_image U hU p)

def imageSign {n : ℕ} (U : QubitMatrix n) (hU : IsCliffordUnitary U)
    (p : Label n) : ℝ := Classical.choose (Classical.choose_spec (exists_signed_pauli_image U hU p))

theorem imageSign_cases {n : ℕ} (U : QubitMatrix n) (hU : IsCliffordUnitary U)
    (p : Label n) : imageSign U hU p = 1 ∨ imageSign U hU p = -1 :=
  (Classical.choose_spec (Classical.choose_spec (exists_signed_pauli_image U hU p))).1

theorem signed_pauli_image {n : ℕ} (U : QubitMatrix n) (hU : IsCliffordUnitary U)
    (p : Label n) : conjugate U (pauli p) =
      (imageSign U hU p : ℂ) • pauli (imageLabel U hU p) :=
  (Classical.choose_spec (Classical.choose_spec (exists_signed_pauli_image U hU p))).2

theorem signed_basis_image {n : ℕ} (U : QubitMatrix n) (hU : IsCliffordUnitary U)
    (p : Label n) : conjugate U (basisMatrix p) =
      (imageSign U hU p : ℂ) • basisMatrix (imageLabel U hU p) := by
  rw [basisMatrix_eq_scale_pauli, conjugate_smul, signed_pauli_image U hU p,
    basisMatrix_eq_scale_pauli, smul_smul, smul_smul]
  congr 1
  ring

theorem imageLabel_injective {n : ℕ} (U : QubitMatrix n) (hU : IsCliffordUnitary U) :
    Function.Injective (imageLabel U hU) := by
  intro p q hpq
  by_contra hne
  have h := trace_conjugate_pair U hU.choose (basisMatrix p) (basisMatrix q)
  rw [signed_basis_image U hU p, signed_basis_image U hU q] at h
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul,
    smul_eq_mul, basisMatrix_trace_orthogonal, if_pos hpq, if_neg hne, mul_one] at h
  rcases imageSign_cases U hU p with hp | hp <;>
    rcases imageSign_cases U hU q with hq | hq <;> simp [hp, hq] at h

/-- Finite injectivity constructs the inverse as well. The inverse is not
assumed and does not request any physical inverse gate from the library. -/
def signedPermutation {n : ℕ} (U : QubitMatrix n) (hU : IsCliffordUnitary U) :
    Equiv.Perm (Label n) :=
  Equiv.ofBijective (imageLabel U hU)
    ⟨imageLabel_injective U hU, Finite.surjective_of_injective (imageLabel_injective U hU)⟩

def signedPhase {n : ℕ} (U : QubitMatrix n) (hU : IsCliffordUnitary U) : Label n → ℂ :=
  fun p => (imageSign U hU p : ℂ)

theorem signedPhase_norm {n : ℕ} (U : QubitMatrix n) (hU : IsCliffordUnitary U)
    (p : Label n) : ‖signedPhase U hU p‖ = 1 := by
  rcases imageSign_cases U hU p with hp | hp <;> simp [signedPhase, hp]

theorem clifford_signed_pauli_action {n : ℕ} (U : QubitMatrix n)
    (hU : IsCliffordUnitary U) (p : Label n) :
    conjugate U (pauli p) =
      signedPhase U hU p • pauli (signedPermutation U hU p) :=
  signed_pauli_image U hU p

theorem clifford_signed_basis_action {n : ℕ} (U : QubitMatrix n)
    (hU : IsCliffordUnitary U) (p : Label n) :
    conjugate U (basisMatrix p) =
      signedPhase U hU p • basisMatrix (signedPermutation U hU p) :=
  signed_basis_image U hU p

/-! ## Actual density overlap and the existing bounded estimator -/

theorem conjugate_sum_smul {n : ℕ} {κ : Type*} [Fintype κ]
    (U : QubitMatrix n) (c : κ → ℂ) (A : κ → QubitMatrix n) :
    conjugate U (∑ k, c k • A k) = ∑ k, c k • conjugate U (A k) := by
  simp only [conjugate, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]

theorem clifford_trace_eq_overlap {n : ℕ} (U : QubitMatrix n)
    (hU : IsCliffordUnitary U) (a b : State n) :
    Matrix.trace (conjugate U (density a) * density b) =
      overlap (coordinates a) (coordinates b) (signedPhase U hU) (signedPermutation U hU) := by
  conv_lhs => rw [pauli_complete (density a)]
  rw [conjugate_sum_smul, trace_sum_smul_mul]
  unfold overlap numerator
  apply Finset.sum_congr rfl
  intro p hp
  rw [clifford_signed_basis_action, smul_mul_assoc, Matrix.trace_smul]
  change coefficient (density a) p *
      (signedPhase U hU p * coefficient (density b) (signedPermutation U hU p)) =
    star (coefficient (density b) (signedPermutation U hU p)) *
      signedPhase U hU p * coefficient (density a) p
  rw [coefficient_star _ (density_hermitian b)]
  ring

theorem conjugate_density {n : ℕ} (U : QubitMatrix n) (a : State n) :
    conjugate U (density a) = density (applyMatrix U a) := by
  ext y x
  simp only [conjugate, Matrix.mul_apply, density, applyMatrix,
    Matrix.conjTranspose_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  ring

theorem density_trace_overlap {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    Matrix.trace (density a * density b) =
      ((‖∑ x, star (b x) * a x‖ ^ 2 : ℝ) : ℂ) := by
  calc
    Matrix.trace (density a * density b) =
        (∑ x, star (b x) * a x) * star (∑ x, star (b x) * a x) := by
      simp only [trace_mul_entries, density, star_sum, star_mul, star_star,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = _ := by simpa only [Complex.star_def, Complex.ofReal_pow] using
      Complex.mul_conj' (∑ x, star (b x) * a x)

theorem framed_transition {n : ℕ} (V : UnaryFrame) (U : QubitMatrix n)
    (x y : Bits n) :
    (∑ z, star (framedEndpoint V y z) *
      applyMatrix (inFrame V U) (framedEndpoint V x) z) = U y x := by
  have he := congrFun (congrFun (unframe_matrix V U) y) x
  rw [← he]
  simp only [framedEndpoint, Matrix.conjTranspose_apply, star_star, applyMatrix,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  ring

/-- Exact original complete-endpoint probability, without any stabilizer
restriction on the endpoints. Only whole-matrix Clifford closure is input. -/
theorem probability_eq_pauli_overlap {G : GateLibrary} (V : UnaryFrame)
    {n : ℕ} (c : Circuit G n) (hC : IsCliffordUnitary (inFrame V (evaluate c)))
    (x y : Bits n) :
    (probability c x y : ℂ) = overlap (endpointCoordinates V x) (endpointCoordinates V y)
      (signedPhase (inFrame V (evaluate c)) hC) (signedPermutation (inFrame V (evaluate c)) hC) := by
  unfold endpointCoordinates
  rw [← clifford_trace_eq_overlap (inFrame V (evaluate c)) hC
    (framedEndpoint V x) (framedEndpoint V y)]
  rw [conjugate_density, density_trace_overlap, framed_transition]
  rfl

/-- The bounded estimator now estimates probability itself, not an
amplitude whose modulus would subsequently have to be squared. -/
theorem native_clifford_bounded_estimator {G : GateLibrary} (V : UnaryFrame)
    {n : ℕ} (c : Circuit G n) (hC : IsCliffordUnitary (inFrame V (evaluate c)))
    (x y : Bits n) :
    let a := endpointCoordinates V x
    let b := endpointCoordinates V y
    let π := signedPermutation (inFrame V (evaluate c)) hC
    let ω := signedPhase (inFrame V (evaluate c)) hC
    (∀ p, 0 ≤ mixtureMass a b π p) ∧
      (∑ p, mixtureMass a b π p) = 1 ∧
      finiteExpectation (mixtureMass a b π) (estimator a b ω π) = (probability c x y : ℂ) ∧
      (∀ p, ‖estimator a b ω π p‖ ≤ 1) := by
  dsimp only
  obtain ⟨hpos, hsum, hexpect, hbound⟩ := bounded_mixture_estimator
    (endpointCoordinates V x) (endpointCoordinates V y)
    (signedPhase (inFrame V (evaluate c)) hC) (signedPermutation (inFrame V (evaluate c)) hC)
    (endpointCoordinates_unit V x) (endpointCoordinates_unit V y)
    (signedPhase_norm (inFrame V (evaluate c)) hC)
  exact ⟨hpos, hsum, hexpect.trans (probability_eq_pauli_overlap V c hC x y).symm, hbound⟩

def pauliSamplerPMF {G : GateLibrary} (V : UnaryFrame) {n : ℕ}
    (c : Circuit G n) (hC : IsCliffordUnitary (inFrame V (evaluate c)))
    (x y : Bits n) : PMF (Label n) :=
  MixtureSamplerBridge.mixtureSamplerPMF (endpointCoordinates V x) (endpointCoordinates V y)
    (signedPermutation (inFrame V (evaluate c)) hC)
    (endpointCoordinates_unit V x) (endpointCoordinates_unit V y)

def pauliEstimator {G : GateLibrary} (V : UnaryFrame) {n : ℕ}
    (c : Circuit G n) (hC : IsCliffordUnitary (inFrame V (evaluate c)))
    (x y : Bits n) : Label n → ℂ :=
  estimator (endpointCoordinates V x) (endpointCoordinates V y)
    (signedPhase (inFrame V (evaluate c)) hC) (signedPermutation (inFrame V (evaluate c)) hC)

@[simp] theorem pauliSamplerPMF_toReal {G : GateLibrary} (V : UnaryFrame) {n : ℕ}
    (c : Circuit G n) (hC : IsCliffordUnitary (inFrame V (evaluate c)))
    (x y : Bits n) (p : Label n) :
    (pauliSamplerPMF V c hC x y p).toReal =
      mixtureMass (endpointCoordinates V x) (endpointCoordinates V y)
        (signedPermutation (inFrame V (evaluate c)) hC) p :=
  MixtureSamplerBridge.mixtureSamplerPMF_toReal _ _ _ _ _ _

section Probability

open MeasureTheory ProbabilityTheory MixtureConcentration MixtureSamplerBridge

local instance labelMeasurableSpace (n : ℕ) : MeasurableSpace (Label n) := ⊤
local instance labelMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (Label n) := ⟨fun _ => trivial⟩

theorem integral_pauli_empiricalMean {G : GateLibrary} (V : UnaryFrame) {n : ℕ}
    (c : Circuit G n) (hC : IsCliffordUnitary (inFrame V (evaluate c)))
    (x y : Bits n) (N : ℕ) (hN : 0 < N) :
    (∫ xs, empiricalMean (pauliEstimator V c hC x y) N xs
      ∂iidLaw (pauliSamplerPMF V c hC x y) N) = (probability c x y : ℂ) := by
  unfold pauliEstimator pauliSamplerPMF
  rw [integral_sampler_empirical_estimator _ _ _ _ _ _ N hN,
    ← probability_eq_pauli_overlap V c hC x y]

/-- The iid law is the actual fair-coin branch sampler, not an assumed
concentration oracle. The target here is probability, without re-squaring. -/
theorem pauli_empiricalMean_tail {G : GateLibrary} (V : UnaryFrame) {n : ℕ}
    (c : Circuit G n) (hC : IsCliffordUnitary (inFrame V (evaluate c)))
    (x y : Bits n) (N : ℕ) (hN : 0 < N) (η : ℝ) (hη : 0 ≤ η) :
    (iidLaw (pauliSamplerPMF V c hC x y) N).real
      {xs | η < ‖empiricalMean (pauliEstimator V c hC x y) N xs -
        (probability c x y : ℂ)‖} ≤ 4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) := by
  rw [probability_eq_pauli_overlap V c hC x y]
  exact sampler_complex_tail _ _ _ _ (endpointCoordinates_unit V x)
    (endpointCoordinates_unit V y) (signedPhase_norm (inFrame V (evaluate c)) hC) N hN η hη

end Probability

end

end AdditiveDichotomyRebuild.PauliSamplingCoordinates
