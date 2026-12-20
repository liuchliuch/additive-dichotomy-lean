import AdditiveDichotomyRebuild.NativeDeterminantNormalization
import AdditiveDichotomyRebuild.UnaryCharacterExactification
import AdditiveDichotomyRebuild.HomogeneousRayReflection

/-!
# Invariance under determinant normalization

Multiplication by a unit phase preserves unitarity, the normalized
product-state condition, monomiality and the Clifford condition defined
by the full normalizer of `pauliSubgroup`. Monomial support and the
homogeneous eigenray condition are invariant under any nonzero scalar.

For the fixed phases in `NativeDeterminantNormalization` the same unary
frames, symmetry representatives and homogeneous eigenrays work before
and after normalization. These equivalences include gates of arity zero
and empty libraries, with no assumption of projective finiteness.
-/

namespace AdditiveDichotomyRebuild.NativePhaseReflection

open GateSemantics ProjectiveTower NativeDeterminantNormalization
open UnaryCharacterExactification HomogeneousRayReflection
open scoped BigOperators

noncomputable section

/-! ## Actual unit phases, state action, and both unitarity identities -/

theorem phase_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro hzero
  simp [hzero] at hz

theorem phase_inv_norm {z : ℂ} (hz : ‖z‖ = 1) : ‖z⁻¹‖ = 1 := by
  simp only [norm_inv, hz, inv_one]

/-- The converse is proved using the inverse unit phase, not by assuming
that an arbitrary nonzero scalar preserves unitarity. -/
theorem isUnitary_smul_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} {z : ℂ} (hz : ‖z‖ = 1) :
    IsUnitary (z • U) ↔ IsUnitary U := by
  constructor
  · intro h
    have hi := unitary_smul_of_norm_one h (phase_inv_norm hz)
    simpa only [smul_smul, inv_mul_cancel₀ (phase_ne_zero hz), one_smul] using hi
  · intro h
    exact unitary_smul_of_norm_one h hz

theorem applyMatrix_smul_matrix {r : ℕ} (U : QubitMatrix r)
    (z : ℂ) (ψ : State r) :
    applyMatrix (z • U) ψ = z • applyMatrix U ψ := by
  funext y
  change (∑ x : Bits r, (z * U y x) * ψ x) =
    z * ∑ x : Bits r, U y x * ψ x
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  exact mul_assoc z (U y x) (ψ x)

/-! ## Explicit global phases of normalized pure product states -/

/-- Multiply the already explicit global phase. This works unchanged when
there are no local factors: no phase is hidden in a nonexistent first qubit. -/
theorem isPureProductState_smul {r : ℕ} {ψ : State r}
    (hψ : IsPureProductState ψ) {z : ℂ} (hz : ‖z‖ = 1) :
    IsPureProductState (z • ψ) := by
  rcases hψ with ⟨v, phase, hv, hphase, rfl⟩
  refine ⟨v, z * phase, hv, ?_, ?_⟩
  · rw [norm_mul, hz, hphase, mul_one]
  · funext x
    change z * (phase * tensorState v x) = (z * phase) * tensorState v x
    exact (mul_assoc z phase (tensorState v x)).symm

theorem isPureProductState_smul_iff {r : ℕ} {ψ : State r}
    {z : ℂ} (hz : ‖z‖ = 1) :
    IsPureProductState (z • ψ) ↔ IsPureProductState ψ := by
  constructor
  · intro h
    have hi := isPureProductState_smul h (phase_inv_norm hz)
    simpa only [smul_smul, inv_mul_cancel₀ (phase_ne_zero hz), one_smul] using hi
  · intro h
    exact isPureProductState_smul h hz

theorem preservesPureProducts_smul_iff {r : ℕ} {U : QubitMatrix r}
    {z : ℂ} (hz : ‖z‖ = 1) :
    PreservesPureProducts (z • U) ↔ PreservesPureProducts U := by
  constructor
  · intro h ψ hψ
    have hh := h ψ hψ
    rw [applyMatrix_smul_matrix] at hh
    exact (isPureProductState_smul_iff hz).mp hh
  · intro h ψ hψ
    rw [applyMatrix_smul_matrix]
    exact (isPureProductState_smul_iff hz).mpr (h ψ hψ)

/-! ## Monomial support and the same unary frame -/

/-- Support alone is invariant under any nonzero scalar. This lemma does
not assert that such a scalar preserves the unitary part of the condition. -/
theorem hasMonomialSupport_smul_iff {r : ℕ} {U : QubitMatrix r}
    {z : ℂ} (hz : z ≠ 0) :
    HasMonomialSupport (z • U) ↔ HasMonomialSupport U := by
  have hentry (y x : Bits r) : (z • U) y x ≠ 0 ↔ U y x ≠ 0 := by
    change z * U y x ≠ 0 ↔ U y x ≠ 0
    simp [hz]
  simp only [HasMonomialSupport, hentry]

theorem isMonomialUnitary_smul_iff {r : ℕ} {U : QubitMatrix r}
    {z : ℂ} (hz : ‖z‖ = 1) :
    IsMonomialUnitary (z • U) ↔ IsMonomialUnitary U := by
  exact and_congr (isUnitary_smul_iff hz)
    (hasMonomialSupport_smul_iff (phase_ne_zero hz))

/-- Pull out the scalar without changing the single unary frame. -/
theorem inFrame_smul {r : ℕ} (V : UnaryFrame) (U : QubitMatrix r)
    (z : ℂ) : inFrame V (z • U) = z • inFrame V U := by
  simp only [inFrame, mul_smul_comm, smul_mul_assoc]

theorem isMonomialUnitary_inFrame_smul_iff {r : ℕ}
    (V : UnaryFrame) (U : QubitMatrix r) {z : ℂ} (hz : ‖z‖ = 1) :
    IsMonomialUnitary (inFrame V (z • U)) ↔ IsMonomialUnitary (inFrame V U) := by
  rw [inFrame_smul]
  exact isMonomialUnitary_smul_iff hz

/-! ## The full normalizer of the actual generated Pauli subgroup -/

/-- Scalar units cancel from conjugation on every ambient matrix unit,
not only on the displayed Pauli generators. -/
theorem scalarUnit_mul_conjugate {r : ℕ} (z : ℂˣ)
    (u p : AmbientGroup r) :
    (scalarUnit r z * u) * p * (scalarUnit r z * u)⁻¹ = u * p * u⁻¹ := by
  calc
    (scalarUnit r z * u) * p * (scalarUnit r z * u)⁻¹ =
        scalarUnit r z * (u * p * u⁻¹) * (scalarUnit r z)⁻¹ := by group
    _ = (u * p * u⁻¹) * scalarUnit r z * (scalarUnit r z)⁻¹ := by
      rw [scalarUnit_commute z (u * p * u⁻¹)]
    _ = u * p * u⁻¹ := by simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- Both directions of normalizer membership agree for every subgroup.
The Clifford theorem below specializes this to the concrete `pauliSubgroup`.
No finiteness or one-sided normalizer criterion is used. -/
theorem scalarUnit_mul_mem_normalizer_iff {r : ℕ}
    (H : Subgroup (AmbientGroup r)) (z : ℂˣ) (u : AmbientGroup r) :
    scalarUnit r z * u ∈ Subgroup.normalizer (H : Set (AmbientGroup r)) ↔
      u ∈ Subgroup.normalizer (H : Set (AmbientGroup r)) := by
  constructor
  · intro h
    apply Subgroup.mem_normalizer_iff.mpr
    intro p
    simpa only [scalarUnit_mul_conjugate] using
      (Subgroup.mem_normalizer_iff.mp h p)
  · intro h
    apply Subgroup.mem_normalizer_iff.mpr
    intro p
    simpa only [scalarUnit_mul_conjugate] using
      (Subgroup.mem_normalizer_iff.mp h p)

/-- The inverse witnesses may be supplied independently. Equality of the
units follows from equality of their actual matrix values. -/
theorem toMatrixUnit_smul {r : ℕ} (U : QubitMatrix r)
    (hU : IsUnitary U) {z : ℂ} (hz : z ≠ 0)
    (hzU : IsUnitary (z • U)) :
    toMatrixUnit (z • U) hzU =
      scalarUnit r (Units.mk0 z hz) * toMatrixUnit U hU := by
  apply Units.ext
  change z • U = (z • (1 : QubitMatrix r)) * U
  rw [smul_mul_assoc, one_mul]

/-- Clifford invariance uses the actual full Pauli normalizer and proves
reflection, including the unitary witness of the reflected matrix. -/
theorem isCliffordUnitary_smul_iff {r : ℕ} {U : QubitMatrix r}
    {z : ℂ} (hz : ‖z‖ = 1) :
    IsCliffordUnitary (z • U) ↔ IsCliffordUnitary U := by
  constructor
  · rintro ⟨hzU, hnormal⟩
    have hU : IsUnitary U := (isUnitary_smul_iff hz).mp hzU
    refine ⟨hU, ?_⟩
    rw [toMatrixUnit_smul U hU (phase_ne_zero hz) hzU] at hnormal
    exact (scalarUnit_mul_mem_normalizer_iff (pauliSubgroup r)
      (Units.mk0 z (phase_ne_zero hz)) (toMatrixUnit U hU)).mp hnormal
  · rintro ⟨hU, hnormal⟩
    have hzU : IsUnitary (z • U) := (isUnitary_smul_iff hz).mpr hU
    refine ⟨hzU, ?_⟩
    rw [toMatrixUnit_smul U hU (phase_ne_zero hz) hzU]
    exact (scalarUnit_mul_mem_normalizer_iff (pauliSubgroup r)
      (Units.mk0 z (phase_ne_zero hz)) (toMatrixUnit U hU)).mpr hnormal

theorem isCliffordUnitary_inFrame_smul_iff {r : ℕ}
    (V : UnaryFrame) (U : QubitMatrix r) {z : ℂ} (hz : ‖z‖ = 1) :
    IsCliffordUnitary (inFrame V (z • U)) ↔ IsCliffordUnitary (inFrame V U) := by
  rw [inFrame_smul]
  exact isCliffordUnitary_smul_iff hz

/-! ## Structural conditions of the actual normalized native library -/

theorem satisfiesProductCondition_normalizedLibrary_iff (G : GateLibrary) :
    SatisfiesProductCondition (normalizedLibrary G) ↔ SatisfiesProductCondition G := by
  constructor
  · intro h g
    exact (preservesPureProducts_smul_iff (normalizationScalar_norm G g)).mp (h g)
  · intro h g
    exact (preservesPureProducts_smul_iff (normalizationScalar_norm G g)).mpr (h g)

theorem satisfiesMonomialCondition_normalizedLibrary_iff (G : GateLibrary) :
    SatisfiesMonomialCondition (normalizedLibrary G) ↔ SatisfiesMonomialCondition G := by
  constructor
  · rintro ⟨V, h⟩
    refine ⟨V, fun g => ?_⟩
    exact (isMonomialUnitary_inFrame_smul_iff V (G.matrix g)
      (normalizationScalar_norm G g)).mp (h g)
  · rintro ⟨V, h⟩
    refine ⟨V, fun g => ?_⟩
    exact (isMonomialUnitary_inFrame_smul_iff V (G.matrix g)
      (normalizationScalar_norm G g)).mpr (h g)

theorem satisfiesCliffordCondition_normalizedLibrary_iff (G : GateLibrary) :
    SatisfiesCliffordCondition (normalizedLibrary G) ↔ SatisfiesCliffordCondition G := by
  constructor
  · rintro ⟨V, h⟩
    refine ⟨V, fun g => ?_⟩
    exact (isCliffordUnitary_inFrame_smul_iff V (G.matrix g)
      (normalizationScalar_norm G g)).mp (h g)
  · rintro ⟨V, h⟩
    refine ⟨V, fun g => ?_⟩
    exact (isCliffordUnitary_inFrame_smul_iff V (G.matrix g)
      (normalizationScalar_norm G g)).mpr (h g)

theorem inStructuralUnion_normalizedLibrary_iff (G : GateLibrary) :
    InStructuralUnion (normalizedLibrary G) ↔ InStructuralUnion G := by
  simp only [InStructuralUnion, satisfiesProductCondition_normalizedLibrary_iff,
    satisfiesMonomialCondition_normalizedLibrary_iff,
    satisfiesCliffordCondition_normalizedLibrary_iff]

/-! ## Unchanged conjugation characters, hence unchanged unary H and K -/

/-- This equality is literal adjoint conjugation. The unit-modulus premise
is essential because the operation uses `U†`, not an arbitrary inverse. -/
theorem conjugate_smul_unitPhase {ι : Type*} [Fintype ι]
    (U X : Matrix ι ι ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    conjugate (z • U) X = conjugate U X := by
  have hcancel : star z * z = 1 := by
    simpa [Complex.star_def, hz, mul_comm] using Complex.mul_conj' z
  simp only [conjugate, Matrix.conjTranspose_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, hcancel, one_smul]

/-- The character itself is unchanged; it is not merely replaced by
another existentially chosen character. -/
theorem nativeCharacter_smul_iff {r : ℕ} (A : UnaryFrame)
    (U : QubitMatrix r) (χ : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    NativeCharacter A (z • U) χ ↔ NativeCharacter A U χ := by
  simp only [NativeCharacter, conjugate_smul_unitPhase U (tensorPower A.matrix r) hz]

theorem nativeCharacter_normalizedLibrary_iff (G : GateLibrary)
    (A : UnaryFrame) (g : Fin G.size) (χ : ℂ) :
    NativeCharacter A ((normalizedLibrary G).matrix g) χ ↔
      NativeCharacter A (G.matrix g) χ :=
  nativeCharacter_smul_iff A (G.matrix g) χ (normalizationScalar_norm G g)

/-- Representative-level equality of H, with exactly the same unary A. -/
theorem projectiveUnarySymmetry_normalizedLibrary_iff (G : GateLibrary)
    (A : UnaryFrame) :
    ProjectiveUnarySymmetry (normalizedLibrary G) A ↔ ProjectiveUnarySymmetry G A := by
  constructor
  · intro h g
    obtain ⟨χ, hχ, heq⟩ := h g
    exact ⟨χ, hχ, (nativeCharacter_normalizedLibrary_iff G A g χ).mp heq⟩
  · intro h g
    obtain ⟨χ, hχ, heq⟩ := h g
    exact ⟨χ, hχ, (nativeCharacter_normalizedLibrary_iff G A g χ).mpr heq⟩

/-- Representative-level equality of K, not only preservation of H. -/
theorem exactUnarySymmetry_normalizedLibrary_iff (G : GateLibrary)
    (A : UnaryFrame) :
    ExactUnarySymmetry (normalizedLibrary G) A ↔ ExactUnarySymmetry G A := by
  constructor
  · intro h g
    exact (nativeCharacter_normalizedLibrary_iff G A g 1).mp (h g)
  · intro h g
    exact (nativeCharacter_normalizedLibrary_iff G A g 1).mpr (h g)

/-! ## Homogeneous eigenrays: eigenvalues change, rays do not -/

/-- Scaling the gate scales its eigenvalue, while retaining the same
unary vector. This algebraic identity needs no unitary premise. -/
theorem nativeHomogeneousEigenvector_smul_matrix {r : ℕ}
    {U : QubitMatrix r} {v : UnaryState} {c : ℂ}
    (h : NativeHomogeneousEigenvector U v c) (z : ℂ) :
    NativeHomogeneousEigenvector (z • U) v (z * c) := by
  unfold NativeHomogeneousEigenvector at h ⊢
  rw [applyMatrix_smul_matrix, h, smul_smul]

/-- Arbitrary nonzero gate scalars preserve these unnormalized eigenrays.
No claim that such scalars preserve unitarity is made or needed. -/
theorem nativeHomogeneousEigenray_smul_matrix_iff {r : ℕ}
    (U : QubitMatrix r) (v : UnaryState) {z : ℂ} (hz : z ≠ 0) :
    NativeHomogeneousEigenray (z • U) v ↔ NativeHomogeneousEigenray U v := by
  constructor
  · rintro ⟨hv, c, hc, heq⟩
    refine ⟨hv, z⁻¹ * c, mul_ne_zero (inv_ne_zero hz) hc, ?_⟩
    have hi := nativeHomogeneousEigenvector_smul_matrix heq z⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using hi
  · rintro ⟨hv, c, hc, heq⟩
    exact ⟨hv, z * c, mul_ne_zero hz hc,
      nativeHomogeneousEigenvector_smul_matrix heq z⟩

theorem commonHomogeneousEigenray_normalizedLibrary_iff (G : GateLibrary)
    (v : UnaryState) :
    CommonHomogeneousEigenray (normalizedLibrary G) v ↔ CommonHomogeneousEigenray G v := by
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun g => ?_⟩
    exact ((nativeHomogeneousEigenray_smul_matrix_iff (G.matrix g) v
      (normalizationScalar_ne_zero G g)).mp ⟨hv, h g⟩).2
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun g => ?_⟩
    exact ((nativeHomogeneousEigenray_smul_matrix_iff (G.matrix g) v
      (normalizationScalar_ne_zero G g)).mpr ⟨hv, h g⟩).2

theorem homogeneousRaySet_normalizedLibrary (G : GateLibrary) :
    homogeneousRaySet (normalizedLibrary G) = homogeneousRaySet G := by
  ext L
  constructor
  · rintro ⟨v, hv, hL⟩
    exact ⟨v, (commonHomogeneousEigenray_normalizedLibrary_iff G v).mp hv, hL⟩
  · rintro ⟨v, hv, hL⟩
    exact ⟨v, (commonHomogeneousEigenray_normalizedLibrary_iff G v).mpr hv, hL⟩

end

end AdditiveDichotomyRebuild.NativePhaseReflection
