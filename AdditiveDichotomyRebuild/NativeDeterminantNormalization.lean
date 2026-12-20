import AdditiveDichotomyRebuild.ProjectiveTower

/-!
# Determinant normalization of native gates

For each native gate of dimension `d`, choose a `d`th root of its inverse
determinant. Algebraic closedness of `ℂ` supplies the root,
`IsAlgebraic.of_pow` gives algebraicity, and unitarity gives modulus one.
The choice is independent of the register width.

The width groups in `ProjectiveTower` have the same projective image
before and after normalization, although their linear lifts may differ.
-/

namespace AdditiveDichotomyRebuild.NativeDeterminantNormalization

open GateSemantics ProjectiveTower
open scoped BigOperators

noncomputable section

/-! ## Algebraic determinants and actual complex roots -/

/-- Determinants of matrices with algebraic entries are algebraic.
Compute the determinant in the subalgebra of algebraic complex numbers,
then use the actual coefficient inclusion. -/
theorem matrix_det_algebraic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : ∀ y x, IsAlgebraic ℚ (U y x)) :
    IsAlgebraic ℚ U.det := by
  let A : Matrix ι ι (Subalgebra.algebraicClosure ℚ ℂ) :=
    fun y x => ⟨U y x, hU y x⟩
  have hA : IsAlgebraic ℚ
      ((Subalgebra.algebraicClosure ℚ ℂ).val A.det) := A.det.property
  have hmap : (Subalgebra.algebraicClosure ℚ ℂ).val A.det = U.det :=
    (Subalgebra.algebraicClosure ℚ ℂ).val.map_det A
  exact hmap ▸ hA

/-- The determinant modulus is derived from the literal adjoint inverse
identity. It is not an extra obligation in the normalization data. -/
theorem unitary_det_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) : ‖U.det‖ = 1 := by
  have hdet : star U.det * U.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one]
      using congrArg Matrix.det hU.1
  have hnorm : ‖U.det‖ * ‖U.det‖ = 1 := by
    simpa only [norm_mul, norm_star, norm_one] using congrArg norm hdet
  nlinarith [norm_nonneg U.det]

theorem unitary_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) : U.det ≠ 0 := by
  intro hz
  have h := unitary_det_norm hU
  simp [hz] at h

/-- Genuine existence of an algebraic unit-modulus determinant-correcting
scalar. The exponent is positive even at native arity zero (`2^0 = 1`). -/
theorem exists_normalizationScalar {r : ℕ} (U : QubitMatrix r)
    (hU : IsUnitary U) (hAlg : ∀ y x, IsAlgebraic ℚ (U y x)) :
    ∃ z : ℂ, IsAlgebraic ℚ z ∧ ‖z‖ = 1 ∧ z ^ (2 ^ r) = U.det⁻¹ := by
  have hd : 0 < 2 ^ r := pow_pos (by decide : 0 < (2 : ℕ)) r
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (U.det⁻¹) hd
  have hAlgPow : IsAlgebraic ℚ (z ^ (2 ^ r)) := by
    rw [hz]
    exact (matrix_det_algebraic U hAlg).inv
  have hNormPow : ‖z‖ ^ (2 ^ r) = (1 : ℝ) ^ (2 ^ r) := by
    rw [← norm_pow, hz, norm_inv, unitary_det_norm hU]
    simp
  refine ⟨z, IsAlgebraic.of_pow hd hAlgPow, ?_, hz⟩
  exact (pow_left_inj₀ (norm_nonneg z) zero_le_one (Nat.ne_of_gt hd)).mp hNormPow

/-- Multiplication by a complex scalar of modulus one preserves both
adjoint inverse identities of the concrete matrix. -/
theorem unitary_smul_of_norm_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) {z : ℂ} (hz : ‖z‖ = 1) :
    IsUnitary (z • U) := by
  have hleft : star z * z = 1 := by
    simpa [Complex.star_def, hz] using Complex.conj_mul' z
  have hright : z * star z = 1 := by
    simpa [Complex.star_def, hz] using Complex.mul_conj' z
  constructor
  · rw [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, hleft, one_smul, hU.1]
  · rw [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, hright, one_smul, hU.2]

/-! ## One fixed phase per native gate, retaining every label and arity -/

def normalizationScalar (G : GateLibrary) (g : Fin G.size) : ℂ :=
  Classical.choose
    (exists_normalizationScalar (G.matrix g) (G.unitary g) (G.algebraic g))

theorem normalizationScalar_spec (G : GateLibrary) (g : Fin G.size) :
    IsAlgebraic ℚ (normalizationScalar G g) ∧
      ‖normalizationScalar G g‖ = 1 ∧
      normalizationScalar G g ^ (2 ^ G.arity g) = (G.matrix g).det⁻¹ :=
  Classical.choose_spec
    (exists_normalizationScalar (G.matrix g) (G.unitary g) (G.algebraic g))

theorem normalizationScalar_algebraic (G : GateLibrary) (g : Fin G.size) :
    IsAlgebraic ℚ (normalizationScalar G g) := (normalizationScalar_spec G g).1

@[simp] theorem normalizationScalar_norm (G : GateLibrary) (g : Fin G.size) :
    ‖normalizationScalar G g‖ = 1 := (normalizationScalar_spec G g).2.1

theorem normalizationScalar_pow (G : GateLibrary) (g : Fin G.size) :
    normalizationScalar G g ^ (2 ^ G.arity g) = (G.matrix g).det⁻¹ :=
  (normalizationScalar_spec G g).2.2

/-- At arity zero the gate dimension is one, so the phase is the inverse determinant. -/
theorem normalizationScalar_of_arity_zero (G : GateLibrary) (g : Fin G.size)
    (hzero : G.arity g = 0) :
    normalizationScalar G g = (G.matrix g).det⁻¹ := by
  simpa only [hzero, pow_zero, pow_one] using normalizationScalar_pow G g

theorem normalizationScalar_ne_zero (G : GateLibrary) (g : Fin G.size) :
    normalizationScalar G g ≠ 0 := by
  intro hz
  have h := normalizationScalar_norm G g
  simp [hz] at h

def normalizationScalarUnit (G : GateLibrary) (g : Fin G.size) : ℂˣ :=
  Units.mk0 (normalizationScalar G g) (normalizationScalar_ne_zero G g)

@[simp] theorem normalizationScalarUnit_val (G : GateLibrary) (g : Fin G.size) :
    (normalizationScalarUnit G g : ℂ) = normalizationScalar G g := rfl

/-- A genuine finite library, with actual unitary matrices and algebraic
entries. Empty libraries require no choice of a default gate or phase. -/
def normalizedLibrary (G : GateLibrary) : GateLibrary where
  size := G.size
  arity := G.arity
  matrix g := normalizationScalar G g • G.matrix g
  unitary g := unitary_smul_of_norm_one (G.unitary g) (normalizationScalar_norm G g)
  algebraic g y x :=
    (normalizationScalar_algebraic G g).mul (G.algebraic g y x)

@[simp] theorem normalizedLibrary_size (G : GateLibrary) :
    (normalizedLibrary G).size = G.size := rfl

@[simp] theorem normalizedLibrary_arity (G : GateLibrary) (g : Fin G.size) :
    (normalizedLibrary G).arity g = G.arity g := rfl

@[simp] theorem normalizedLibrary_matrix (G : GateLibrary) (g : Fin G.size) :
    (normalizedLibrary G).matrix g = normalizationScalar G g • G.matrix g := rfl

@[simp] theorem normalizedLibrary_maxArity (G : GateLibrary) :
    (normalizedLibrary G).maxArity = G.maxArity := rfl

/-- Every normalized native gate has determinant exactly one, not merely
unit modulus. The basis cardinal is the actual `2^arity` bitstring count. -/
@[simp] theorem normalizedLibrary_det_one (G : GateLibrary) (g : Fin G.size) :
    Matrix.det ((normalizedLibrary G).matrix g) = 1 := by
  change Matrix.det (normalizationScalar G g • G.matrix g) = 1
  rw [Matrix.det_smul]
  have hcard : Fintype.card (Bits (G.arity g)) = 2 ^ G.arity g := by
    simp [Bits, Bit]
  rw [hcard, normalizationScalar_pow, inv_mul_cancel₀ (unitary_det_ne_zero (G.unitary g))]

/-! ## Ordered placements and actual projective generators -/

theorem place_smul {k n : ℕ} (p : Placement k n) (z : ℂ) (U : QubitMatrix k) :
    place p (z • U) = z • place p U := by
  classical
  ext y x
  by_cases h : AgreeOff p y x <;> simp [place, h]

def normalizeApplication {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) : GateApplication (normalizedLibrary G) n where
  gate := a.gate
  placement := a.placement

def denormalizeApplication {G : GateLibrary} {n : ℕ}
    (a : GateApplication (normalizedLibrary G) n) : GateApplication G n where
  gate := a.gate
  placement := a.placement

@[simp] theorem denormalize_normalizeApplication {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) : denormalizeApplication (normalizeApplication a) = a := rfl

@[simp] theorem normalize_denormalizeApplication {G : GateLibrary} {n : ℕ}
    (a : GateApplication (normalizedLibrary G) n) :
    normalizeApplication (denormalizeApplication a) = a := rfl

@[simp] theorem normalizeApplication_matrix {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) :
    (normalizeApplication a).matrix = normalizationScalar G a.gate • a.matrix :=
  place_smul a.placement (normalizationScalar G a.gate) (G.matrix a.gate)

theorem nativeGateUnit_normalizeApplication {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) :
    nativeGateUnit (normalizeApplication a) =
      scalarUnit n (normalizationScalarUnit G a.gate) * nativeGateUnit a := by
  apply Units.ext
  change (normalizeApplication a).matrix =
    ((normalizationScalarUnit G a.gate : ℂ) • (1 : QubitMatrix n)) * a.matrix
  rw [normalizationScalarUnit_val, smul_mul_assoc, one_mul,
    normalizeApplication_matrix]

@[simp] theorem projectivize_nativeGateUnit_normalizeApplication
    {G : GateLibrary} {n : ℕ} (a : GateApplication G n) :
    projectivize n (nativeGateUnit (normalizeApplication a)) =
      projectivize n (nativeGateUnit a) := by
  rw [nativeGateUnit_normalizeApplication, projectivize_scalar_mul]

/-- Equality of the literal projectivized native generating sets. -/
theorem nativeGenerator_projective_images_eq (G : GateLibrary) (n : ℕ) :
    projectivize n '' nativeGenerators (normalizedLibrary G) n =
      projectivize n '' nativeGenerators G n := by
  ext u
  constructor
  · rintro ⟨v, ⟨a, rfl⟩, hv⟩
    refine ⟨nativeGateUnit (denormalizeApplication a),
      ⟨denormalizeApplication a, rfl⟩, ?_⟩
    have ha := projectivize_nativeGateUnit_normalizeApplication (denormalizeApplication a)
    exact ha.symm.trans hv
  · rintro ⟨v, ⟨a, rfl⟩, hv⟩
    exact ⟨nativeGateUnit (normalizeApplication a), ⟨normalizeApplication a, rfl⟩,
      (projectivize_nativeGateUnit_normalizeApplication a).trans hv⟩

/-- This equality is in the original ambient quotient, not an abstract
isomorphism or a quotient by the generated subgroup's center. -/
theorem nativeProjectiveWidthGroup_normalizedLibrary (G : GateLibrary) (n : ℕ) :
    nativeProjectiveWidthGroup (normalizedLibrary G) n = nativeProjectiveWidthGroup G n := by
  simp only [nativeProjectiveWidthGroup, nativeWidthGroup, MonoidHom.map_closure]
  rw [nativeGenerator_projective_images_eq]

theorem widthGenerator_projective_images_eq (G : GateLibrary) (n : ℕ) :
    projectivize n '' widthGenerators (normalizedLibrary G) n =
      projectivize n '' widthGenerators G n := by
  simp only [widthGenerators, Set.image_union, nativeGenerator_projective_images_eq]

/-- Normalizing native phases preserves every actual projective width
group, including physical wire permutations and width zero. -/
theorem projectiveWidthGroup_normalizedLibrary (G : GateLibrary) (n : ℕ) :
    projectiveWidthGroup (normalizedLibrary G) n = projectiveWidthGroup G n := by
  simp only [projectiveWidthGroup, widthGroup, MonoidHom.map_closure]
  rw [widthGenerator_projective_images_eq]

theorem allWidthsProjectivelyFinite_normalizedLibrary_iff (G : GateLibrary) :
    AllWidthsProjectivelyFinite (normalizedLibrary G) ↔ AllWidthsProjectivelyFinite G := by
  simp only [AllWidthsProjectivelyFinite, projectiveWidthGroup_normalizedLibrary]

theorem hasInfiniteProjectiveWidth_normalizedLibrary_iff (G : GateLibrary) :
    HasInfiniteProjectiveWidth (normalizedLibrary G) ↔ HasInfiniteProjectiveWidth G := by
  simp only [HasInfiniteProjectiveWidth, projectiveWidthGroup_normalizedLibrary]

/-! ## Exact circuit amplitudes retain only one global phase -/

def normalizeCircuit {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    Circuit (normalizedLibrary G) n := c.map normalizeApplication

/-- This recursive order matches the chronological matrix product. The
factor uses only the fixed native phases, with multiplicity in the word. -/
def circuitNormalizationScalar {G : GateLibrary} {n : ℕ} : Circuit G n → ℂ
  | [] => 1
  | a :: c => circuitNormalizationScalar c * normalizationScalar G a.gate

@[simp] theorem circuitNormalizationScalar_norm {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) : ‖circuitNormalizationScalar c‖ = 1 := by
  induction c with
  | nil => simp [circuitNormalizationScalar]
  | cons a c ih => simp [circuitNormalizationScalar, norm_mul, ih]

theorem evaluate_normalizeCircuit {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    evaluate (normalizeCircuit c) = circuitNormalizationScalar c • evaluate c := by
  induction c with
  | nil => simp [normalizeCircuit, circuitNormalizationScalar, evaluate]
  | cons a c ih =>
      change evaluate (normalizeCircuit c) * (normalizeApplication a).matrix =
        (circuitNormalizationScalar c * normalizationScalar G a.gate) •
          (evaluate c * a.matrix)
      rw [ih, normalizeApplication_matrix, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem amplitude_normalizeCircuit {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) (x y : Bits n) :
    amplitude (normalizeCircuit c) x y =
      circuitNormalizationScalar c * amplitude c x y := by
  exact congrArg (fun M : QubitMatrix n => M y x) (evaluate_normalizeCircuit c)

@[simp] theorem modulus_normalizeCircuit {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) (x y : Bits n) :
    modulus (normalizeCircuit c) x y = modulus c x y := by
  simp [modulus, amplitude_normalizeCircuit, norm_mul]

@[simp] theorem probability_normalizeCircuit {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) (x y : Bits n) :
    probability (normalizeCircuit c) x y = probability c x y := by
  simp [probability]

end

end AdditiveDichotomyRebuild.NativeDeterminantNormalization
