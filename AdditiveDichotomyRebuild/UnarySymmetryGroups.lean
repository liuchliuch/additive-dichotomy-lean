import AdditiveDichotomyRebuild.NativePhaseReflection

/-!
# Unitary and projective unary symmetry groups

Quotienting the full group of unitary 2 × 2 complex matrices by its
scalar unitaries gives `PU2`. The unary symmetries up to phase and
the exact unary symmetries descend to subgroups `H G` and `K G` of
`PU2`. The native characters on `H G` take values in `{1, -1}` and
have common kernel `KInH G`, so `K G` is normal in `H G`.

The subgroup identities for tensor squares and phase normalization
hold without finiteness assumptions on the symmetry groups. Empty
libraries and zero-arity gates are allowed.
-/

namespace AdditiveDichotomyRebuild.UnarySymmetryGroups

open GateSemantics TensorMonomialReflection TensorFrameReflection
open UnaryCharacterExactification NativePhaseReflection

noncomputable section

/-! ## U(2) on the literal unary basis, with no abstract group oracle -/

abbrev UnaryMatrixUnits := UnaryMatrixˣ

theorem unaryUnit_inv_matrix (u : UnaryMatrixUnits)
    (hu : IsUnitary (u : UnaryMatrix)) :
    ((u⁻¹ : UnaryMatrixUnits) : UnaryMatrix) =
      (u : UnaryMatrix).conjTranspose := by
  calc
    ((u⁻¹ : UnaryMatrixUnits) : UnaryMatrix) =
        ((u⁻¹ : UnaryMatrixUnits) : UnaryMatrix) * 1 := by simp
    _ = ((u⁻¹ : UnaryMatrixUnits) : UnaryMatrix) *
        ((u : UnaryMatrix) * (u : UnaryMatrix).conjTranspose) := by rw [hu.2]
    _ = (u : UnaryMatrix).conjTranspose := by rw [← mul_assoc]; simp

def unaryUnitarySubgroup : Subgroup UnaryMatrixUnits where
  carrier := {u | IsUnitary (u : UnaryMatrix)}
  one_mem' := isUnitary_one
  mul_mem' := by
    intro A B hA hB
    exact hA.mul hB
  inv_mem' := by
    intro A hA
    change IsUnitary ((A⁻¹ : UnaryMatrixUnits) : UnaryMatrix)
    rw [unaryUnit_inv_matrix A hA]
    exact conjTranspose_isUnitary hA

/-- The group structure is inherited from actual matrix units. -/
abbrev U2 := unaryUnitarySubgroup

def matrix (A : U2) : UnaryMatrix := (A.val : UnaryMatrix)

@[simp] theorem matrix_one : matrix (1 : U2) = 1 := rfl
@[simp] theorem matrix_mul (A B : U2) : matrix (A * B) = matrix A * matrix B := rfl
@[simp] theorem matrix_inv (A : U2) : matrix A⁻¹ = (matrix A).conjTranspose :=
  unaryUnit_inv_matrix A.val A.property

theorem matrix_unitary (A : U2) : IsUnitary (matrix A) := A.property

@[ext] theorem U2.ext {A B : U2} (h : matrix A = matrix B) : A = B := by
  apply Subtype.ext
  exact Units.ext h

/-- Forget only the group packaging, retaining the literal unary matrix. -/
def toFrame (A : U2) : UnaryFrame := ⟨matrix A, matrix_unitary A⟩

/-- Every existing unitary representative supplies an actual element of U(2). -/
def ofFrame (A : UnaryFrame) : U2 :=
  ⟨{ val := A.matrix
     inv := A.matrix.conjTranspose
     val_inv := A.unitary.2
     inv_val := A.unitary.1 }, A.unitary⟩

@[simp] theorem matrix_ofFrame (A : UnaryFrame) : matrix (ofFrame A) = A.matrix := rfl
@[simp] theorem ofFrame_toFrame (A : U2) : ofFrame (toFrame A) = A := U2.ext rfl
@[simp] theorem toFrame_ofFrame (A : UnaryFrame) : toFrame (ofFrame A) = A := by
  cases A
  rfl

/-- This homomorphism is the literal homogeneous tensor power. Its laws
are the entrywise finite-sum theorems, not assumptions on a representation. -/
def tensorPowerHom (r : ℕ) : U2 →* (QubitMatrix r)ˣ where
  toFun A := toMatrixUnit (tensorPower (matrix A) r)
    (tensorPower_isUnitary (matrix_unitary A) r)
  map_one' := by
    apply Units.ext
    exact tensorPower_one r
  map_mul' A B := by
    apply Units.ext
    exact tensorPower_mul (matrix A) (matrix B) r

@[simp] theorem tensorPowerHom_matrix (r : ℕ) (A : U2) :
    (tensorPowerHom r A : QubitMatrix r) = tensorPower (matrix A) r := rfl

/-! ## Native character equations: identity, products, and inverses -/

@[simp] theorem nativeCharacter_one {r : ℕ} {U : QubitMatrix r}
    (hU : IsUnitary U) : NativeCharacter (toFrame (1 : U2)) U 1 := by
  change conjugate U (tensorPower 1 r) = 1 • tensorPower 1 r
  rw [tensorPower_one, conjugate_one hU, one_smul]

theorem nativeCharacter_mul {r : ℕ} (A B : U2)
    {U : QubitMatrix r} (hU : IsUnitary U) {χ ψ : ℂ}
    (hA : NativeCharacter (toFrame A) U χ)
    (hB : NativeCharacter (toFrame B) U ψ) :
    NativeCharacter (toFrame (A * B)) U (χ * ψ) := by
  change conjugate U (tensorPower (matrix A * matrix B) r) =
    (χ * ψ) • tensorPower (matrix A * matrix B) r
  rw [tensorPower_mul, conjugate_mul hU]
  change conjugate U (tensorPower (matrix A) r) =
    χ • tensorPower (matrix A) r at hA
  change conjugate U (tensorPower (matrix B) r) =
    ψ • tensorPower (matrix B) r at hB
  rw [hA, hB]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

theorem conjugate_conjTranspose {ι : Type*} [Fintype ι]
    (U X : Matrix ι ι ℂ) :
    conjugate U X.conjTranspose = (conjugate U X).conjTranspose := by
  simp only [conjugate, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, mul_assoc]

/-- Inversion is an actual adjoint identity. Complex conjugation of χ is
derived, even before the subsequent theorem restricts χ to a sign. -/
theorem nativeCharacter_inv {r : ℕ} (A : U2) (U : QubitMatrix r) {χ : ℂ}
    (hA : NativeCharacter (toFrame A) U χ) :
    NativeCharacter (toFrame A⁻¹) U (star χ) := by
  change conjugate U (tensorPower (matrix A) r) =
    χ • tensorPower (matrix A) r at hA
  change conjugate U (tensorPower (matrix A⁻¹) r) =
    star χ • tensorPower (matrix A⁻¹) r
  rw [matrix_inv, tensorPower_conjTranspose, conjugate_conjTranspose,
    hA, Matrix.conjTranspose_smul]

def liftedH (G : GateLibrary) : Subgroup U2 where
  carrier := {A | ProjectiveUnarySymmetry G (toFrame A)}
  one_mem' := by
    intro g
    exact ⟨1, one_ne_zero, nativeCharacter_one (G.unitary g)⟩
  mul_mem' := by
    intro A B hA hB g
    obtain ⟨χ, hχ, eχ⟩ := hA g
    obtain ⟨ψ, hψ, eψ⟩ := hB g
    exact ⟨χ * ψ, mul_ne_zero hχ hψ,
      nativeCharacter_mul A B (G.unitary g) eχ eψ⟩
  inv_mem' := by
    intro A hA g
    obtain ⟨χ, hχ, eχ⟩ := hA g
    refine ⟨star χ, ?_, nativeCharacter_inv A (G.matrix g) eχ⟩
    simpa only [star_ne_zero] using hχ

def liftedK (G : GateLibrary) : Subgroup U2 where
  carrier := {A | ExactUnarySymmetry G (toFrame A)}
  one_mem' := by
    intro g
    exact nativeCharacter_one (G.unitary g)
  mul_mem' := by
    intro A B hA hB g
    simpa only [mul_one] using
      nativeCharacter_mul A B (G.unitary g) (hA g) (hB g)
  inv_mem' := by
    intro A hA g
    simpa only [star_one] using nativeCharacter_inv A (G.matrix g) (hA g)

theorem liftedK_le_liftedH (G : GateLibrary) : liftedK G ≤ liftedH G :=
  fun _ h => exactUnarySymmetry_projective h

/-! ## The ambient scalar unitary subgroup, not the center of H -/

def scalarUnitaries : Subgroup U2 where
  carrier := {A | ∃ z : ℂ, matrix A = z • (1 : UnaryMatrix)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro A B ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨z * w, ?_⟩
    rw [matrix_mul, hz, hw]
    rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
  inv_mem' := by
    rintro A ⟨z, hz⟩
    refine ⟨star z, ?_⟩
    rw [matrix_inv, hz, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]

theorem scalar_coefficient_ne_zero (A : U2) {z : ℂ}
    (hz : matrix A = z • (1 : UnaryMatrix)) : z ≠ 0 := by
  intro hzero
  exact unitary_ne_zero (matrix_unitary A) (by simpa [hzero] using hz)

/-- Unitarity of the scalar is a conclusion of membership, not an omitted
side condition. In particular the quotient does not collapse nonunit phases. -/
theorem scalar_coefficient_star_mul (A : U2) {z : ℂ}
    (hz : matrix A = z • (1 : UnaryMatrix)) : star z * z = 1 := by
  have he := (matrix_unitary A).1
  rw [hz, Matrix.conjTranspose_smul, Matrix.conjTranspose_one] at he
  have hs : (star z * z) • (1 : UnaryMatrix) = (1 : ℂ) • (1 : UnaryMatrix) := by
    rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul] at he
    simpa only [one_smul] using he
  exact scalarIdentity_injective hs

theorem scalar_coefficient_norm (A : U2) {z : ℂ}
    (hz : matrix A = z • (1 : UnaryMatrix)) : ‖z‖ = 1 := by
  have h := congrArg norm (scalar_coefficient_star_mul A hz)
  have hs : ‖z‖ * ‖z‖ = 1 := by simpa only [norm_mul, norm_star, norm_one] using h
  nlinarith [norm_nonneg z]

/-- Every unit-modulus scalar occurs in the subgroup. This includes all
ambient phases, independently of the chosen native gate library. -/
def scalarPhase (z : ℂ) (hz : ‖z‖ = 1) : U2 :=
  ofFrame ⟨z • (1 : UnaryMatrix),
    NativeDeterminantNormalization.unitary_smul_of_norm_one isUnitary_one hz⟩

@[simp] theorem matrix_scalarPhase (z : ℂ) (hz : ‖z‖ = 1) :
    matrix (scalarPhase z hz) = z • (1 : UnaryMatrix) := rfl

theorem scalarPhase_mem (z : ℂ) (hz : ‖z‖ = 1) :
    scalarPhase z hz ∈ scalarUnitaries := ⟨z, rfl⟩

/-- Precisely the full ambient unit-modulus scalar matrices. -/
theorem mem_scalarUnitaries_iff_unitPhase (A : U2) :
    A ∈ scalarUnitaries ↔
      ∃ z : ℂ, ‖z‖ = 1 ∧ matrix A = z • (1 : UnaryMatrix) := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, scalar_coefficient_norm A hz, hz⟩
  · rintro ⟨z, hz, hA⟩
    exact ⟨z, hA⟩

theorem scalarUnitaries_commute {S : U2} (hS : S ∈ scalarUnitaries) (A : U2) :
    S * A = A * S := by
  obtain ⟨z, hz⟩ := hS
  apply U2.ext
  rw [matrix_mul, matrix_mul, hz]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

instance scalarUnitaries_normal : scalarUnitaries.Normal where
  conj_mem := by
    intro S hS A
    have hcomm := scalarUnitaries_commute hS A
    have heq : A * S * A⁻¹ = S := by
      rw [← hcomm, mul_assoc, mul_inv_cancel, mul_one]
    simpa only [heq] using hS

/-- Actual PU(2), formed in the whole ambient U(2). -/
abbrev PU2 := U2 ⧸ scalarUnitaries

def projectivize : U2 →* PU2 := QuotientGroup.mk' scalarUnitaries

theorem projectivize_eq_one_iff (A : U2) :
    projectivize A = 1 ↔ A ∈ scalarUnitaries := by
  change (QuotientGroup.mk A : PU2) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]

/-- Equality in PU(2) is exactly scalar equivalence of the literal matrices.
The nonzero coefficient is forced by their existing unitarity. -/
theorem projectivize_eq_iff (A B : U2) :
    projectivize A = projectivize B ↔
      ∃ z : ℂ, z ≠ 0 ∧ matrix B = z • matrix A := by
  constructor
  · intro h
    have hker : projectivize (A⁻¹ * B) = 1 := by rw [map_mul, map_inv, h]; simp
    obtain ⟨z, hz⟩ := (projectivize_eq_one_iff (A⁻¹ * B)).mp hker
    refine ⟨z, scalar_coefficient_ne_zero (A⁻¹ * B) hz, ?_⟩
    calc
      matrix B = matrix A * matrix (A⁻¹ * B) := by rw [← matrix_mul]; simp
      _ = z • matrix A := by rw [hz, mul_smul_comm, mul_one]
  · rintro ⟨z, hz, hB⟩
    have hker : projectivize (A⁻¹ * B) = 1 := by
      apply (projectivize_eq_one_iff (A⁻¹ * B)).mpr
      refine ⟨z, ?_⟩
      rw [matrix_mul, hB, mul_smul_comm, ← matrix_mul, inv_mul_cancel, matrix_one]
    have he := congrArg (fun q : PU2 => projectivize A * q) hker
    simpa only [map_mul, map_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_one]
      using he.symm

/-- The coefficient in projective equality is in fact a unit phase. -/
theorem projectivize_eq_iff_unitPhase (A B : U2) :
    projectivize A = projectivize B ↔
      ∃ z : ℂ, ‖z‖ = 1 ∧ matrix B = z • matrix A := by
  constructor
  · intro h
    obtain ⟨z, hz, hB⟩ := (projectivize_eq_iff A B).mp h
    have hs : matrix (A⁻¹ * B) = z • (1 : UnaryMatrix) := by
      rw [matrix_mul, hB, mul_smul_comm, ← matrix_mul, inv_mul_cancel, matrix_one]
    exact ⟨z, scalar_coefficient_norm (A⁻¹ * B) hs, hB⟩
  · rintro ⟨z, hz, hB⟩
    exact (projectivize_eq_iff A B).mpr ⟨z, phase_ne_zero hz, hB⟩

/-! ## Scalar invariance in A itself, retaining the same character -/

theorem matrix_smul_cancel {ι κ : Type*} {X Y : Matrix ι κ ℂ}
    {z : ℂ} (hz : z ≠ 0) (h : z • X = z • Y) : X = Y := by
  ext i j
  exact mul_left_cancel₀ hz (congrFun (congrFun h i) j)

/-- This is invariance in the unary representative A, distinct from the
native-gate phase invariance already proved in `NativePhaseReflection`.
It is valid even for arity zero and for arbitrary nonzero z. -/
theorem nativeCharacter_scalar_representative_iff {r : ℕ} (A B : U2)
    {z : ℂ} (hz : z ≠ 0) (hB : matrix B = z • matrix A)
    (U : QubitMatrix r) (χ : ℂ) :
    NativeCharacter (toFrame B) U χ ↔ NativeCharacter (toFrame A) U χ := by
  change conjugate U (tensorPower (matrix B) r) = χ • tensorPower (matrix B) r ↔
    conjugate U (tensorPower (matrix A) r) = χ • tensorPower (matrix A) r
  rw [hB, tensorPower_smul, conjugate_smul]
  rw [smul_comm χ (z ^ r) (tensorPower (matrix A) r)]
  constructor
  · exact matrix_smul_cancel (pow_ne_zero r hz)
  · intro h
    exact congrArg (fun X => (z ^ r) • X) h

theorem nativeCharacter_projectivize_eq_iff {r : ℕ} (A B : U2)
    (h : projectivize A = projectivize B) (U : QubitMatrix r) (χ : ℂ) :
    NativeCharacter (toFrame B) U χ ↔ NativeCharacter (toFrame A) U χ := by
  obtain ⟨z, hz, hB⟩ := (projectivize_eq_iff A B).mp h
  exact nativeCharacter_scalar_representative_iff A B hz hB U χ

theorem liftedH_projectivize_eq_iff (G : GateLibrary) (A B : U2)
    (h : projectivize A = projectivize B) : B ∈ liftedH G ↔ A ∈ liftedH G := by
  constructor <;> intro hmem g <;> obtain ⟨χ, hχ, eχ⟩ := hmem g
  · exact ⟨χ, hχ, (nativeCharacter_projectivize_eq_iff A B h (G.matrix g) χ).mp eχ⟩
  · exact ⟨χ, hχ, (nativeCharacter_projectivize_eq_iff A B h (G.matrix g) χ).mpr eχ⟩

theorem liftedK_projectivize_eq_iff (G : GateLibrary) (A B : U2)
    (h : projectivize A = projectivize B) : B ∈ liftedK G ↔ A ∈ liftedK G := by
  constructor <;> intro hmem g
  · exact (nativeCharacter_projectivize_eq_iff A B h (G.matrix g) 1).mp (hmem g)
  · exact (nativeCharacter_projectivize_eq_iff A B h (G.matrix g) 1).mpr (hmem g)

theorem scalarUnitaries_le_liftedK (G : GateLibrary) : scalarUnitaries ≤ liftedK G := by
  intro A hA
  have hq : projectivize (1 : U2) = projectivize A := by
    rw [map_one, (projectivize_eq_one_iff A).mpr hA]
  exact (liftedK_projectivize_eq_iff G 1 A hq).mpr (liftedK G).one_mem

theorem scalarUnitaries_le_liftedH (G : GateLibrary) : scalarUnitaries ≤ liftedH G :=
  (scalarUnitaries_le_liftedK G).trans (liftedK_le_liftedH G)

/-! ## H and K are actual subgroups of the same ambient PU(2) -/

def H (G : GateLibrary) : Subgroup PU2 := (liftedH G).map projectivize

def K (G : GateLibrary) : Subgroup PU2 := (liftedK G).map projectivize

theorem projectivize_mem_H_iff (G : GateLibrary) (A : U2) :
    projectivize A ∈ H G ↔ ProjectiveUnarySymmetry G (toFrame A) := by
  constructor
  · intro h
    obtain ⟨B, hB, hBA⟩ := Subgroup.mem_map.mp h
    exact (liftedH_projectivize_eq_iff G A B hBA.symm).mp hB
  · intro h
    exact Subgroup.mem_map.mpr ⟨A, h, rfl⟩

theorem projectivize_mem_K_iff (G : GateLibrary) (A : U2) :
    projectivize A ∈ K G ↔ ExactUnarySymmetry G (toFrame A) := by
  constructor
  · intro h
    obtain ⟨B, hB, hBA⟩ := Subgroup.mem_map.mp h
    exact (liftedK_projectivize_eq_iff G A B hBA.symm).mp hB
  · intro h
    exact Subgroup.mem_map.mpr ⟨A, h, rfl⟩

/-- Interfaces for the pre-existing raw `UnaryFrame` predicates. -/
theorem frame_mem_H_iff (G : GateLibrary) (A : UnaryFrame) :
    projectivize (ofFrame A) ∈ H G ↔ ProjectiveUnarySymmetry G A := by
  simpa only [toFrame_ofFrame] using projectivize_mem_H_iff G (ofFrame A)

theorem frame_mem_K_iff (G : GateLibrary) (A : UnaryFrame) :
    projectivize (ofFrame A) ∈ K G ↔ ExactUnarySymmetry G A := by
  simpa only [toFrame_ofFrame] using projectivize_mem_K_iff G (ofFrame A)

theorem K_le_H (G : GateLibrary) : K G ≤ H G := by
  intro q hq
  obtain ⟨A, hA, hqA⟩ := Subgroup.mem_map.mp hq
  exact Subgroup.mem_map.mpr ⟨A, liftedK_le_liftedH G hA, hqA⟩

/-! ## Actual native character homomorphisms on H -/

/-- Choice selects a representative only. The following invariance theorem
ensures no result, character, or subgroup depends on that selection. -/
def representative (G : GateLibrary) (q : H G) : U2 :=
  Classical.choose (Subgroup.mem_map.mp q.property)

theorem representative_mem (G : GateLibrary) (q : H G) :
    representative G q ∈ liftedH G :=
  (Classical.choose_spec (Subgroup.mem_map.mp q.property)).1

theorem projectivize_representative (G : GateLibrary) (q : H G) :
    projectivize (representative G q) = (q : PU2) :=
  (Classical.choose_spec (Subgroup.mem_map.mp q.property)).2

def characterValue (G : GateLibrary) (g : Fin G.size) (q : H G) : ℂ :=
  Classical.choose (representative_mem G q g)

theorem characterValue_ne_zero (G : GateLibrary) (g : Fin G.size) (q : H G) :
    characterValue G g q ≠ 0 :=
  (Classical.choose_spec (representative_mem G q g)).1

theorem characterValue_spec (G : GateLibrary) (g : Fin G.size) (q : H G) :
    NativeCharacter (toFrame (representative G q)) (G.matrix g) (characterValue G g q) :=
  (Classical.choose_spec (representative_mem G q g)).2

/-- The chosen value satisfies the equation on EVERY representative of q. -/
theorem characterValue_spec_of_representative (G : GateLibrary) (g : Fin G.size)
    (q : H G) (A : U2) (hA : projectivize A = (q : PU2)) :
    NativeCharacter (toFrame A) (G.matrix g) (characterValue G g q) := by
  have hq : projectivize A = projectivize (representative G q) :=
    hA.trans (projectivize_representative G q).symm
  exact (nativeCharacter_projectivize_eq_iff A (representative G q) hq
    (G.matrix g) (characterValue G g q)).mp (characterValue_spec G g q)

theorem characterValue_sign (G : GateLibrary) (g : Fin G.size) (q : H G) :
    characterValue G g q = 1 ∨ characterValue G g q = -1 :=
  nativeCharacter_sign _ (G.unitary g) (characterValue_spec G g q)

@[simp] theorem characterValue_one (G : GateLibrary) (g : Fin G.size) :
    characterValue G g (1 : H G) = 1 := by
  have hq : projectivize (1 : U2) = ((1 : H G) : PU2) := map_one projectivize
  exact nativeCharacter_unique (toFrame (1 : U2)) (G.matrix g)
    (characterValue_spec_of_representative G g 1 1 hq)
    (nativeCharacter_one (G.unitary g))

theorem characterValue_mul (G : GateLibrary) (g : Fin G.size) (q p : H G) :
    characterValue G g (q * p) = characterValue G g q * characterValue G g p := by
  have hrep : projectivize (representative G q * representative G p) =
      ((q * p : H G) : PU2) := by
    rw [map_mul, projectivize_representative, projectivize_representative]
    rfl
  exact nativeCharacter_unique (toFrame (representative G q * representative G p))
    (G.matrix g)
    (characterValue_spec_of_representative G g (q * p) _ hrep)
    (nativeCharacter_mul _ _ (G.unitary g)
      (characterValue_spec G g q) (characterValue_spec G g p))

/-- The codomain is the actual complex unit group, with sign-valued image
proved below. No multiplicative character is assumed in the construction. -/
def nativeCharacterHom (G : GateLibrary) (g : Fin G.size) : H G →* ℂˣ where
  toFun q := Units.mk0 (characterValue G g q) (characterValue_ne_zero G g q)
  map_one' := by
    apply Units.ext
    exact characterValue_one G g
  map_mul' q p := by
    apply Units.ext
    exact characterValue_mul G g q p

@[simp] theorem nativeCharacterHom_value (G : GateLibrary) (g : Fin G.size) (q : H G) :
    (nativeCharacterHom G g q : ℂ) = characterValue G g q := rfl

theorem nativeCharacterHom_sign (G : GateLibrary) (g : Fin G.size) (q : H G) :
    (nativeCharacterHom G g q : ℂ) = 1 ∨
      (nativeCharacterHom G g q : ℂ) = -1 := characterValue_sign G g q

/-- Inverse multiplicativity is now a theorem of the constructed homomorphism. -/
theorem nativeCharacterHom_inv (G : GateLibrary) (g : Fin G.size) (q : H G) :
    nativeCharacterHom G g q⁻¹ = (nativeCharacterHom G g q)⁻¹ := map_inv _ _

theorem mem_K_iff_nativeCharacters_one (G : GateLibrary) (q : H G) :
    (q : PU2) ∈ K G ↔ ∀ g, nativeCharacterHom G g q = 1 := by
  have hK : (q : PU2) ∈ K G ↔
      ExactUnarySymmetry G (toFrame (representative G q)) := by
    rw [← projectivize_representative G q]
    exact projectivize_mem_K_iff G (representative G q)
  rw [hK]
  constructor
  · intro h g
    apply Units.ext
    exact nativeCharacter_unique _ (G.matrix g) (characterValue_spec G g q) (h g)
  · intro h g
    have hc : characterValue G g q = 1 := congrArg (fun z : ℂˣ => (z : ℂ)) (h g)
    simpa only [hc] using characterValue_spec G g q

/-- K regarded as a subgroup of H; normality is asserted here, not in PU(2). -/
def KInH (G : GateLibrary) : Subgroup (H G) := (K G).comap (H G).subtype

theorem KInH_eq_iInf_ker (G : GateLibrary) :
    KInH G = ⨅ g : Fin G.size, (nativeCharacterHom G g).ker := by
  ext q
  change (q : PU2) ∈ K G ↔ q ∈ ⨅ g : Fin G.size, (nativeCharacterHom G g).ker
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker]
  exact mem_K_iff_nativeCharacters_one G q

instance KInH_normal (G : GateLibrary) : (KInH G).Normal where
  conj_mem := by
    intro q hq p
    change ((p * q * p⁻¹ : H G) : PU2) ∈ K G
    apply (mem_K_iff_nativeCharacters_one G (p * q * p⁻¹)).mpr
    intro g
    have hχ := (mem_K_iff_nativeCharacters_one G q).mp hq g
    simp only [map_mul, map_inv, hχ, mul_one, mul_inv_cancel]

/-! ## Square exactification as equality of actual PU(2) subgroups -/

theorem liftedH_tensorSquareLibrary (G : GateLibrary) :
    liftedH (tensorSquareLibrary G) = liftedH G := by
  ext A
  exact projectiveUnarySymmetry_tensorSquareLibrary_iff G (toFrame A)

theorem liftedK_tensorSquareLibrary (G : GateLibrary) :
    liftedK (tensorSquareLibrary G) = liftedH G := by
  ext A
  exact exactUnarySymmetry_tensorSquareLibrary_iff G (toFrame A)

theorem H_tensorSquareLibrary (G : GateLibrary) : H (tensorSquareLibrary G) = H G := by
  unfold H
  rw [liftedH_tensorSquareLibrary]

theorem K_tensorSquareLibrary (G : GateLibrary) : K (tensorSquareLibrary G) = H G := by
  unfold K H
  rw [liftedK_tensorSquareLibrary]

/-- The manuscript's unconditional H = K square reduction, at subgroup
level and in the same PU(2), without assuming either unary group is finite. -/
theorem K_eq_H_tensorSquareLibrary (G : GateLibrary) :
    K (tensorSquareLibrary G) = H (tensorSquareLibrary G) := by
  rw [K_tensorSquareLibrary, H_tensorSquareLibrary]

/-- On the same projective unary point, squaring the native gate squares
its character. Subtype membership proofs do not choose a different ray. -/
theorem nativeCharacterHom_tensorSquare_value (G : GateLibrary) (g : Fin G.size)
    (q : PU2) (hq : q ∈ H G) (hqs : q ∈ H (tensorSquareLibrary G)) :
    (nativeCharacterHom (tensorSquareLibrary G) g ⟨q, hqs⟩ : ℂ) =
      (nativeCharacterHom G g ⟨q, hq⟩ : ℂ) *
        (nativeCharacterHom G g ⟨q, hq⟩ : ℂ) := by
  let A := representative G ⟨q, hq⟩
  have hA : projectivize A = q := projectivize_representative G ⟨q, hq⟩
  have hs := characterValue_spec_of_representative (tensorSquareLibrary G) g
    ⟨q, hqs⟩ A hA
  have ho := nativeCharacter_tensorSquare (toFrame A) (G.matrix g)
    (characterValue_spec G g ⟨q, hq⟩)
  exact nativeCharacter_unique (toFrame A) (tensorSquareQubits (G.matrix g)) hs ho

/-! ## Fixed native normalization changes neither subgroup -/

theorem H_normalizedLibrary (G : GateLibrary) :
    H (NativeDeterminantNormalization.normalizedLibrary G) = H G := by
  have h : liftedH (NativeDeterminantNormalization.normalizedLibrary G) = liftedH G := by
    ext A
    exact projectiveUnarySymmetry_normalizedLibrary_iff G (toFrame A)
  unfold H
  rw [h]

theorem K_normalizedLibrary (G : GateLibrary) :
    K (NativeDeterminantNormalization.normalizedLibrary G) = K G := by
  have h : liftedK (NativeDeterminantNormalization.normalizedLibrary G) = liftedK G := by
    ext A
    exact exactUnarySymmetry_normalizedLibrary_iff G (toFrame A)
  unfold K
  rw [h]

/-! ## Empty libraries and zero arity remain included -/

theorem liftedK_eq_top_of_size_zero (G : GateLibrary) (hG : G.size = 0) :
    liftedK G = ⊤ := by
  apply top_unique
  intro A hA g
  have hg := g.isLt
  omega

theorem H_eq_top_of_size_zero (G : GateLibrary) (hG : G.size = 0) : H G = ⊤ := by
  apply top_unique
  intro q hq
  refine Quotient.inductionOn q ?_
  intro A
  apply (projectivize_mem_H_iff G A).mpr
  apply liftedK_le_liftedH G
  rw [liftedK_eq_top_of_size_zero G hG]
  trivial

theorem K_eq_top_of_size_zero (G : GateLibrary) (hG : G.size = 0) : K G = ⊤ := by
  apply top_unique
  intro q hq
  refine Quotient.inductionOn q ?_
  intro A
  apply (projectivize_mem_K_iff G A).mpr
  change A ∈ liftedK G
  rw [liftedK_eq_top_of_size_zero G hG]
  trivial

theorem nativeCharacterHom_eq_one_of_zero_arity (G : GateLibrary)
    (g : Fin G.size) (hg : G.arity g = 0) (q : H G) :
    nativeCharacterHom G g q = 1 := by
  apply Units.ext
  have hc := characterValue_spec G g q
  have hU := G.unitary g
  have hzero : ∀ (r : ℕ) (U : QubitMatrix r), r = 0 → IsUnitary U →
      NativeCharacter (toFrame (representative G q)) U (characterValue G g q) →
      characterValue G g q = 1 := by
    intro r U hr hunit hchar
    subst r
    exact unary_character_zero_arity hunit hchar
  exact hzero (G.arity g) (G.matrix g) hg hU hc

end

end AdditiveDichotomyRebuild.UnarySymmetryGroups
