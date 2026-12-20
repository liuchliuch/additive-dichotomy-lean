import AdditiveDichotomyRebuild.LocalPauliLineClassification
import AdditiveDichotomyRebuild.PortTensorFactorization

/-!
# A common unary frame with fixed orientation

A normalized Bloch bisector sends the first axis P to Z. At the south
pole, X gives the required change of basis. A diagonal phase then fixes
Z and sends an anticommuting axis Q to X, so that i P Q maps to −Y.

The same 2 × 2 unitary works for every local coefficient. This geometric
construction for arbitrary Hermitian inputs gives no guarantee of algebraic
entries or polynomial bit complexity.
-/

namespace AdditiveDichotomyRebuild.CommonUnaryFrame

open OneSitePauliAlgebra LocalPauliLineClassification
open GateSemantics (UnaryFrame IsUnitary identityFrame QubitMatrix Bits Bit)
open scoped BigOperators Matrix

noncomputable section

/-! ## Unary conjugation and its exact algebra -/

def unaryConj (V : UnaryFrame) (M : UnaryMatrix) : UnaryMatrix :=
  V.matrix.conjTranspose * M * V.matrix

@[simp] theorem unaryConj_one (V : UnaryFrame) : unaryConj V 1 = 1 := by
  simpa only [unaryConj, mul_one] using V.unitary.1

@[simp] theorem unaryConj_zero (V : UnaryFrame) : unaryConj V 0 = 0 := by
  simp [unaryConj]

theorem unaryConj_add (V : UnaryFrame) (M N : UnaryMatrix) :
    unaryConj V (M + N) = unaryConj V M + unaryConj V N := by
  simp only [unaryConj, mul_add, add_mul]

theorem unaryConj_smul (V : UnaryFrame) (c : ℂ) (M : UnaryMatrix) :
    unaryConj V (c • M) = c • unaryConj V M := by
  simp only [unaryConj, mul_smul_comm, smul_mul_assoc]

theorem unaryConj_mul (V : UnaryFrame) (M N : UnaryMatrix) :
    unaryConj V (M * N) = unaryConj V M * unaryConj V N := by
  calc
    unaryConj V (M * N) =
        V.matrix.conjTranspose * M *
          (V.matrix * V.matrix.conjTranspose) * N * V.matrix := by
      rw [V.unitary.2]
      simp only [unaryConj, mul_one, mul_assoc]
    _ = unaryConj V M * unaryConj V N := by
      simp only [unaryConj, mul_assoc]

theorem unaryConj_hermitian (V : UnaryFrame) {M : UnaryMatrix}
    (hM : Hermitian M) : Hermitian (unaryConj V M) := by
  change (V.matrix.conjTranspose * M * V.matrix).conjTranspose = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hM]
  simp only [unaryConj, mul_assoc]

theorem unaryConj_square_one (V : UnaryFrame) {M : UnaryMatrix}
    (hM : M * M = 1) : unaryConj V M * unaryConj V M = 1 := by
  rw [← unaryConj_mul, hM, unaryConj_one]

def composeFrame (V W : UnaryFrame) : UnaryFrame :=
  ⟨V.matrix * W.matrix, V.unitary.mul W.unitary⟩

theorem unaryConj_compose (V W : UnaryFrame) (M : UnaryMatrix) :
    unaryConj (composeFrame V W) M = unaryConj W (unaryConj V M) := by
  simp only [unaryConj, composeFrame, Matrix.conjTranspose_mul, mul_assoc]

@[simp] theorem unaryConj_identity (M : UnaryMatrix) :
    unaryConj identityFrame M = M := by
  simp [unaryConj, identityFrame]

/-- Intertwining is enough: both the inverse and its unitarity are actual. -/
theorem unaryConj_eq_of_intertwines (V : UnaryFrame) {P Q : UnaryMatrix}
    (h : P * V.matrix = V.matrix * Q) : unaryConj V P = Q := by
  calc
    unaryConj V P = V.matrix.conjTranspose * (P * V.matrix) := by
      simp only [unaryConj, mul_assoc]
    _ = V.matrix.conjTranspose * (V.matrix * Q) := by rw [h]
    _ = Q := by rw [← mul_assoc, V.unitary.1, one_mul]

/-! ## An explicit bisector frame for every actual unary axis -/

def north : Coordinates := ⟨0, 0, 1⟩
def east : Coordinates := ⟨1, 0, 0⟩

@[simp] theorem axis_north : axis north = pauliZ := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [axis, matrix, north, pauliZ]

@[simp] theorem axis_east : axis east = pauliX := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [axis, matrix, east, pauliX]

@[simp] theorem north_normSq : normSq north = 1 := by
  norm_num [north, normSq, dot]

@[simp] theorem east_normSq : normSq east = 1 := by
  norm_num [east, normSq, dot]

def axisFrame (u : Coordinates) (hu : normSq u = 1) : UnaryFrame where
  matrix := axis u
  unitary := by
    have hH : (axis u).conjTranspose = axis u := matrix_hermitian 0 u
    have hs := (axis_square_eq_one_iff u).mpr hu
    exact ⟨by simpa only [hH] using hs, by simpa only [hH] using hs⟩

def northBisector (u : Coordinates) : Coordinates := ⟨u.x, u.y, u.z + 1⟩

theorem northBisector_ne_zero {u : Coordinates} (hz : u.z ≠ -1) :
    northBisector u ≠ zeroCoordinates := by
  intro h
  have he := congrArg Coordinates.z h
  simp only [northBisector, zeroCoordinates] at he
  exact hz (by linarith)

/-- The only input to this entrywise quadratic identity is |u|² = 1. -/
theorem northBisector_intertwines {u : Coordinates} (hu : normSq u = 1) :
    axis u * axis (northBisector u) = axis (northBisector u) * pauliZ := by
  have hsq : u.x * u.x + u.y * u.y + u.z * u.z = 1 := hu
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [axis, matrix, northBisector, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem normalized_northBisector_intertwines {u : Coordinates}
    (hu : normSq u = 1) :
    axis u * axis (normalizedCoordinates (northBisector u)) =
      axis (normalizedCoordinates (northBisector u)) * pauliZ := by
  unfold normalizedCoordinates
  simp only [axis_scale, mul_smul_comm, smul_mul_assoc, northBisector_intertwines hu]

theorem south_pole_coordinates {u : Coordinates}
    (hu : normSq u = 1) (hz : u.z = -1) : u.x = 0 ∧ u.y = 0 := by
  have hsq : u.x * u.x + u.y * u.y + u.z * u.z = 1 := hu
  rw [hz] at hsq
  constructor <;> nlinarith [sq_nonneg u.x, sq_nonneg u.y]

/-- South pole is handled without a zero denominator or a fictitious axis. -/
theorem south_pole_intertwines {u : Coordinates}
    (hu : normSq u = 1) (hz : u.z = -1) :
    axis u * pauliX = pauliX * pauliZ := by
  obtain ⟨hx, hy⟩ := south_pole_coordinates hu hz
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [axis, matrix, pauliX, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two, hx, hy, hz]

/-- A concrete witness exists for every unit Bloch vector, with exact sign. -/
theorem exists_coordinate_axis_frame {u : Coordinates} (hu : normSq u = 1) :
    ∃ V : UnaryFrame, unaryConj V (axis u) = pauliZ := by
  classical
  by_cases hz : u.z = -1
  · refine ⟨axisFrame east east_normSq, ?_⟩
    apply unaryConj_eq_of_intertwines
    change axis u * axis east = axis east * pauliZ
    simpa only [axis_east] using south_pole_intertwines hu hz
  · let w := normalizedCoordinates (northBisector u)
    have hw : normSq w = 1 := normSq_normalized (northBisector_ne_zero hz)
    refine ⟨axisFrame w hw, ?_⟩
    apply unaryConj_eq_of_intertwines
    exact normalized_northBisector_intertwines hu

/-- Only actual Hermiticity, trace zero, and P² = I are assumed. -/
theorem exists_axis_frame {P : UnaryMatrix} (hP : IsUnaryAxis P) :
    ∃ V : UnaryFrame, unaryConj V P = pauliZ := by
  obtain ⟨u, hu, hPu⟩ := (isUnaryAxis_iff P).mp hP
  rw [hPu]
  exact exists_coordinate_axis_frame hu

/-! ## A second axis and the exact same unitary -/

/-- For c of modulus one, this corrects the off-diagonal phase of Q. -/
def phaseCorrection (c : ℂ) : UnaryMatrix := !![1, 0; 0, star c]

theorem phaseCorrection_unitary {c : ℂ} (hc : c * star c = 1) :
    IsUnitary (phaseCorrection c) := by
  have hc' : star c * c = 1 := by simpa only [mul_comm] using hc
  constructor <;> apply Matrix.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [phaseCorrection, Matrix.conjTranspose_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply]
  · exact hc
  · exact hc'

def phaseFrame (c : ℂ) (hc : c * star c = 1) : UnaryFrame :=
  ⟨phaseCorrection c, phaseCorrection_unitary hc⟩

theorem phaseCorrection_commutes_Z (c : ℂ) :
    pauliZ * phaseCorrection c = phaseCorrection c * pauliZ := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseCorrection, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem phaseFrame_fixes_Z (c : ℂ) (hc : c * star c = 1) :
    unaryConj (phaseFrame c hc) pauliZ = pauliZ :=
  unaryConj_eq_of_intertwines _ (phaseCorrection_commutes_Z c)

/-- Anticommutation with physical Z forces the actual diagonal entries to
vanish. Hermiticity and the involution identity supply the unit phase. -/
theorem off_diagonal_unit_phase {R : UnaryMatrix}
    (hR : Hermitian R) (hsq : R * R = 1)
    (hanti : pauliZ * R + R * pauliZ = 0) :
    R 0 0 = 0 ∧ R 1 1 = 0 ∧ R 1 0 = star (R 0 1) ∧
      R 0 1 * star (R 0 1) = 1 := by
  have he00 := congrArg (fun M : UnaryMatrix => M 0 0) hanti
  have he11 := congrArg (fun M : UnaryMatrix => M 1 1) hanti
  have he00' : (2 : ℂ) * R 0 0 = 0 := by
    simpa [pauliZ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, two_mul] using he00
  have he11' : (-2 : ℂ) * R 1 1 = 0 := by
    simpa [pauliZ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      neg_mul, two_mul, neg_add_rev] using he11
  have h00 : R 0 0 = 0 :=
    (mul_eq_zero.mp he00').resolve_left (by norm_num)
  have h11 : R 1 1 = 0 :=
    (mul_eq_zero.mp he11').resolve_left (by norm_num)
  have h10 : R 1 0 = star (R 0 1) := by
    have he := congrArg (fun M : UnaryMatrix => M 1 0) hR
    exact he.symm
  have hc := congrArg (fun M : UnaryMatrix => M 0 0) hsq
  refine ⟨h00, h11, h10, ?_⟩
  simpa [Matrix.mul_apply, Fin.sum_univ_two, h00, h10, Matrix.one_apply] using hc

theorem phaseCorrection_intertwines {R : UnaryMatrix}
    (h00 : R 0 0 = 0) (h11 : R 1 1 = 0)
    (h10 : R 1 0 = star (R 0 1))
    (hc : R 0 1 * star (R 0 1) = 1) :
    R * phaseCorrection (R 0 1) = phaseCorrection (R 0 1) * pauliX := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseCorrection, pauliX, Matrix.mul_apply,
      Fin.sum_univ_two, h00, h11, h10]
  exact hc

/-- One actual 2×2 unitary sends the ordered anticommuting pair to Z,X.
No coordinate/spectral/common-frame existence assumption is accepted. -/
theorem exists_pair_frame {P Q : UnaryMatrix}
    (hP : IsUnaryAxis P) (hQ : IsUnaryAxis Q)
    (hanti : P * Q + Q * P = 0) :
    ∃ V : UnaryFrame, unaryConj V P = pauliZ ∧ unaryConj V Q = pauliX := by
  obtain ⟨W, hWP⟩ := exists_axis_frame hP
  let R := unaryConj W Q
  have hRH : Hermitian R := unaryConj_hermitian W hQ.1
  have hR2 : R * R = 1 := unaryConj_square_one W hQ.2.2
  have hRanti : pauliZ * R + R * pauliZ = 0 := by
    have he := congrArg (unaryConj W) hanti
    simpa only [unaryConj_add, unaryConj_mul, unaryConj_zero, hWP] using he
  obtain ⟨h00, h11, h10, hc⟩ := off_diagonal_unit_phase hRH hR2 hRanti
  let D := phaseFrame (R 0 1) hc
  refine ⟨composeFrame W D, ?_, ?_⟩
  · rw [unaryConj_compose, hWP]
    exact phaseFrame_fixes_Z _ _
  · rw [unaryConj_compose]
    apply unaryConj_eq_of_intertwines D
    exact phaseCorrection_intertwines h00 h11 h10 hc

theorem exists_coordinate_pair_frame {u v : Coordinates}
    (hu : normSq u = 1) (hv : normSq v = 1) (horth : dot u v = 0) :
    ∃ V : UnaryFrame,
      unaryConj V (axis u) = pauliZ ∧ unaryConj V (axis v) = pauliX := by
  apply exists_pair_frame
    ((isUnaryAxis_iff _).mpr ⟨u, hu, rfl⟩)
    ((isUnaryAxis_iff _).mpr ⟨v, hv, rfl⟩)
  exact (axis_anticommute_iff u v).mpr horth

theorem i_Z_mul_X : Complex.I • (pauliZ * pauliX) = -pauliY := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]

/-- This minus sign is forced by the physical matrices, not discarded. -/
theorem unaryConj_third {V : UnaryFrame} {P Q : UnaryMatrix}
    (hP : unaryConj V P = pauliZ) (hQ : unaryConj V Q = pauliX) :
    unaryConj V (Complex.I • (P * Q)) = -pauliY := by
  rw [unaryConj_smul, unaryConj_mul, hP, hQ, i_Z_mul_X]

/-! ## The common plane and the common four real lines -/

def IsDiagonal {κ : Type*} (M : Matrix κ κ ℂ) : Prop :=
  ∀ i j, i ≠ j → M i j = 0

theorem scalar_plus_Z_diagonal (c d : ℂ) :
    IsDiagonal (c • (1 : UnaryMatrix) + d • pauliZ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [pauliZ, Matrix.one_apply]

theorem unaryConj_axis_plane {V : UnaryFrame} {P M : UnaryMatrix}
    (hP : unaryConj V P = pauliZ)
    (hM : ∃ c d : ℝ, M = (c : ℂ) • (1 : UnaryMatrix) + (d : ℂ) • P) :
    IsDiagonal (unaryConj V M) := by
  obtain ⟨c, d, rfl⟩ := hM
  rw [unaryConj_add, unaryConj_smul, unaryConj_smul, unaryConj_one, hP]
  exact scalar_plus_Z_diagonal _ _

/-- Exact standard representatives; the third line can also be called the
Y-line, but its displayed real coefficient changes sign. -/
def standardLineGenerator : LineLabel → UnaryMatrix
  | .identity => 1
  | .first => pauliZ
  | .second => pauliX
  | .third => -pauliY

theorem unaryConj_lineGenerator {V : UnaryFrame} {u v : Coordinates}
    (hu : unaryConj V (axis u) = pauliZ)
    (hv : unaryConj V (axis v) = pauliX) (l : LineLabel) :
    unaryConj V (lineGenerator u v l) = standardLineGenerator l := by
  cases l with
  | identity => exact unaryConj_one V
  | first => exact hu
  | second => exact hv
  | third => exact unaryConj_third hu hv

theorem unaryConj_real_line {V : UnaryFrame} {M G H : UnaryMatrix}
    (hG : unaryConj V G = H) (hM : InRealLine M G) :
    InRealLine (unaryConj V M) H := by
  obtain ⟨c, rfl⟩ := hM
  exact ⟨c, by rw [unaryConj_smul, hG]⟩

/-- The same frame works simultaneously for every port and every coefficient. -/
theorem common_axis_plane_has_frame {ι : Type*} (r : ι → ℕ)
    (A : (p : ι) → Fin (r p) → UnaryMatrix)
    (hA : FamilyCommonAxisPlane r A) :
    ∃ V : UnaryFrame, ∀ p a, IsDiagonal (unaryConj V (A p a)) := by
  obtain ⟨P, hP, hplane, _⟩ := hA
  obtain ⟨V, hV⟩ := exists_axis_frame hP
  exact ⟨V, fun p a => unaryConj_axis_plane hV (hplane p a)⟩

theorem common_four_lines_have_frame {ι : Type*} (r : ι → ℕ)
    (A : (p : ι) → Fin (r p) → UnaryMatrix)
    (hA : FamilyFourPauliLines r A) :
    ∃ V : UnaryFrame, ∀ p, ∃ l : LineLabel,
      ∀ a, InRealLine (unaryConj V (A p a)) (standardLineGenerator l) := by
  obtain ⟨u, v, hu, hv, horth, hlines⟩ := hA
  obtain ⟨V, hVP, hVQ⟩ := exists_coordinate_pair_frame hu hv horth
  refine ⟨V, ?_⟩
  intro p
  obtain ⟨l, hl, _⟩ := hlines p
  exact ⟨l, fun a => unaryConj_real_line (unaryConj_lineGenerator hVP hVQ l) (hl a)⟩

/-- Scalar-only families need no arbitrarily chosen nonidentity frame. -/
theorem scalar_family_identity_frame {ι : Type*} (r : ι → ℕ)
    (A : (p : ι) → Fin (r p) → UnaryMatrix)
    (hscalar : ∀ p a, InRealLine (A p a) 1) :
    ∀ p a, IsDiagonal (unaryConj identityFrame (A p a)) := by
  intro p a
  obtain ⟨c, hc⟩ := hscalar p a
  rw [unaryConj_identity, hc]
  simpa only [zero_smul, add_zero] using scalar_plus_Z_diagonal (c : ℂ) 0

theorem empty_family_identity_frame {ι : Type*} [IsEmpty ι]
    (r : ι → ℕ) (A : (p : ι) → Fin (r p) → UnaryMatrix) :
    ∀ p a, IsDiagonal (unaryConj identityFrame (A p a)) := by
  intro p
  exact isEmptyElim p

theorem empty_coefficients_identity_frame {ι : Type*}
    (A : ι → Fin 0 → UnaryMatrix) :
    ∀ p a, IsDiagonal (unaryConj identityFrame (A p a)) := by
  intro p a
  exact Fin.elim0 a

/-- The empty tensor power acts as the 1×1 identity in every frame. -/
@[simp] theorem inFrame_width_zero (V : UnaryFrame) (T : QubitMatrix 0) :
    GateSemantics.inFrame V T = T := by
  simp [GateSemantics.inFrame, TensorFrameReflection.tensorPower_zero]

theorem width_zero_diagonal (V : UnaryFrame) (T : QubitMatrix 0) :
    IsDiagonal (GateSemantics.inFrame V T) := by
  intro x y hxy
  exact False.elim (hxy (Subsingleton.elim _ _))

/-! ## The same frame on every actual tensor factor -/

open PortTensorFactorization

/-- Exact equality of global matrices, not an asserted tensor functor law.
The two finite-product multiplication identities have already been proved
entrywise in `PortTensorFactorization`. The SAME V is used on every port. -/
theorem inFrame_tensorFactors {n : ℕ} (V : UnaryFrame)
    (G : Fin n → UnaryMatrix) :
    GateSemantics.inFrame V (tensorFactors G) =
      tensorFactors (fun i => unaryConj V (G i)) := by
  change (tensorFactors (fun _ : Fin n => V.matrix)).conjTranspose *
      tensorFactors G * tensorFactors (fun _ : Fin n => V.matrix) = _
  rw [tensorFactors_conjTranspose, ← tensorFactors_mul, ← tensorFactors_mul]
  rfl

theorem inFrame_smul {n : ℕ} (V : UnaryFrame) (c : ℂ) (T : QubitMatrix n) :
    GateSemantics.inFrame V (c • T) = c • GateSemantics.inFrame V T := by
  simp only [GateSemantics.inFrame, mul_smul_comm, smul_mul_assoc]

theorem inFrame_line_tensor {n : ℕ} {V : UnaryFrame} {u v : Coordinates}
    (hP : unaryConj V (axis u) = pauliZ)
    (hQ : unaryConj V (axis v) = pauliX) (label : Fin n → LineLabel) :
    GateSemantics.inFrame V (tensorFactors (fun i => lineGenerator u v (label i))) =
      tensorFactors (fun i => standardLineGenerator (label i)) := by
  rw [inFrame_tensorFactors]
  apply congrArg tensorFactors
  funext i
  exact unaryConj_lineGenerator hP hQ (label i)

/-- Upgrade the actual real tensor factorization to physical Pauli tensors
in one shared unary frame. Labels, coefficients, and V retain their order
of quantification. Width zero is included without a special assumption. -/
theorem family_pauli_tensors_have_frame {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t))
    (hT : FamilyPauliTensors width T) :
    ∃ V : UnaryFrame, ∀ t, ∃ label : Fin (width t) → LineLabel, ∃ c : ℝ,
      GateSemantics.inFrame V (T t) =
        (c : ℂ) • tensorFactors (fun i => standardLineGenerator (label i)) := by
  obtain ⟨u, v, hu, hv, horth, hfactor⟩ := hT
  obtain ⟨V, hP, hQ⟩ := exists_coordinate_pair_frame hu hv horth
  refine ⟨V, ?_⟩
  intro t
  obtain ⟨label, c, hc⟩ := hfactor t
  exact ⟨label, c, by rw [hc, inFrame_smul, inFrame_line_tensor hP hQ]⟩

/-- For Hermitian unitaries the coefficient is an actual sign. In
particular, no arbitrary unit complex phase is substituted for that sign. -/
theorem unitary_family_pauli_tensors_have_frame {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t))
    (hTH : ∀ t, OneSiteCoefficientExtraction.TailHermitian (T t))
    (hTU : ∀ t, IsUnitary (T t)) (hT : FamilyPauliTensors width T) :
    ∃ V : UnaryFrame, ∀ t, ∃ label : Fin (width t) → LineLabel, ∃ c : ℝ,
      (c = 1 ∨ c = -1) ∧ GateSemantics.inFrame V (T t) =
        (c : ℂ) • tensorFactors (fun i => standardLineGenerator (label i)) := by
  obtain ⟨u, v, hu, hv, horth, hfactor⟩ := hT
  obtain ⟨V, hP, hQ⟩ := exists_coordinate_pair_frame hu hv horth
  refine ⟨V, ?_⟩
  intro t
  obtain ⟨label, c, hc⟩ := hfactor t
  refine ⟨label, c, ?_, ?_⟩
  · exact real_scalar_sign_of_unitary (T t) _ (hTH t) (hTU t)
      (tensorFactors_square_one _
        (fun i => lineGenerator_square_one hu hv horth (label i))) c hc
  · rw [hc, inFrame_smul, inFrame_line_tensor hP hQ]

end

end AdditiveDichotomyRebuild.CommonUnaryFrame
