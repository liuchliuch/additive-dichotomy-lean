import Mathlib

/-!
# One-site Pauli algebra

Entrywise calculations on `Matrix (Fin 2) (Fin 2) ℂ` express Hermitian
matrices in real Pauli coordinates. The product formula relates
commutation and anticommutation of axes to parallelism and orthogonality.
Every commuting family of Hermitian matrices lies in the real span
of the identity and a single Pauli axis.
-/

namespace AdditiveDichotomyRebuild.OneSitePauliAlgebra

open scoped BigOperators Matrix

noncomputable section

abbrev UnaryMatrix := Matrix (Fin 2) (Fin 2) ℂ

@[ext] structure Coordinates where
  x : ℝ
  y : ℝ
  z : ℝ

def zeroCoordinates : Coordinates := ⟨0, 0, 0⟩

def vecAdd (u v : Coordinates) : Coordinates :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

def scale (t : ℝ) (u : Coordinates) : Coordinates :=
  ⟨t * u.x, t * u.y, t * u.z⟩

def dot (u v : Coordinates) : ℝ :=
  u.x * v.x + u.y * v.y + u.z * v.z

def normSq (u : Coordinates) : ℝ := dot u u

def cross (u v : Coordinates) : Coordinates :=
  ⟨u.y * v.z - u.z * v.y,
   u.z * v.x - u.x * v.z,
   u.x * v.y - u.y * v.x⟩

/-- The zero vector is treated explicitly in the parallelism theorems below. -/
def Parallel (u v : Coordinates) : Prop := ∃ t : ℝ, v = scale t u

/-- Actual Hermiticity, not a coordinate-based surrogate. -/
def Hermitian (M : UnaryMatrix) : Prop := M.conjTranspose = M

/-- Real Pauli coordinates: a I + x X + y Y + z Z. -/
def matrix (a : ℝ) (v : Coordinates) : UnaryMatrix :=
  !![Complex.mk (a + v.z) 0, Complex.mk v.x (-v.y);
     Complex.mk v.x v.y, Complex.mk (a - v.z) 0]

def axis (v : Coordinates) : UnaryMatrix := matrix 0 v

def pauliX : UnaryMatrix := !![0, 1; 1, 0]
def pauliY : UnaryMatrix := !![0, -Complex.I; Complex.I, 0]
def pauliZ : UnaryMatrix := !![1, 0; 0, -1]

def scalarPart (M : UnaryMatrix) : ℝ :=
  ((M 0 0).re + (M 1 1).re) / 2

def vectorPart (M : UnaryMatrix) : Coordinates :=
  ⟨(M 0 1).re, -(M 0 1).im, ((M 0 0).re - (M 1 1).re) / 2⟩

def commutator (M N : UnaryMatrix) : UnaryMatrix := M * N - N * M

def anticommutator (M N : UnaryMatrix) : UnaryMatrix := M * N + N * M

def IsUnaryAxis (M : UnaryMatrix) : Prop :=
  Hermitian M ∧ Matrix.trace M = 0 ∧ M * M = 1

/-! ## Coordinate arithmetic -/

@[simp] theorem scale_zero (u : Coordinates) : scale 0 u = zeroCoordinates := by
  ext <;> simp [scale, zeroCoordinates]

@[simp] theorem scale_one (u : Coordinates) : scale 1 u = u := by
  ext <;> simp [scale]

@[simp] theorem scale_zeroCoordinates (t : ℝ) :
    scale t zeroCoordinates = zeroCoordinates := by
  ext <;> simp [scale, zeroCoordinates]

@[simp] theorem vecAdd_zero_left (u : Coordinates) :
    vecAdd zeroCoordinates u = u := by
  ext <;> simp [vecAdd, zeroCoordinates]

@[simp] theorem vecAdd_zero_right (u : Coordinates) :
    vecAdd u zeroCoordinates = u := by
  ext <;> simp [vecAdd, zeroCoordinates]

theorem vecAdd_comm (u v : Coordinates) : vecAdd u v = vecAdd v u := by
  ext <;> simp [vecAdd, add_comm]

theorem scale_scale (s t : ℝ) (u : Coordinates) :
    scale s (scale t u) = scale (s * t) u := by
  ext <;> simp [scale, mul_assoc]

theorem scale_eq_zero_iff (t : ℝ) (u : Coordinates) :
    scale t u = zeroCoordinates ↔ t = 0 ∨ u = zeroCoordinates := by
  constructor
  · intro h
    by_cases ht : t = 0
    · exact Or.inl ht
    · right
      have hx := congrArg Coordinates.x h
      have hy := congrArg Coordinates.y h
      have hz := congrArg Coordinates.z h
      simp only [scale, zeroCoordinates] at hx hy hz
      ext
      · exact (mul_eq_zero.mp hx).resolve_left ht
      · exact (mul_eq_zero.mp hy).resolve_left ht
      · exact (mul_eq_zero.mp hz).resolve_left ht
  · rintro (rfl | rfl) <;> simp

@[simp] theorem dot_zero_left (u : Coordinates) : dot zeroCoordinates u = 0 := by
  simp [dot, zeroCoordinates]

@[simp] theorem dot_zero_right (u : Coordinates) : dot u zeroCoordinates = 0 := by
  simp [dot, zeroCoordinates]

theorem dot_scale (s t : ℝ) (u v : Coordinates) :
    dot (scale s u) (scale t v) = s * t * dot u v := by
  simp only [dot, scale]
  ring

theorem normSq_scale (t : ℝ) (u : Coordinates) :
    normSq (scale t u) = t ^ 2 * normSq u := by
  simp only [normSq, dot_scale]
  ring

@[simp] theorem normSq_zero : normSq zeroCoordinates = 0 := by
  simp [normSq]

theorem normSq_nonneg (u : Coordinates) : 0 ≤ normSq u := by
  unfold normSq dot
  nlinarith [sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]

theorem normSq_eq_zero_iff (u : Coordinates) :
    normSq u = 0 ↔ u = zeroCoordinates := by
  constructor
  · intro h
    unfold normSq dot at h
    have hx : u.x = 0 := by
      nlinarith [sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
    have hy : u.y = 0 := by
      nlinarith [sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
    have hz : u.z = 0 := by
      nlinarith [sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
    ext <;> simp [zeroCoordinates, hx, hy, hz]
  · rintro rfl
    exact normSq_zero

theorem ne_zero_of_normSq_one {u : Coordinates} (h : normSq u = 1) :
    u ≠ zeroCoordinates := by
  intro hu
  rw [hu, normSq_zero] at h
  norm_num at h

theorem normSq_pos_of_ne_zero {u : Coordinates} (hu : u ≠ zeroCoordinates) :
    0 < normSq u := by
  by_contra h
  have hz : normSq u = 0 :=
    le_antisymm (le_of_not_gt h) (normSq_nonneg u)
  exact hu ((normSq_eq_zero_iff u).mp hz)

def normalizedCoordinates (u : Coordinates) : Coordinates :=
  scale (Real.sqrt (normSq u))⁻¹ u

theorem normSq_normalized {u : Coordinates} (hu : u ≠ zeroCoordinates) :
    normSq (normalizedCoordinates u) = 1 := by
  have hs : Real.sqrt (normSq u) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hu))
  calc
    normSq (normalizedCoordinates u) =
        (Real.sqrt (normSq u))⁻¹ ^ 2 * normSq u := normSq_scale _ _
    _ = (Real.sqrt (normSq u))⁻¹ ^ 2 * (Real.sqrt (normSq u)) ^ 2 := by
      rw [Real.sq_sqrt (normSq_nonneg u)]
    _ = 1 := by field_simp [hs]

@[simp] theorem cross_zero_left (u : Coordinates) :
    cross zeroCoordinates u = zeroCoordinates := by
  ext <;> simp [cross, zeroCoordinates]

@[simp] theorem cross_zero_right (u : Coordinates) :
    cross u zeroCoordinates = zeroCoordinates := by
  ext <;> simp [cross, zeroCoordinates]

@[simp] theorem cross_self (u : Coordinates) :
    cross u u = zeroCoordinates := by
  ext <;> simp [cross, zeroCoordinates, mul_comm]

theorem cross_scale (s t : ℝ) (u v : Coordinates) :
    cross (scale s u) (scale t v) = scale (s * t) (cross u v) := by
  ext <;> simp only [cross, scale] <;> ring

theorem cross_normalized_left (u v : Coordinates) :
    cross (normalizedCoordinates u) v =
      scale (Real.sqrt (normSq u))⁻¹ (cross u v) := by
  have h := cross_scale (Real.sqrt (normSq u))⁻¹ 1 u v
  simpa [normalizedCoordinates] using h

theorem dot_cross_left (u v : Coordinates) : dot u (cross u v) = 0 := by
  simp only [dot, cross]
  ring

theorem dot_cross_right (u v : Coordinates) : dot v (cross u v) = 0 := by
  simp only [dot, cross]
  ring

/-- Lagrange's identity is ordinary real-coordinate polynomial arithmetic. -/
theorem normSq_cross (u v : Coordinates) :
    normSq (cross u v) = normSq u * normSq v - (dot u v) ^ 2 := by
  simp only [normSq, dot, cross]
  ring

theorem normSq_cross_of_unit_orthogonal {u v : Coordinates}
    (hu : normSq u = 1) (hv : normSq v = 1) (horth : dot u v = 0) :
    normSq (cross u v) = 1 := by
  rw [normSq_cross, hu, hv, horth]
  norm_num

theorem cross_linear_left (s t : ℝ) (u v : Coordinates) :
    cross (vecAdd (scale s u) (scale t v)) v = scale s (cross u v) := by
  ext <;> simp only [cross, vecAdd, scale] <;> ring

theorem cross_linear_right (s t : ℝ) (u v : Coordinates) :
    cross u (vecAdd (scale s u) (scale t v)) = scale t (cross u v) := by
  ext <;> simp only [cross, vecAdd, scale] <;> ring

/-- Nonparallel vectors have no nontrivial real two-term linear relation. -/
theorem nonparallel_linear_combination {u v : Coordinates}
    (h : cross u v ≠ zeroCoordinates) {s t : ℝ}
    (hst : vecAdd (scale s u) (scale t v) = zeroCoordinates) :
    s = 0 ∧ t = 0 := by
  have hs : scale s (cross u v) = zeroCoordinates := by
    rw [← cross_linear_left s t u v, hst, cross_zero_left]
  have ht : scale t (cross u v) = zeroCoordinates := by
    rw [← cross_linear_right s t u v, hst, cross_zero_right]
  exact ⟨((scale_eq_zero_iff s _).mp hs).resolve_right h,
    ((scale_eq_zero_iff t _).mp ht).resolve_right h⟩

/-- The nonzero assumption is essential: `cross 0 v = 0` for every `v`. -/
theorem cross_eq_zero_iff_parallel {u v : Coordinates}
    (hu : u ≠ zeroCoordinates) :
    cross u v = zeroCoordinates ↔ Parallel u v := by
  constructor
  · intro h
    have hx := congrArg Coordinates.x h
    have hy := congrArg Coordinates.y h
    have hz := congrArg Coordinates.z h
    simp only [cross, zeroCoordinates] at hx hy hz
    by_cases hux : u.x = 0
    · by_cases huy : u.y = 0
      · have huz : u.z ≠ 0 := by
          intro hz0
          apply hu
          ext <;> simp [zeroCoordinates, hux, huy, hz0]
        refine ⟨v.z / u.z, ?_⟩
        ext <;> simp only [scale]
        · rw [hux, mul_zero]
          rw [hux] at hy
          exact (mul_eq_zero.mp (by linarith : u.z * v.x = 0)).resolve_left huz
        · rw [huy, mul_zero]
          rw [huy] at hx
          exact (mul_eq_zero.mp (by linarith : u.z * v.y = 0)).resolve_left huz
        · field_simp [huz]
      · refine ⟨v.y / u.y, ?_⟩
        ext <;> simp only [scale]
        · rw [hux, mul_zero]
          rw [hux] at hz
          exact (mul_eq_zero.mp (by linarith : u.y * v.x = 0)).resolve_left huy
        · field_simp [huy]
        · field_simp [huy]
          nlinarith
    · refine ⟨v.x / u.x, ?_⟩
      ext <;> simp only [scale]
      · field_simp [hux]
      · field_simp [hux]
        nlinarith
      · field_simp [hux]
        nlinarith
  · rintro ⟨t, rfl⟩
    have h := cross_scale 1 t u u
    simpa using h

/-- With no nonzero premise, the exact answer includes the zero-vector case. -/
theorem cross_eq_zero_iff_zero_or_parallel (u v : Coordinates) :
    cross u v = zeroCoordinates ↔ u = zeroCoordinates ∨ Parallel u v := by
  by_cases hu : u = zeroCoordinates
  · simp [hu]
  · simp [hu, cross_eq_zero_iff_parallel hu]

/-- Unit-length commuting axes agree up to sign, with no zero-axis loophole. -/
theorem unit_parallel_eq_or_neg {u v : Coordinates}
    (hu : normSq u = 1) (hv : normSq v = 1)
    (hcross : cross u v = zeroCoordinates) :
    v = u ∨ v = scale (-1) u := by
  obtain ⟨t, rfl⟩ := (cross_eq_zero_iff_parallel (ne_zero_of_normSq_one hu)).mp hcross
  rw [normSq_scale, hu, mul_one] at hv
  have ht : (t - 1) * (t + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp ht with ht | ht
  · have ht1 : t = 1 := by linarith
    left
    simp [ht1]
  · have ht1 : t = -1 := by linarith
    right
    rw [ht1]

/-! ## Concrete matrix identities and complete Hermitian parametrization -/

@[simp] theorem matrix_zero : matrix 0 zeroCoordinates = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, zeroCoordinates]

@[simp] theorem matrix_one : matrix 1 zeroCoordinates = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, zeroCoordinates, Matrix.one_apply]

theorem matrix_eq_pauli_expansion (a : ℝ) (v : Coordinates) :
    matrix a v = (a : ℂ) • (1 : UnaryMatrix) +
      (v.x : ℂ) • pauliX + (v.y : ℂ) • pauliY + (v.z : ℂ) • pauliZ := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, pauliX, pauliY, pauliZ, Matrix.one_apply,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem matrix_hermitian (a : ℝ) (v : Coordinates) : Hermitian (matrix a v) := by
  unfold Hermitian
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, Matrix.conjTranspose_apply, Complex.star_def]

@[simp] theorem scalarPart_matrix (a : ℝ) (v : Coordinates) :
    scalarPart (matrix a v) = a := by
  simp [scalarPart, matrix] <;> ring

@[simp] theorem vectorPart_matrix (a : ℝ) (v : Coordinates) :
    vectorPart (matrix a v) = v := by
  ext <;> simp [vectorPart, matrix] <;> ring

/-- Every Hermitian 2×2 matrix is reconstructed, including scalar matrices. -/
theorem hermitian_reconstruct {M : UnaryMatrix} (h : Hermitian M) :
    matrix (scalarPart M) (vectorPart M) = M := by
  have h00 := congrArg (fun N : UnaryMatrix => (N 0 0).im) h
  have h11 := congrArg (fun N : UnaryMatrix => (N 1 1).im) h
  have h01r := congrArg (fun N : UnaryMatrix => (N 0 1).re) h
  have h01i := congrArg (fun N : UnaryMatrix => (N 0 1).im) h
  simp only [Matrix.conjTranspose_apply, Complex.star_def,
    Complex.conj_re, Complex.conj_im] at h00 h11 h01r h01i
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, scalarPart, vectorPart] <;> linarith

theorem hermitian_iff_coordinates (M : UnaryMatrix) :
    Hermitian M ↔ ∃ a v, M = matrix a v := by
  constructor
  · intro h
    exact ⟨scalarPart M, vectorPart M, (hermitian_reconstruct h).symm⟩
  · rintro ⟨a, v, rfl⟩
    exact matrix_hermitian a v

theorem matrix_eq_iff (a b : ℝ) (u v : Coordinates) :
    matrix a u = matrix b v ↔ a = b ∧ u = v := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg scalarPart h,
      by simpa using congrArg vectorPart h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem matrix_eq_zero_iff (a : ℝ) (v : Coordinates) :
    matrix a v = 0 ↔ a = 0 ∧ v = zeroCoordinates := by
  rw [← matrix_zero]
  exact matrix_eq_iff a 0 v zeroCoordinates

theorem matrix_trace (a : ℝ) (v : Coordinates) :
    Matrix.trace (matrix a v) = (2 * a : ℝ) := by
  apply Complex.ext <;>
    simp [Matrix.trace, matrix, Fin.sum_univ_two] <;> ring

theorem matrix_trace_zero_iff (a : ℝ) (v : Coordinates) :
    Matrix.trace (matrix a v) = 0 ↔ a = 0 := by
  rw [matrix_trace]
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  · rintro rfl
    simp

/-- Tracelessness removes exactly the scalar coordinate. -/
theorem hermitian_trace_zero_iff {M : UnaryMatrix} (h : Hermitian M) :
    Matrix.trace M = 0 ↔ M = axis (vectorPart M) := by
  have hm := hermitian_reconstruct h
  constructor
  · intro ht
    have ha : scalarPart M = 0 :=
      (matrix_trace_zero_iff _ _).mp (by rw [hm]; exact ht)
    simpa [ha, axis] using hm.symm
  · intro ht
    rw [ht]
    simp [axis, matrix_trace]

/-- Full product formula; the imaginary cross-product term is essential. -/
theorem matrix_mul (a b : ℝ) (u v : Coordinates) :
    matrix a u * matrix b v =
      matrix (a * b + dot u v) (vecAdd (scale a v) (scale b u)) +
        Complex.I • axis (cross u v) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, axis, Matrix.mul_apply, Fin.sum_univ_two,
      vecAdd, scale, dot, cross, Complex.mul_re, Complex.mul_im] <;> ring

theorem matrix_square (a : ℝ) (v : Coordinates) :
    matrix a v * matrix a v = matrix (a ^ 2 + normSq v) (scale (2 * a) v) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, Matrix.mul_apply, Fin.sum_univ_two,
      scale, normSq, dot, Complex.mul_re, Complex.mul_im] <;> ring

/-- A Hermitian matrix has zero square only when it is zero. -/
theorem matrix_square_eq_zero_iff (a : ℝ) (v : Coordinates) :
    matrix a v * matrix a v = 0 ↔ matrix a v = 0 := by
  constructor
  · intro h
    rw [matrix_square, matrix_eq_zero_iff] at h
    rcases h with ⟨hs, _⟩
    have ha : a = 0 := by nlinarith [normSq_nonneg v]
    have hv : v = zeroCoordinates :=
      (normSq_eq_zero_iff v).mp (by nlinarith [sq_nonneg a])
    exact (matrix_eq_zero_iff a v).mpr ⟨ha, hv⟩
  · intro h
    rw [h, zero_mul]

theorem hermitian_square_eq_zero_iff {M : UnaryMatrix} (hH : Hermitian M) :
    M * M = 0 ↔ M = 0 := by
  obtain ⟨a, v, rfl⟩ := (hermitian_iff_coordinates M).mp hH
  exact matrix_square_eq_zero_iff a v

/-- This excludes the negative self-overlap sign once independent tails have
been separated. Tail independence itself is not asserted in this file. -/
theorem nonzero_hermitian_not_anticommute_self {M : UnaryMatrix}
    (hH : Hermitian M) (hM : M ≠ 0) : anticommutator M M ≠ 0 := by
  intro h
  have htwo : (2 : ℂ) • (M * M) = 0 := by
    simpa only [two_smul, anticommutator] using h
  have hsq : M * M = 0 :=
    (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  exact hM ((hermitian_square_eq_zero_iff hH).mp hsq)

theorem matrix_anticommutator (a b : ℝ) (u v : Coordinates) :
    anticommutator (matrix a u) (matrix b v) =
      matrix (2 * (a * b + dot u v))
        (scale 2 (vecAdd (scale a v) (scale b u))) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [anticommutator, matrix, Matrix.mul_apply, Fin.sum_univ_two,
      vecAdd, scale, dot, Complex.mul_re, Complex.mul_im] <;> ring

theorem matrix_commutator (a b : ℝ) (u v : Coordinates) :
    commutator (matrix a u) (matrix b v) =
      (2 * Complex.I) • axis (cross u v) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [commutator, matrix, axis, Matrix.mul_apply, Fin.sum_univ_two,
      cross, Complex.mul_re, Complex.mul_im] <;> ring

theorem matrix_anticommutator_zero_iff (a b : ℝ) (u v : Coordinates) :
    anticommutator (matrix a u) (matrix b v) = 0 ↔
      a * b + dot u v = 0 ∧ vecAdd (scale a v) (scale b u) = zeroCoordinates := by
  rw [matrix_anticommutator, matrix_eq_zero_iff, scale_eq_zero_iff]
  constructor
  · rintro ⟨hs, hv⟩
    exact ⟨by linarith, hv.resolve_left (by norm_num)⟩
  · rintro ⟨hs, hv⟩
    simp [hs, hv]

theorem matrix_commutator_zero_iff (a b : ℝ) (u v : Coordinates) :
    commutator (matrix a u) (matrix b v) = 0 ↔ cross u v = zeroCoordinates := by
  rw [matrix_commutator]
  constructor
  · intro h
    have hz := congrArg (fun N : UnaryMatrix => (N 0 0).im) h
    have hy := congrArg (fun N : UnaryMatrix => (N 0 1).re) h
    have hx := congrArg (fun N : UnaryMatrix => (N 0 1).im) h
    simp [axis, matrix, Complex.mul_re, Complex.mul_im] at hx hy hz
    ext <;> simp only [zeroCoordinates] <;> linarith
  · intro h
    simp [h, axis]

theorem matrix_commute_iff (a b : ℝ) (u v : Coordinates) :
    matrix a u * matrix b v = matrix b v * matrix a u ↔
      cross u v = zeroCoordinates := by
  rw [← sub_eq_zero]
  exact matrix_commutator_zero_iff a b u v

/-! ## Unary axes and the nonparallel-axis elimination used by the paper -/

theorem axis_square (v : Coordinates) :
    axis v * axis v = (normSq v : ℂ) • (1 : UnaryMatrix) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [axis, matrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, normSq, dot, Complex.mul_re, Complex.mul_im] <;> ring

theorem axis_square_eq_one_iff (v : Coordinates) :
    axis v * axis v = 1 ↔ normSq v = 1 := by
  rw [axis_square]
  constructor
  · intro h
    have h00 := congrArg (fun N : UnaryMatrix => (N 0 0).re) h
    simpa using h00
  · intro h
    simp [h]

theorem isUnaryAxis_iff (M : UnaryMatrix) :
    IsUnaryAxis M ↔ ∃ v, normSq v = 1 ∧ M = axis v := by
  constructor
  · rintro ⟨hH, htrace, hsquare⟩
    have hm := (hermitian_trace_zero_iff hH).mp htrace
    refine ⟨vectorPart M, ?_, hm⟩
    apply (axis_square_eq_one_iff _).mp
    rw [← hm]
    exact hsquare
  · rintro ⟨v, hv, rfl⟩
    exact ⟨matrix_hermitian 0 v, by simp [axis, matrix_trace],
      (axis_square_eq_one_iff v).mpr hv⟩

/-- Arbitrary traceless Hermitian input, not merely a pre-parametrized axis. -/
theorem traceless_hermitian_square_eq_one_iff {M : UnaryMatrix}
    (hH : Hermitian M) (ht : Matrix.trace M = 0) :
    M * M = 1 ↔ normSq (vectorPart M) = 1 := by
  have hm := (hermitian_trace_zero_iff hH).mp ht
  conv_lhs => rw [hm]
  exact axis_square_eq_one_iff _

theorem axis_anticommute_iff (u v : Coordinates) :
    anticommutator (axis u) (axis v) = 0 ↔ dot u v = 0 := by
  simpa [axis] using matrix_anticommutator_zero_iff 0 0 u v

theorem axis_commute_iff_cross_zero (u v : Coordinates) :
    axis u * axis v = axis v * axis u ↔ cross u v = zeroCoordinates :=
  matrix_commute_iff 0 0 u v

theorem axis_commute_iff_parallel {u v : Coordinates} (hu : u ≠ zeroCoordinates) :
    axis u * axis v = axis v * axis u ↔ Parallel u v := by
  rw [axis_commute_iff_cross_zero, cross_eq_zero_iff_parallel hu]

theorem unary_axes_commute_iff_parallel {u v : Coordinates} (hu : normSq u = 1) :
    axis u * axis v = axis v * axis u ↔ Parallel u v :=
  axis_commute_iff_parallel (ne_zero_of_normSq_one hu)

/-- Orthogonality is derived from the actual operator anticommutator. -/
theorem traceless_hermitian_anticommute_iff {M N : UnaryMatrix}
    (hM : Hermitian M) (hN : Hermitian N)
    (htM : Matrix.trace M = 0) (htN : Matrix.trace N = 0) :
    anticommutator M N = 0 ↔ dot (vectorPart M) (vectorPart N) = 0 := by
  have hm := (hermitian_trace_zero_iff hM).mp htM
  have hn := (hermitian_trace_zero_iff hN).mp htN
  conv_lhs => rw [hm, hn]
  exact axis_anticommute_iff _ _

theorem traceless_hermitian_commute_iff {M N : UnaryMatrix}
    (hM : Hermitian M) (hN : Hermitian N)
    (htM : Matrix.trace M = 0) (htN : Matrix.trace N = 0) :
    M * N = N * M ↔ cross (vectorPart M) (vectorPart N) = zeroCoordinates := by
  have hm := (hermitian_trace_zero_iff hM).mp htM
  have hn := (hermitian_trace_zero_iff hN).mp htN
  conv_lhs => rw [hm, hn]
  exact axis_commute_iff_cross_zero _ _

theorem affine_axis_eq (a b : ℝ) (u : Coordinates) :
    matrix a (scale b u) = (a : ℂ) • (1 : UnaryMatrix) + (b : ℂ) • axis u := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [matrix, axis, scale, Matrix.one_apply, Complex.mul_re, Complex.mul_im] <;> ring

theorem axis_scale (t : ℝ) (u : Coordinates) :
    axis (scale t u) = (t : ℂ) • axis u := by
  simpa [axis] using affine_axis_eq 0 t u

theorem axis_product_of_orthogonal {u v : Coordinates} (horth : dot u v = 0) :
    axis u * axis v = Complex.I • axis (cross u v) := by
  simpa [axis, horth] using matrix_mul 0 0 u v

/-- With the physical X,Y,Z orientation, i P Q is the negative cross axis. -/
theorem i_axis_product_of_orthogonal {u v : Coordinates} (horth : dot u v = 0) :
    Complex.I • (axis u * axis v) = axis (scale (-1) (cross u v)) := by
  rw [axis_product_of_orthogonal horth, smul_smul, Complex.I_mul_I]
  simpa using (axis_scale (-1) (cross u v)).symm

/-- A third one-site axis can be constructed from two orthogonal unary axes.
This does not choose a simultaneous triad for an operator family. -/
theorem i_product_isUnaryAxis {u v : Coordinates}
    (hu : normSq u = 1) (hv : normSq v = 1) (horth : dot u v = 0) :
    IsUnaryAxis (Complex.I • (axis u * axis v)) := by
  apply (isUnaryAxis_iff _).mpr
  refine ⟨scale (-1) (cross u v), ?_, i_axis_product_of_orthogonal horth⟩
  rw [normSq_scale, normSq_cross_of_unit_orthogonal hu hv horth]
  norm_num

/-- A matrix-level sign conclusion for arbitrary unary axes. -/
theorem commuting_unary_axes_eq_or_neg {P Q : UnaryMatrix}
    (hP : IsUnaryAxis P) (hQ : IsUnaryAxis Q) (hcomm : P * Q = Q * P) :
    Q = P ∨ Q = -P := by
  obtain ⟨u, hu, rfl⟩ := (isUnaryAxis_iff P).mp hP
  obtain ⟨v, hv, rfl⟩ := (isUnaryAxis_iff Q).mp hQ
  rcases unit_parallel_eq_or_neg hu hv
    ((axis_commute_iff_cross_zero u v).mp hcomm) with h | h
  · left
    rw [h]
  · right
    rw [h, axis_scale]
    simp

/-- A Hermitian matrix commuting with a fixed unary axis lies in its real
scalar/axis plane. The nonscalar reference vector is explicitly nonzero. -/
theorem commuting_hermitian_is_affine_axis {M : UnaryMatrix} {u : Coordinates}
    (hH : Hermitian M) (hu : u ≠ zeroCoordinates)
    (hcomm : axis u * M = M * axis u) :
    ∃ a b : ℝ, M = (a : ℂ) • (1 : UnaryMatrix) + (b : ℂ) • axis u := by
  have hm := hermitian_reconstruct hH
  have hc : cross u (vectorPart M) = zeroCoordinates := by
    apply (matrix_commute_iff 0 (scalarPart M) u (vectorPart M)).mp
    simpa only [hm, axis] using hcomm
  obtain ⟨b, hb⟩ := (cross_eq_zero_iff_parallel hu).mp hc
  refine ⟨scalarPart M, b, ?_⟩
  calc
    M = matrix (scalarPart M) (vectorPart M) := hm.symm
    _ = matrix (scalarPart M) (scale b u) := by rw [hb]
    _ = _ := affine_axis_eq _ _ _

/-- A pairwise commuting family of Hermitian 2×2 matrices lies in one real
scalar/axis plane. Scalar-only and empty families are covered by the explicit
X-axis choice. This is a one-site result, not the global overlap dichotomy. -/
theorem commuting_hermitian_family_in_axis_plane (S : Set UnaryMatrix)
    (hH : ∀ M ∈ S, Hermitian M)
    (hcomm : ∀ M ∈ S, ∀ N ∈ S, M * N = N * M) :
    ∃ P : UnaryMatrix, IsUnaryAxis P ∧
      ∀ M ∈ S, ∃ a b : ℝ, M = (a : ℂ) • (1 : UnaryMatrix) + (b : ℂ) • P := by
  classical
  by_cases hnonscalar : ∃ N ∈ S, vectorPart N ≠ zeroCoordinates
  · obtain ⟨N, hNS, hNv⟩ := hnonscalar
    let p := normalizedCoordinates (vectorPart N)
    have hp : normSq p = 1 := normSq_normalized hNv
    refine ⟨axis p, (isUnaryAxis_iff _).mpr ⟨p, hp, rfl⟩, ?_⟩
    intro M hMS
    apply commuting_hermitian_is_affine_axis (hH M hMS) (ne_zero_of_normSq_one hp)
    have hNr := hermitian_reconstruct (hH N hNS)
    have hMr := hermitian_reconstruct (hH M hMS)
    have hc : cross (vectorPart N) (vectorPart M) = zeroCoordinates := by
      apply (matrix_commute_iff (scalarPart N) (scalarPart M)
        (vectorPart N) (vectorPart M)).mp
      simpa only [hNr, hMr] using hcomm N hNS M hMS
    have hcp : cross p (vectorPart M) = zeroCoordinates := by
      change cross (normalizedCoordinates (vectorPart N)) (vectorPart M) = zeroCoordinates
      rw [cross_normalized_left, hc, scale_zeroCoordinates]
    have hcM := (matrix_commute_iff 0 (scalarPart M) p (vectorPart M)).mpr hcp
    simpa only [hMr, axis] using hcM
  · let p : Coordinates := ⟨1, 0, 0⟩
    have hp : normSq p = 1 := by norm_num [p, normSq, dot]
    refine ⟨axis p, (isUnaryAxis_iff _).mpr ⟨p, hp, rfl⟩, ?_⟩
    intro M hMS
    have hv : vectorPart M = zeroCoordinates := by
      by_contra h
      exact hnonscalar ⟨M, hMS, h⟩
    have hm := hermitian_reconstruct (hH M hMS)
    refine ⟨scalarPart M, 0, ?_⟩
    calc
      M = matrix (scalarPart M) zeroCoordinates := by simpa only [hv] using hm.symm
      _ = matrix (scalarPart M) (scale 0 p) := by rw [scale_zero]
      _ = _ := affine_axis_eq _ _ _

/-- Anticommuting with a nonzero traceless Hermitian matrix forces the scalar
part to vanish, even before any nonparallel-axis comparison is used. -/
theorem matrix_anticommute_axis_iff (a : ℝ) (u v : Coordinates)
    (hv : v ≠ zeroCoordinates) :
    anticommutator (matrix a u) (axis v) = 0 ↔ a = 0 ∧ dot u v = 0 := by
  change anticommutator (matrix a u) (matrix 0 v) = 0 ↔ _
  rw [matrix_anticommutator_zero_iff]
  simp only [mul_zero, zero_add, scale_zero, vecAdd_zero_right,
    scale_eq_zero_iff, hv, or_false]
  exact and_comm

/-- Nonparallel axes with nonzero nonscalar coefficients cannot commute. -/
theorem nonparallel_affine_not_commute (a b c d : ℝ) (u v : Coordinates)
    (hnp : cross u v ≠ zeroCoordinates) (hbd : b * d ≠ 0) :
    matrix a (scale b u) * matrix c (scale d v) ≠
      matrix c (scale d v) * matrix a (scale b u) := by
  intro h
  have hc := (matrix_commute_iff a c (scale b u) (scale d v)).mp h
  rw [cross_scale] at hc
  exact ((scale_eq_zero_iff (b * d) (cross u v)).mp hc).elim hbd hnp

/-- The paper's scalar-part elimination, proved from the concrete matrix
anticommutator. Unit-length hypotheses are unnecessary for this local step. -/
theorem nonparallel_affine_anticommute_iff (a b c d : ℝ) (u v : Coordinates)
    (hnp : cross u v ≠ zeroCoordinates) (hbd : b * d ≠ 0) :
    anticommutator (matrix a (scale b u)) (matrix c (scale d v)) = 0 ↔
      a = 0 ∧ c = 0 ∧ dot u v = 0 := by
  rw [matrix_anticommutator_zero_iff]
  constructor
  · rintro ⟨hs, hv⟩
    have hb : b ≠ 0 := by
      intro h
      apply hbd
      simp [h]
    have hd : d ≠ 0 := by
      intro h
      apply hbd
      simp [h]
    have hlin : vecAdd (scale (c * b) u) (scale (a * d) v) = zeroCoordinates := by
      rw [vecAdd_comm]
      simpa only [scale_scale] using hv
    obtain ⟨hcb, had⟩ := nonparallel_linear_combination hnp hlin
    have hc : c = 0 := (mul_eq_zero.mp hcb).resolve_right hb
    have ha : a = 0 := (mul_eq_zero.mp had).resolve_right hd
    have hdot : dot u v = 0 := by
      rw [ha, hc, zero_mul, zero_add, dot_scale] at hs
      exact (mul_eq_zero.mp hs).resolve_left hbd
    exact ⟨ha, hc, hdot⟩
  · rintro ⟨rfl, rfl, horth⟩
    simp [dot_scale, horth]

/-- Same statement in the literal `a I + b P`, `c I + d Q` notation. -/
theorem nonparallel_affine_anticommute_iff_expanded
    (a b c d : ℝ) (u v : Coordinates)
    (hnp : cross u v ≠ zeroCoordinates) (hbd : b * d ≠ 0) :
    anticommutator ((a : ℂ) • (1 : UnaryMatrix) + (b : ℂ) • axis u)
      ((c : ℂ) • (1 : UnaryMatrix) + (d : ℂ) • axis v) = 0 ↔
      a = 0 ∧ c = 0 ∧ dot u v = 0 := by
  rw [← affine_axis_eq, ← affine_axis_eq]
  exact nonparallel_affine_anticommute_iff a b c d u v hnp hbd

end

end AdditiveDichotomyRebuild.OneSitePauliAlgebra
