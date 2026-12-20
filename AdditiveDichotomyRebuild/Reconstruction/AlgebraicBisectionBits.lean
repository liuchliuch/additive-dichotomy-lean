import AdditiveDichotomyRebuild.Reconstruction.AlgebraicBisection

/-! Integer bisection with a shared denominator. The integer updates represent
the same intervals as rational bisection. If the initial state `s` satisfies
`fitsState b s`, each component after `n` refinements has an offset encoding
of at most `b + n + 1` bits. The storage bound leaves the bit cost of arithmetic
and sign evaluation unspecified. -/
namespace AdditiveDichotomyReconstruction.AlgebraicBisectionBits
open AdditiveDichotomyReconstruction.AlgebraicHorner
open AdditiveDichotomyReconstruction.AlgebraicBisection

structure SharedDenominator where
  left : ℤ
  right : ℤ
  denominator : ℤ

def interval (s : SharedDenominator) : Interval :=
  ((s.left : ℚ) / s.denominator, (s.right : ℚ) / s.denominator)

/-- Do not reduce the two endpoints separately: retain one common denominator.
The rational comparison is exactly the branch test in `AlgebraicBisection`. -/
def stepZ (p : List ℚ) (s : SharedDenominator) : SharedDenominator :=
  if evalQ p (AlgebraicBisection.midpoint (interval s)) ≤ 0 then
    ⟨s.left + s.right, 2 * s.right, 2 * s.denominator⟩
  else ⟨2 * s.left, s.left + s.right, 2 * s.denominator⟩

def refineZ (p : List ℚ) (s : SharedDenominator) : ℕ → SharedDenominator
  | 0 => s
  | n + 1 => stepZ p (refineZ p s n)

theorem stepZ_denominator (p : List ℚ) (s : SharedDenominator) :
    (stepZ p s).denominator = 2 * s.denominator := by
  unfold stepZ
  split_ifs <;> rfl

theorem refineZ_denominator (p : List ℚ) (s : SharedDenominator) (n : ℕ) :
    (refineZ p s n).denominator = 2 ^ n * s.denominator := by
  induction n with
  | zero => simp [refineZ]
  | succ n ih => rw [refineZ, stepZ_denominator, ih, pow_succ]; ring

theorem stepZ_interval (p : List ℚ) (s : SharedDenominator)
    (hd : s.denominator ≠ 0) : interval (stepZ p s) = step p (interval s) := by
  have hdq : (s.denominator : ℚ) ≠ 0 := by exact_mod_cast hd
  unfold stepZ step
  split_ifs <;> apply Prod.ext <;>
    dsimp [interval, AlgebraicBisection.midpoint] <;> push_cast <;> field_simp [hdq] <;> ring

theorem refineZ_interval (p : List ℚ) (s : SharedDenominator)
    (hd : s.denominator ≠ 0) (n : ℕ) :
    interval (refineZ p s n) = refine p (interval s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [refineZ, stepZ_interval, ih]
      · rfl
      · rw [refineZ_denominator]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hd

/-- A signed integer is represented by offsetting its interval to the naturals.
`fits b z` needs at most b+1 binary digits for that offset (zeros permitted). -/
def fits (b : ℕ) (z : ℤ) : Prop := -(2 ^ b : ℤ) ≤ z ∧ z < 2 ^ b

theorem fits_add {b : ℕ} {x y : ℤ} (hx : fits b x) (hy : fits b y) :
    fits (b + 1) (x + y) := by
  rcases hx with ⟨hxl, hxu⟩
  rcases hy with ⟨hyl, hyu⟩
  simp only [fits, pow_succ]
  constructor <;> omega

theorem fits_double {b : ℕ} {x : ℤ} (hx : fits b x) :
    fits (b + 1) (2 * x) := by
  simpa [two_mul] using fits_add hx hx

/-- Explicit binary-storage interpretation: the offset belongs to Fin(2^(b+1)).
This does not claim a running time for computing the offset or serializing it. -/
theorem fits_offset {b : ℕ} {z : ℤ} (hz : fits b z) :
    ∃ u : ℕ, u < 2 ^ (b + 1) ∧ z = (u : ℤ) - 2 ^ b := by
  have hnonneg : 0 ≤ z + (2 ^ b : ℤ) := by rcases hz with ⟨hl, hu⟩; omega
  have heq : ((z + (2 ^ b : ℤ)).toNat : ℤ) = z + 2 ^ b :=
    Int.toNat_of_nonneg hnonneg
  refine ⟨(z + (2 ^ b : ℤ)).toNat, ?_, ?_⟩
  · have hlt : ((z + (2 ^ b : ℤ)).toNat : ℤ) < 2 ^ (b + 1) := by
      rw [heq, pow_succ]
      rcases hz with ⟨hl, hu⟩
      omega
    exact_mod_cast hlt
  · omega

def fitsState (b : ℕ) (s : SharedDenominator) : Prop :=
  fits b s.left ∧ fits b s.right ∧ fits b s.denominator

theorem stepZ_fits (p : List ℚ) {b : ℕ} {s : SharedDenominator}
    (h : fitsState b s) : fitsState (b + 1) (stepZ p s) := by
  rcases h with ⟨hl, hr, hd⟩
  unfold stepZ
  split_ifs
  · exact ⟨fits_add hl hr, fits_double hr, fits_double hd⟩
  · exact ⟨fits_double hl, fits_add hl hr, fits_double hd⟩

theorem refineZ_fits (p : List ℚ) {b : ℕ} {s : SharedDenominator}
    (h : fitsState b s) (n : ℕ) : fitsState (b + n) (refineZ p s n) := by
  induction n with
  | zero => simpa [refineZ] using h
  | succ n ih => simpa [refineZ, Nat.add_assoc] using stepZ_fits p ih

/-- Both numerators and the common denominator have b+n+1 offset bits after n
steps. This is a linear size bound independent of how the sign branches go. -/
theorem refineZ_binary_storage (p : List ℚ) {b : ℕ} {s : SharedDenominator}
    (h : fitsState b s) (n : ℕ) :
    ∃ l r d : ℕ,
      l < 2 ^ (b + n + 1) ∧ r < 2 ^ (b + n + 1) ∧ d < 2 ^ (b + n + 1) ∧
      (refineZ p s n).left = (l : ℤ) - 2 ^ (b + n) ∧
      (refineZ p s n).right = (r : ℤ) - 2 ^ (b + n) ∧
      (refineZ p s n).denominator = (d : ℤ) - 2 ^ (b + n) := by
  obtain ⟨hl, hr, hd⟩ := refineZ_fits p h n
  obtain ⟨l, hll, hle⟩ := fits_offset hl
  obtain ⟨r, hrl, hre⟩ := fits_offset hr
  obtain ⟨d, hdl, hde⟩ := fits_offset hd
  exact ⟨l, r, d, hll, hrl, hdl, hle, hre, hde⟩

/-- A rational AlgebraicBisection.midpoint itself uses the sum of the two integer numerators and
one additional factor 2 in the denominator; it has the next-round size bound. -/
theorem midpoint_representation (s : SharedDenominator) :
    AlgebraicBisection.midpoint (interval s) = ((s.left + s.right : ℤ) : ℚ) /
      ((2 * s.denominator : ℤ) : ℚ) := by
  dsimp [AlgebraicBisection.midpoint, interval]
  push_cast
  by_cases hd : (s.denominator : ℚ) = 0
  · simp [hd]
  · field_simp [hd]
    <;> ring

/-- Canonical initial common denominator; this is data extraction from rational
endpoints, not an additional algebraic-isolation hypothesis. -/
def ofInterval (I : Interval) : SharedDenominator :=
  ⟨I.1.num * (I.2.den : ℤ), I.2.num * (I.1.den : ℤ),
    (I.1.den : ℤ) * (I.2.den : ℤ)⟩

theorem ofInterval_positive (I : Interval) : 0 < (ofInterval I).denominator := by
  dsimp [ofInterval]
  exact mul_pos (by exact_mod_cast I.1.den_pos) (by exact_mod_cast I.2.den_pos)

theorem ofInterval_interval (I : Interval) : interval (ofInterval I) = I := by
  have hl : (I.1.num : ℚ) / (I.1.den : ℚ) = I.1 := Rat.num_div_den _
  have hr : (I.2.num : ℚ) / (I.2.den : ℚ) = I.2 := Rat.num_div_den _
  have hdl : (I.1.den : ℚ) ≠ 0 := by
    have : (0 : ℚ) < I.1.den := by exact_mod_cast I.1.den_pos
    exact ne_of_gt this
  have hdr : (I.2.den : ℚ) ≠ 0 := by
    have : (0 : ℚ) < I.2.den := by exact_mod_cast I.2.den_pos
    exact ne_of_gt this
  apply Prod.ext
  · change ((I.1.num * (I.2.den : ℤ) : ℤ) : ℚ) /
        (((I.1.den : ℤ) * (I.2.den : ℤ) : ℤ) : ℚ) = I.1
    calc
      _ = (I.1.num : ℚ) / I.1.den := by
        push_cast
        field_simp
      _ = I.1 := hl
  · change ((I.2.num * (I.1.den : ℤ) : ℤ) : ℚ) /
        (((I.1.den : ℤ) * (I.2.den : ℤ) : ℤ) : ℚ) = I.2
    calc
      _ = (I.2.num : ℚ) / I.2.den := by
        push_cast
        field_simp
      _ = I.2 := hr

/-- Exact bridge back to the pre-existing rational algorithm for every interval. -/
theorem refineZ_ofInterval (p : List ℚ) (I : Interval) (n : ℕ) :
    interval (refineZ p (ofInterval I) n) = refine p I n := by
  rw [refineZ_interval p _ (ne_of_gt (ofInterval_positive I)), ofInterval_interval]

end AdditiveDichotomyReconstruction.AlgebraicBisectionBits
