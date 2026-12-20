import AdditiveDichotomyRebuild.PositiveNativeInverseSearchMachine

/-! The actual rounded native powers and the actual computed adjoint are
compared to the original unitary at the precision used by the search. -/
namespace AdditiveDichotomyRebuild.PositiveNativeInverseSearch
open GateSemantics BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog NativeLocalMatrixLog
open FixedMatrixLogPrecision (C δ coefficientExponent coefficient_le_two_pow d_sq_le_C)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

theorem rounded_power_error {d : ℕ} [NeZero d] (A : Data d) (m : ℕ)
    (U : Matrix (Fin d) (Fin d) ℂ) (U_norm : ‖U‖ ≤ 1) (A_norm : ‖matrixValue A m‖ ≤ 2)
    (a : ℝ)
    (stepError : 2*(d:ℝ)^3/(2:ℝ)^m + ‖matrixValue A m - U‖ ≤ a) (q : ℕ) :
    ‖matrixValue (powerData A m q) m - U^q‖ ≤ ((2:ℝ)^q - 1)*a := by
  induction q with
  | zero => simp [powerData]
  | succ q ih =>
    let T := matrixValue (powerData A m q) m
    let B := matrixValue A m
    have hu : ‖U^q‖ ≤ 1 := (norm_pow_le U q).trans (by simpa using pow_le_pow_left₀ (norm_nonneg U) U_norm q)
    have hmul : T*B - U^(q+1) = (T-U^q)*B + U^q*(B-U) := by
      rw [pow_succ]
      noncomm_ring
    have hh : ‖T*B - U^(q+1)‖ ≤ 2 * ‖T-U^q‖ + ‖B-U‖ := by
      rw [hmul]
      apply (norm_add_le _ _).trans
      have h1 := (norm_mul_le (T-U^q) B).trans (mul_le_mul_of_nonneg_left A_norm (norm_nonneg _))
      have h2 := (norm_mul_le (U^q) (B-U)).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
      simpa only [one_mul, mul_comm _ (2:ℝ)] using add_le_add h1 h2
    have hround := multiplyData_operator_error (powerData A m q) A m
    rw [operatorNorm_eq] at hround
    change ‖matrixValue (multiplyData (powerData A m q) A m) m - U^(q+1)‖ ≤ _
    apply (norm_sub_le_norm_sub_add_norm_sub _ (T*B) _).trans
    have h := add_le_add hround hh
    have he := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)
    rw [pow_succ (2:ℝ) q]
    dsimp only [T,B] at h ⊢
    linarith

variable (G : GateLibrary) (g : Fin G.size)

theorem target_norm : ‖target G g‖ = 1 := by
  let U := G.matrix g
  have hu := G.unitary g
  let : Nonempty (Bits (G.arity g)) := ⟨fun _ => 0⟩
  have h := CStarRing.norm_of_mem_unitary (Unitary.mem_iff.mpr hu)
  change ‖indexEquiv (Bits (G.arity g)) U‖ = 1
  rw [StarAlgEquiv.norm_map]
  exact h

theorem gateData_error (b : ℕ) :
    ‖matrixValue (gateData G g b) (b+2) - target G g‖ ≤ (nativeDimension G g:ℝ)^2 * δ b := by
  let clock : List Bool := List.replicate b true
  have h := BinaryFixedAlgebraicMatrix.fixedMatrixData_operator_error (target G g) (target_algebraic G g) clock
  simp only [clock, List.length_replicate, operatorNorm_eq] at h
  rw [FixedMatrixLogPrecision.δ_eq_zpow]
  change ‖BinaryFixedAlgebraicMatrix.matrixValue (gateData G g b) (b+2) - target G g‖ ≤
    (Fintype.card (Bits (G.arity g)):ℝ)^2 * 2^(-(b:ℤ))
  exact h

/-- The native power error and the numerical adjoint error together are at
most one reciprocal unit of the stronger internal accuracy. -/
theorem trialPerturbation_le (r q : ℕ) (hr : 0 < r) :
    let b := trialPrecision (nativeDimension G g) r q
    let A := gateData G g b
    ‖(matrixValue (powerData A (b+2) q) (b+2) - matrixValue (adjointData A) (b+2)) -
       ((target G g)^q - star (target G g))‖ ≤
      1 / ((scale (nativeDimension G g) * r : ℕ) : ℝ) := by
  let d := nativeDimension G g
  let s := scale d * r
  let b := trialPrecision d r q
  let A := gateData G g b
  let U := target G g
  let : NeZero d := ⟨Fintype.card_ne_zero⟩
  change ‖(matrixValue (powerData A (b+2) q) (b+2) - matrixValue (adjointData A) (b+2)) -
       (U^q - star U)‖ ≤ 1 / (s:ℝ)
  have hb : b = q + s + coefficientExponent d := rfl
  have hpow : (2:ℝ)^coefficientExponent d ≤ (2:ℝ)^b :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hcoeff : C d / (2:ℝ)^b ≤ 1 :=
    (div_le_one (by positivity)).mpr ((coefficient_le_two_pow d).trans hpow)
  have he := gateData_error G g b
  change ‖matrixValue A (b+2) - U‖ ≤ (d:ℝ)^2 * δ b at he
  have hstep := FixedMatrixLogPrecision.coefficient_error_le d b (b+2) (by omega)
  have hbase : 2*(d:ℝ)^3/(2:ℝ)^(b+2) + ‖matrixValue A (b+2) - U‖ ≤ C d / (2:ℝ)^b := by
    linarith [show (0:ℝ) ≤ 2*(d:ℝ)^2/(2:ℝ)^(b+2) by positivity]
  have heC : ‖matrixValue A (b+2) - U‖ ≤ C d / (2:ℝ)^b :=
    le_trans (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 2*(d:ℝ)^3/(2:ℝ)^(b+2))) hbase
  have hu : ‖U‖ = 1 := target_norm G g
  have hn : ‖matrixValue A (b+2)‖ ≤ 2 := by
    have h := norm_sub_le_norm_sub_add_norm_sub (matrixValue A (b+2)) U 0
    simp only [sub_zero, hu] at h
    linarith
  have hp := rounded_power_error A (b+2) U hu.le hn (C d/(2:ℝ)^b) hbase q
  have hadj : ‖matrixValue (adjointData A) (b+2) - star U‖ ≤ C d / (2:ℝ)^b := by
    rw [matrixValue_adjoint]
    change ‖star (matrixValue A (b+2)) - star U‖ ≤ _
    rw [← star_sub, norm_star]
    exact heC
  have hid : (matrixValue (powerData A (b+2) q) (b+2) - matrixValue (adjointData A) (b+2)) -
      (U^q - star U) =
      (matrixValue (powerData A (b+2) q) (b+2) - U^q) -
        (matrixValue (adjointData A) (b+2) - star U) := by abel
  rw [hid]
  apply (norm_sub_le _ _).trans
  apply (add_le_add hp hadj).trans
  have hsp : (s:ℝ) ≤ (2:ℝ)^s := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self : s < 2^s))
  calc
    _ = ((2:ℝ)^q * C d) / (2:ℝ)^b := by ring
    _ ≤ ((2:ℝ)^q * (2:ℝ)^coefficientExponent d) / (2:ℝ)^b := by
      gcongr
      exact coefficient_le_two_pow d
    _ = 1 / (2:ℝ)^s := by
      rw [hb, pow_add, pow_add]
      field_simp
    _ ≤ 1 / (s:ℝ) := by
      apply one_div_le_one_div_of_le _ hsp
      dsimp [s, scale]
      positivity

end
end AdditiveDichotomyRebuild.PositiveNativeInverseSearch
