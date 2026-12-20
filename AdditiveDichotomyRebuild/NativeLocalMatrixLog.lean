import Mathlib

/-!
The principal logarithm in the operator norm.  The definition uses the actual
continuous functional calculus of `Complex.log`, rather than a selected logarithm.
-/

namespace AdditiveDichotomyRebuild.NativeLocalMatrixLog

noncomputable section
open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A]

/-- The principal logarithm of a normal element, with the usual CFC junk value
outside its domain. Every theorem below verifies the required domain internally. -/
def principalLog (U : A) : A := cfc Complex.log U

theorem spectrum_sub_one_norm_le (U : A) [IsStarNormal U]
    {z : ℂ} (hz : z ∈ spectrum ℂ U) : ‖z - 1‖ ≤ ‖U - 1‖ := by
  have h := norm_apply_le_norm_cfc (fun z : ℂ => z - 1) U hz
  rw [cfc_sub (fun z : ℂ => z) (fun _ => 1) U, cfc_id' ℂ U, cfc_const_one ℂ U] at h
  exact h

theorem spectrum_mem_slitPlane (U : A) [IsStarNormal U] (hU : ‖U - 1‖ < 1)
    {z : ℂ} (hz : z ∈ spectrum ℂ U) : z ∈ Complex.slitPlane := by
  have h := Complex.mem_slitPlane_of_norm_lt_one
    ((spectrum_sub_one_norm_le U hz).trans_lt hU)
  simpa only [add_sub_cancel] using h

theorem continuousOn_log_spectrum (U : A) [IsStarNormal U] (hU : ‖U - 1‖ < 1) :
    ContinuousOn Complex.log (spectrum ℂ U) :=
  continuousOn_id.clog fun _ hz => spectrum_mem_slitPlane U hU hz

/-- The actual exponential in the Banach algebra inverts the principal local log. -/
theorem exp_principalLog (U : A) [IsStarNormal U] (hU : ‖U - 1‖ < 1) :
    NormedSpace.exp (principalLog U) = U := by
  have hc := continuousOn_log_spectrum U hU
  rw [principalLog, ← CFC.complex_exp_eq_normedSpace_exp,
    ← cfc_comp Complex.exp Complex.log U (hg := Complex.continuous_exp.continuousOn) (hf := hc)]
  calc
    cfc (Complex.exp ∘ Complex.log) U = cfc (id : ℂ → ℂ) U := by
      apply cfc_congr
      intro z hz
      exact Complex.exp_log (Complex.slitPlane_ne_zero (spectrum_mem_slitPlane U hU hz))
    _ = U := cfc_id ℂ U

/-- A unitary's principal local logarithm is skew-adjoint. -/
theorem star_principalLog (U : A) (hu : U ∈ unitary A) :
    star (principalLog U) = -principalLog U := by
  rw [principalLog, ← cfc_star, ← cfc_neg]
  apply cfc_congr
  intro z hz
  have hn : ‖z‖ = 1 := CStarRing.norm_of_mem_unitary
    (spectrum_subset_unitary_of_mem_unitary hu hz)
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re, Complex.neg_re, Complex.log_re, hn,
      Real.log_one, neg_zero]
  · simp

/-- A dimension-independent Lipschitz bound on the closed half-radius ball. -/
theorem norm_principalLog_le (U : A) [IsStarNormal U] (hU : ‖U - 1‖ ≤ 1 / 2) :
    ‖principalLog U‖ ≤ (3 / 2) * ‖U - 1‖ := by
  apply norm_cfc_le (by positivity)
  intro z hz
  have hs := spectrum_sub_one_norm_le U hz
  have hb := Complex.norm_log_one_add_half_le_self (hs.trans hU)
  simp only [add_sub_cancel] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hs (by norm_num))

/-- The genuine polynomial truncation of the logarithm, up to degree `k-1`. -/
def logTaylor (k : ℕ) (X : A) : A :=
  ∑ j ∈ Finset.range k, ((-1) ^ (j + 1) / j : ℂ) • X ^ j

theorem cfc_logTaylor (U : A) [IsStarNormal U] (k : ℕ) :
    cfc (fun z : ℂ => Complex.logTaylor k (z - 1)) U = logTaylor k (U - 1) := by
  have he : (fun z : ℂ => Complex.logTaylor k (z - 1)) =
      ∑ j ∈ Finset.range k, (fun z : ℂ =>
        ((-1) ^ (j + 1) / j) * (z - 1) ^ j) := by
    ext z
    simp only [Complex.logTaylor, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, cfc_sum _ U _ (by intro j _; fun_prop)]
  unfold logTaylor
  apply Finset.sum_congr rfl
  intro j _
  rw [cfc_const_mul _ (fun z : ℂ => (z - 1) ^ j) U,
    cfc_pow (fun z : ℂ => z - 1) j U,
    cfc_sub (fun z : ℂ => z) (fun _ => 1) U, cfc_id' ℂ U, cfc_const_one ℂ U]

/-- Explicit Taylor error on a fixed, dimension-independent local chart. -/
theorem norm_principalLog_sub_taylor_le (U : A) [IsStarNormal U]
    (hU : ‖U - 1‖ ≤ 1 / 2) (k : ℕ) :
    ‖principalLog U - logTaylor (k + 1) (U - 1)‖ ≤
      2 * ‖U - 1‖ ^ (k + 1) / (k + 1) := by
  have hu : ‖U - 1‖ < 1 := lt_of_le_of_lt hU (by norm_num)
  have hc := continuousOn_log_spectrum U hu
  rw [principalLog, ← cfc_logTaylor, ← cfc_sub (hf := hc)
    (hg := by unfold Complex.logTaylor; fun_prop)]
  apply norm_cfc_le (by positivity)
  intro z hz
  have hs := spectrum_sub_one_norm_le U hz
  have hzhalf : ‖z - 1‖ ≤ 1 / 2 := hs.trans hU
  have hzlt : ‖z - 1‖ < 1 := hs.trans_lt hu
  have hb := Complex.norm_log_sub_logTaylor_le k hzlt
  simp only [add_sub_cancel] at hb
  apply hb.trans
  have hi : (1 - ‖z - 1‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  calc
    ‖z - 1‖ ^ (k + 1) * (1 - ‖z - 1‖)⁻¹ / (k + 1) ≤
        ‖U - 1‖ ^ (k + 1) * 2 / (k + 1) := by gcongr
    _ = _ := by ring

@[simp] theorem logTaylor_two (X : A) : logTaylor 2 X = X := by
  simp [logTaylor, Finset.sum_range_succ]

@[simp] theorem logTaylor_three (X : A) :
    logTaylor 3 X = X - (1 / 2 : ℂ) • X ^ 2 := by
  simp [logTaylor, Finset.sum_range_succ]
  module

@[simp] theorem logTaylor_four (X : A) :
    logTaylor 4 X = X - (1 / 2 : ℂ) • X ^ 2 + (1 / 3 : ℂ) • X ^ 3 := by
  simp [logTaylor, Finset.sum_range_succ]
  module

theorem quadratic_error (U : A) [IsStarNormal U] (hU : ‖U - 1‖ ≤ 1 / 2) :
    ‖principalLog U - (U - 1)‖ ≤ ‖U - 1‖ ^ 2 := by
  convert norm_principalLog_sub_taylor_le U hU 1 using 1 <;> simp
  ring

theorem cubic_error (U : A) [IsStarNormal U] (hU : ‖U - 1‖ ≤ 1 / 2) :
    ‖principalLog U - ((U - 1) - (1 / 2 : ℂ) • (U - 1) ^ 2)‖ ≤
      (2 / 3) * ‖U - 1‖ ^ 3 := by
  convert norm_principalLog_sub_taylor_le U hU 2 using 1 <;> simp
  ring

theorem quartic_error (U : A) [IsStarNormal U] (hU : ‖U - 1‖ ≤ 1 / 2) :
    ‖principalLog U - ((U - 1) - (1 / 2 : ℂ) • (U - 1) ^ 2 +
      (1 / 3 : ℂ) • (U - 1) ^ 3)‖ ≤ (1 / 2) * ‖U - 1‖ ^ 4 := by
  convert norm_principalLog_sub_taylor_le U hU 3 using 1 <;> simp
  ring

/-- Scalars are exactly scalar multiples of the actual algebra identity. -/
def IsScalar (U : A) : Prop := ∃ z : ℂ, U = z • (1 : A)

theorem principalLog_nonscalar (U : A) [IsStarNormal U] (hU : ‖U - 1‖ < 1)
    (hns : ¬IsScalar U) : ¬IsScalar (principalLog U) := by
  rintro ⟨z, hz⟩
  apply hns
  refine ⟨Complex.exp z, ?_⟩
  rw [← exp_principalLog U hU, hz]
  simpa only [Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ] using
    (NormedSpace.algebraMap_exp_comm (𝔸 := A) z).symm

end
end AdditiveDichotomyRebuild.NativeLocalMatrixLog
