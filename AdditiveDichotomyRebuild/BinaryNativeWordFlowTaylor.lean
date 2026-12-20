import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixLogTaylor
import AdditiveDichotomyRebuild.NativeWordLogNumerators
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Nat.Choose.Basic

namespace AdditiveDichotomyRebuild.BinaryNativeWordFlow
open ComputationalBitModel BinaryFixedComplexMatrix NativeLocalMatrixLog
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

section Analytic
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] [NormOneClass R]

def exactTerm (X : R) (j : ℕ) : R := (j.factorial : ℂ)⁻¹ • X^j
def exactTaylor (X : R) (count : ℕ) : R := ∑ j ∈ Finset.range count, exactTerm X j

@[simp] theorem exactTerm_zero (X : R) : exactTerm X 0 = 1 := by simp [exactTerm]

theorem exactTerm_succ (X : R) (j : ℕ) :
    exactTerm X (j+1) = ((j+1:ℕ):ℂ)⁻¹ • (exactTerm X j * X) := by
  simp only [exactTerm,Nat.factorial_succ,Nat.cast_mul,mul_inv_rev,pow_succ,
    smul_mul_assoc,smul_smul]
  congr 1
  exact mul_comm _ _

theorem exactTerm_norm_le_one (X : R) (hX : ‖X‖ ≤ 1) (j : ℕ) :
    ‖exactTerm X j‖ ≤ 1 := by
  rw [exactTerm,norm_smul,norm_inv,Complex.norm_natCast]
  have hf : 1 ≤ (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  exact (mul_le_mul (inv_le_one_of_one_le₀ hf)
    ((norm_pow_le X j).trans (pow_le_one₀ (norm_nonneg X) hX)) (norm_nonneg _) (by positivity)).trans_eq (one_mul _)

theorem exp_tail_le (X : R) (hX : ‖X‖ ≤ 1) (k : ℕ) :
    ‖NormedSpace.exp X-exactTaylor X (k+1)‖ ≤ 3/(2:ℝ)^k := by
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℂ) X
  have hn := (summable_nat_add_iff (k+1)).2
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X)
  have he := hs.sum_add_tsum_nat_add (k+1)
  rw [← congrFun (NormedSpace.exp_eq_tsum (𝔸 := R) ℂ) X] at he
  have htail : NormedSpace.exp X-exactTaylor X (k+1) =
      ∑' j : ℕ, exactTerm X (j+(k+1)) := by
    change _ = ∑' j : ℕ, ((j+(k+1)).factorial:ℂ)⁻¹ • X^(j+(k+1))
    rw [← he]
    simp only [exactTaylor,exactTerm,add_sub_cancel_left]
  have hsum : Summable (fun j : ℕ => (j.factorial:ℝ)⁻¹) := by
    simpa using (NormedSpace.expSeries_summable' (𝕂 := ℝ) (1:ℝ))
  have hb (j : ℕ) : ‖exactTerm X (j+(k+1))‖ ≤
      (j.factorial:ℝ)⁻¹ * ((k+1).factorial:ℝ)⁻¹ := by
    rw [exactTerm,norm_smul,norm_inv,Complex.norm_natCast]
    have hp : ‖X^(j+(k+1))‖ ≤ 1 :=
      (norm_pow_le X _).trans (pow_le_one₀ (norm_nonneg X) hX)
    have hf : (j.factorial:ℝ)*((k+1).factorial:ℝ) ≤ ((j+(k+1)).factorial:ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j (k+1))
    calc
      _ ≤ (((j+(k+1)).factorial:ℝ)⁻¹)*1 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ ((j.factorial:ℝ)*((k+1).factorial:ℝ))⁻¹ := by
        rw [mul_one]
        exact inv_anti₀ (by positivity) hf
      _ = _ := by rw [mul_inv_rev]; ring
  have hfactorial : (2:ℝ)^k ≤ ((k+1).factorial:ℝ) := by
    have h := Nat.factorial_mul_pow_le_factorial (m := 1) (n := k)
    simpa only [Nat.factorial_one,one_mul,show 1+1=2 by rfl,Nat.add_comm 1 k,Nat.cast_pow,Nat.cast_ofNat] using
      (show ((Nat.factorial 1*(1+1)^k:ℕ):ℝ) ≤ ((1+k).factorial:ℝ) from by exact_mod_cast h)
  rw [htail]
  calc
    _ ≤ ∑' j : ℕ, ‖exactTerm X (j+(k+1))‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' j : ℕ, (j.factorial:ℝ)⁻¹*((k+1).factorial:ℝ)⁻¹ :=
      Summable.tsum_le_tsum hb hn (hsum.mul_right _)
    _ = Real.exp 1*((k+1).factorial:ℝ)⁻¹ := by
      rw [tsum_mul_right]
      congr 1
      have h := congrFun (NormedSpace.exp_eq_tsum (𝔸 := ℝ) ℝ) 1
      simpa [Real.exp_eq_exp_ℝ] using h.symm
    _ ≤ 3*((k+1).factorial:ℝ)⁻¹ := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
    _ ≤ 3/(2:ℝ)^k := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hfactorial) (by norm_num)
end Analytic

def termData {d : ℕ} (B : Data d) (m : ℕ) : ℕ → Data d
  | 0 => identityData d m
  | j+1 => divideData (multiplyData (termData B m j) B m) (j+1) m

def taylorData {d : ℕ} (B : Data d) (m count : ℕ) : Data d :=
  ∑ j ∈ Finset.range count, termData B m j

theorem termData_fits {d a : ℕ} {B : Data d} (hB : matrixFits a B) (m j : ℕ) :
    matrixFits (m+1+j*(a+d+3)) (termData B m j) := by
  induction j with
  | zero => simpa only [termData,Nat.zero_mul,Nat.add_zero] using identityData_fits d m
  | succ j ih =>
    have h := divideData_fits (multiplyData_fits ih hB m) (j+1) m
    unfold termData
    convert h using 1 <;> ring

end
end AdditiveDichotomyRebuild.BinaryNativeWordFlow
