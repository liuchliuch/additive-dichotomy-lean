import AdditiveDichotomyRebuild.NativeFixedMatrixEntryError

/-! A robust finite polynomial for the actual principal logarithm.
Only the original target must be normal. The numerically approximated
input may be an arbitrary matrix in the indicated norm ball. -/
namespace AdditiveDichotomyRebuild.NativeLocalMatrixLogApproximation
open NativeLocalMatrixLog
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A : Type*} [CStarAlgebra A] [NormOneClass A]

theorem norm_pow_sub_pow_le (X Y : A) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (k : ℕ) :
    ‖X^k-Y^k‖ ≤ (k:ℝ)*‖X-Y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hpow : ‖Y^k‖ ≤ 1 :=
        (norm_pow_le Y k).trans (pow_le_one₀ (norm_nonneg Y) hY)
      have he : X^(k+1)-Y^(k+1) = (X^k-Y^k)*X+Y^k*(X-Y) := by
        simp only [pow_succ]
        noncomm_ring
      rw [he]
      calc
        _ ≤ ‖(X^k-Y^k)*X‖+‖Y^k*(X-Y)‖ := norm_add_le _ _
        _ ≤ ‖X^k-Y^k‖*‖X‖+‖Y^k‖*‖X-Y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ((k:ℝ)*‖X-Y‖)*1+1*‖X-Y‖ :=
          add_le_add (mul_le_mul ih hX (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
        _ = _ := by push_cast; ring

theorem logTaylor_lipschitz (k : ℕ) (X Y : A) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖logTaylor k X-logTaylor k Y‖ ≤ (k:ℝ)*‖X-Y‖ := by
  have hterm (j : ℕ) :
      ‖((-1)^(j+1)/(j:ℂ):ℂ) • (X^j-Y^j)‖ ≤ ‖X-Y‖ := by
    cases j with
    | zero => simp
    | succ j =>
        have hj : (j:ℝ)+1 ≠ 0 := by positivity
        have hc : ‖((-1)^(j+1+1)/((j+1:ℕ):ℂ):ℂ)‖*((j+1:ℕ):ℝ) = 1 := by
          rw [norm_div,norm_pow,norm_neg,norm_one,one_pow,Complex.norm_natCast]
          push_cast
          field_simp
        rw [norm_smul]
        calc
          _ ≤ ‖((-1)^(j+1+1)/((j+1:ℕ):ℂ):ℂ)‖*
              (((j+1:ℕ):ℝ)*‖X-Y‖) :=
            mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le X Y hX hY (j+1)) (norm_nonneg _)
          _ = _ := by rw [← mul_assoc,hc,one_mul]
  rw [logTaylor,logTaylor,← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∑ j ∈ Finset.range k, ‖((-1)^(j+1)/(j:ℂ):ℂ) • (X^j-Y^j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range k, ‖X-Y‖ := Finset.sum_le_sum (fun j _ => hterm j)
    _ = _ := by simp

theorem robust_principalLog_taylor (U B : A) [IsStarNormal U]
    (hU : ‖U-1‖ ≤ 1/2) (hB : ‖B-1‖ ≤ 1) (k : ℕ) :
    ‖principalLog U-logTaylor (k+1) (B-1)‖ ≤
      (2:ℝ)^(-(k:ℤ))+((k+1:ℕ):ℝ)*‖U-B‖ := by
  have ht := norm_principalLog_sub_taylor_le U hU k
  have htail : ‖principalLog U-logTaylor (k+1) (U-1)‖ ≤ (2:ℝ)^(-(k:ℤ)) := by
    apply ht.trans
    calc
      _ ≤ 2*‖U-1‖^(k+1) := div_le_self (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
      _ ≤ 2*(1/2:ℝ)^(k+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hU _) (by norm_num)
      _ = _ := by rw [zpow_neg,zpow_natCast,pow_succ]; simp; ring
  have hl := logTaylor_lipschitz (k+1) (U-1) (B-1) (hU.trans (by norm_num)) hB
  have he : (U-1)-(B-1) = U-B := by abel
  rw [he] at hl
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add htail hl)

section Matrices
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- An entrywise approximation of the original unitary suffices to
compute its logarithm. Normality of the numerical matrix is unnecessary. -/
theorem matrixLog_taylor_from_entries (U B : Matrix ι ι ℂ)
    (hleft : U.conjTranspose*U = 1) (hright : U*U.conjTranspose = 1)
    (hU : operatorNorm (U-1) ≤ 1/2) (ε : ℝ)
    (hentries : ∀ i j, ‖U i j-B i j‖ ≤ ε)
    (hprecision : (Fintype.card ι:ℝ)^2*ε ≤ 1/2) (k : ℕ) :
    operatorNorm (matrixLog U-logTaylor (k+1) (B-1)) ≤
      (2:ℝ)^(-(k:ℤ))+((k+1:ℕ):ℝ)*(Fintype.card ι:ℝ)^2*ε := by
  let := isStarNormal_of_mem_unitary (matrix_unitary U hleft hright)
  have he := NativeFixedMatrixEntryError.operatorNorm_sub_le_of_entries U B ε hentries
  have hB : ‖B-1‖ ≤ 1 := by
    have ht := norm_sub_le_norm_sub_add_norm_sub B U 1
    rw [norm_sub_rev B U] at ht
    change ‖U-B‖ ≤ _ at he
    change ‖U-1‖ ≤ _ at hU
    linarith
  have ht := robust_principalLog_taylor U B hU hB k
  apply ht.trans
  have hm := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ ((k+1:ℕ):ℝ))
  change ((k+1:ℕ):ℝ)*‖U-B‖ ≤ ((k+1:ℕ):ℝ)*((Fintype.card ι:ℝ)^2*ε) at hm
  simpa only [mul_assoc,add_comm] using add_le_add_left hm ((2:ℝ)^(-(k:ℤ)))

end Matrices

end
end AdditiveDichotomyRebuild.NativeLocalMatrixLogApproximation
