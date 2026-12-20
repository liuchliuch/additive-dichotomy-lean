import AdditiveDichotomyRebuild.CollectiveAlgebraicFrame
import AdditiveDichotomyRebuild.LocalAdjointProductRigidity
import AdditiveDichotomyRebuild.NativeDeterminantNormalization

namespace AdditiveDichotomyRebuild.ProductPreserverAlgebraicFactors
noncomputable section
open GateSemantics CollectiveConservation LocalAdjointProductRigidity
open NativeDeterminantNormalization
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem algebraic_norm_sq (z : ℂ) (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (‖z‖ ^ 2) := by
  have h := ((algebraic_re hz).pow 2).add ((algebraic_im hz).pow 2)
  convert h using 1
  simpa only [Complex.normSq_apply,pow_two] using Complex.sq_norm z

/-- A nonzero scalar multiple of a unitary matrix determines its scalar
modulus from the norm of its first column. Algebraicity is therefore derived
from the actual slice entries rather than from the original scalar. -/
theorem algebraic_scalar_norm_of_unitary_slice (V A : UnaryMatrix) (hV : IsUnitary V)
    (d : ℂ) (hA : A = d • V) (ha : ∀ b c, IsAlgebraic ℚ (A b c)) :
    IsAlgebraic ℚ ‖d‖ := by
  have hcol : (∑ b : Bit, ‖V b 0‖ ^ 2) = 1 := by
    have h := unitary_mulVec_norm_sq hV (Pi.single 0 (1:ℂ))
    simpa only [Matrix.mulVec_single_one,Matrix.col_apply,Pi.single_apply,
      apply_ite,norm_one,norm_zero,ite_pow,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),
      Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h
  have hnorm : (∑ b : Bit, ‖A b 0‖ ^ 2) = ‖d‖ ^ 2 := by
    simp only [hA,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow]
    rw [← Finset.mul_sum,hcol,mul_one]
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [← hnorm]
  exact algebraic_finset_sum Finset.univ _ (fun b _ => algebraic_norm_sq (A b 0) (ha b 0))

/-- Recover a unitary matrix with algebraic entries from a genuine nonzero
slice proportional to an actual unitary factor. The phase relating the new
and old factors is proved to have norm one. -/
theorem exists_algebraic_unitary_from_slice (V A : UnaryMatrix) (hV : IsUnitary V)
    (d : ℂ) (hd : d ≠ 0) (hA : A = d • V)
    (ha : ∀ b c, IsAlgebraic ℚ (A b c)) :
    ∃ (W : UnaryFrame) (θ : ℂ), ‖θ‖ = 1 ∧ W.matrix = θ • V ∧
      ∀ b c, IsAlgebraic ℚ (W.matrix b c) := by
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have halg : IsAlgebraic ℚ (‖d‖ : ℂ) :=
    (algebraic_ofReal_iff _).mpr (algebraic_scalar_norm_of_unitary_slice V A hV d hA ha)
  let θ : ℂ := (‖d‖ : ℂ)⁻¹ * d
  have hθ : ‖θ‖ = 1 := by
    simp only [θ,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg d)]
    exact inv_mul_cancel₀ hn
  let W : UnaryFrame := ⟨(‖d‖ : ℂ)⁻¹ • A, by
    rw [hA,smul_smul]
    exact unitary_smul_of_norm_one hV hθ⟩
  refine ⟨W,θ,hθ,?_,?_⟩
  · change (‖d‖ : ℂ)⁻¹ • A = θ • V
    rw [hA,smul_smul]
  · intro b c
    exact halg.inv.mul (ha b c)

end
end AdditiveDichotomyRebuild.ProductPreserverAlgebraicFactors
