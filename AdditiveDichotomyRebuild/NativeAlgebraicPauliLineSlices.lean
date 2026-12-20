import AdditiveDichotomyRebuild.ProductPreserverAlgebraicFactorsSlices

/-!
# Algebraicity of involutive unary tensor factors

Suppose a nonzero scalar multiple of a tensor product of unary
involutions has algebraic entries. For each factor, a nonzero matrix
slice gives a scalar multiple of the involution. Squaring the slice
shows that the square of its scalar is algebraic, hence so are the
scalar and the involution.
-/
namespace AdditiveDichotomyRebuild.NativeAlgebraicPauliLine
open GateSemantics CollectiveConservation PortTensorFactorization
open ProductPreserverAlgebraicFactors
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- An actual algebraic nonzero scalar multiple of an involution makes
both the original scalar and the original involution algebraic. -/
theorem algebraic_involution_of_slice (A B : UnaryMatrix) (hA : A*A = 1)
    (c : ℂ) (hc : c ≠ 0) (hB : B = c • A) (hBa : AlgebraicMatrix B) :
    IsAlgebraic ℚ c ∧ AlgebraicMatrix A := by
  have hsq : B*B = c^2 • (1 : UnaryMatrix) := by
    rw [hB,smul_mul_assoc,mul_smul_comm,hA,smul_smul,pow_two]
  have hca : IsAlgebraic ℚ (c^2) := by
    have h := (hBa.mul hBa) 0 0
    simpa only [hsq,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using h
  have hcalg : IsAlgebraic ℚ c := IsAlgebraic.of_pow (n := 2) (by decide) hca
  refine ⟨hcalg,?_⟩
  have hrec : A = c⁻¹ • B := by rw [hB,smul_smul,inv_mul_cancel₀ hc,one_smul]
  intro b e
  rw [hrec]
  exact hcalg.inv.mul (hBa b e)

/-- Every original unary involution in an algebraic pure tensor is
algebraic, even if the displayed global scalar is initially arbitrary.
The actual slices and their nonzero scalars are constructed internally. -/
theorem tensor_involutions_algebraic {n : ℕ} (T : QubitMatrix n)
    (hTa : AlgebraicMatrix T) (A : Fin n → UnaryMatrix)
    (hA : ∀ i, A i * A i = 1) (c : ℂ) (hc : c ≠ 0)
    (hT : T = c • tensorFactors A) : ∀ i, AlgebraicMatrix (A i) := by
  classical
  have hsq : tensorFactors A * tensorFactors A = 1 := tensorFactors_square_one A hA
  have hne : tensorFactors A ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hsq
    exact zero_ne_one hsq
  obtain ⟨y,x,hentry⟩ : ∃ y x, tensorFactors A y x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (Matrix.ext h)
  have hprod : (∏ i, A i (y i) (x i)) ≠ 0 := hentry
  let s (i : Fin n) : ℂ := c * ∏ j ∈ Finset.univ.erase i, A j (y j) (x j)
  let B (i : Fin n) : UnaryMatrix := fun b e =>
    T (Function.update y i b) (Function.update x i e)
  have hs (i : Fin n) : s i ≠ 0 := by
    apply mul_ne_zero hc
    exact Finset.prod_ne_zero_iff.mpr (fun j _ =>
      Finset.prod_ne_zero_iff.mp hprod j (Finset.mem_univ j))
  have hB (i : Fin n) : B i = s i • A i := by
    ext b e
    change T (Function.update y i b) (Function.update x i e) = s i * A i b e
    rw [hT]
    simp only [Matrix.smul_apply,smul_eq_mul,tensorFactors_endpoint_slice,s]
    ring
  intro i
  exact (algebraic_involution_of_slice (A i) (B i) (hA i) (s i) (hs i) (hB i)
    (fun b e => hTa _ _)).2

end
end AdditiveDichotomyRebuild.NativeAlgebraicPauliLine
