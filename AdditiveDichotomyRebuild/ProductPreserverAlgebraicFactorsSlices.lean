import AdditiveDichotomyRebuild.ProductPreserverAlgebraicFactorsNormalization

namespace AdditiveDichotomyRebuild.ProductPreserverAlgebraicFactors
noncomputable section
open GateSemantics CollectiveConservation LocalAdjointProductRigidity
open NativeDeterminantNormalization PortTensorFactorization
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem algebraic_prod {ι : Type*} [Fintype ι] (f : ι → ℂ)
    (hf : ∀ i, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∏ i, f i) := by
  apply mem_algebraicClosure_iff.mp
  exact (algebraicClosure ℚ ℂ).prod_mem (fun i _ => mem_algebraicClosure_iff.mpr (hf i))

theorem tensorFactors_algebraic {n : ℕ} (V : Fin n → UnaryMatrix)
    (hV : ∀ i b c, IsAlgebraic ℚ (V i b c)) (y x : Bits n) :
    IsAlgebraic ℚ (tensorFactors V y x) :=
  algebraic_prod _ (fun i => hV i (y i) (x i))

theorem tensorFactors_scalar_factors {n : ℕ} (V : Fin n → UnaryMatrix) (θ : Fin n → ℂ) :
    tensorFactors (fun i => θ i • V i) = (∏ i, θ i) • tensorFactors V := by
  ext y x
  simp only [tensorFactors,Matrix.smul_apply,smul_eq_mul]
  exact Finset.prod_mul_distrib

/-- Pinning both complete endpoints except at one site gives an actual
scalar multiple of that site's matrix factor. -/
theorem tensorFactors_endpoint_slice {n : ℕ} (V : Fin n → UnaryMatrix)
    (y x : Bits n) (i : Fin n) (b c : Bit) :
    tensorFactors V (Function.update y i b) (Function.update x i c) =
      (∏ j ∈ Finset.univ.erase i, V j (y j) (x j)) * V i b c := by
  classical
  unfold tensorFactors
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
    Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Algebraicity of the full actual tensor unitary allows all unary factors
and the global phase to be chosen algebraic. Nonzero slices and all
normalization data are constructed internally. -/
theorem algebraic_factors_of_tensor_decomposition {n : ℕ} (A : QubitMatrix n)
    (ha : ∀ y x, IsAlgebraic ℚ (A y x)) (V : Fin n → UnaryFrame)
    (c : ℂ) (hc : ‖c‖ = 1)
    (hA : A = c • tensorFactors (fun i => (V i).matrix)) :
    ∃ (W : Fin n → UnaryFrame) (d : ℂ), ‖d‖ = 1 ∧ IsAlgebraic ℚ d ∧
      (∀ i b e, IsAlgebraic ℚ ((W i).matrix b e)) ∧
      A = d • tensorFactors (fun i => (W i).matrix) := by
  classical
  have hunit : IsUnitary A := by
    rw [hA]
    exact unitary_smul_of_norm_one
      (tensorFactors_isUnitary _ (fun i => (V i).unitary)) hc
  have hne : A ≠ 0 := by
    intro hz
    have h := hunit.1
    rw [hz] at h
    simp at h
  obtain ⟨y,x,hentry⟩ : ∃ y x, A y x ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext h)
  have hprod : (∏ i, (V i).matrix (y i) (x i)) ≠ 0 := by
    have he : c * (∏ i, (V i).matrix (y i) (x i)) ≠ 0 := by
      simpa only [hA,Matrix.smul_apply,smul_eq_mul,tensorFactors] using hentry
    exact (mul_ne_zero_iff.mp he).2
  have hc0 : c ≠ 0 := by intro hz; simp [hz] at hc
  let s (i : Fin n) : ℂ := c * ∏ j ∈ Finset.univ.erase i, (V j).matrix (y j) (x j)
  let slice (i : Fin n) : UnaryMatrix :=
    fun b e => A (Function.update y i b) (Function.update x i e)
  have hs (i : Fin n) : s i ≠ 0 := by
    apply mul_ne_zero hc0
    exact Finset.prod_ne_zero_iff.mpr (fun j hj =>
      Finset.prod_ne_zero_iff.mp hprod j (Finset.mem_univ j))
  have he (i : Fin n) : slice i = s i • (V i).matrix := by
    ext b e
    change A (Function.update y i b) (Function.update x i e) = s i * (V i).matrix b e
    rw [hA]
    simp only [Matrix.smul_apply,smul_eq_mul,tensorFactors_endpoint_slice,s]
    ring
  have hex (i : Fin n) : ∃ (W : UnaryFrame) (θ : ℂ), ‖θ‖ = 1 ∧
      W.matrix = θ • (V i).matrix ∧ ∀ b e, IsAlgebraic ℚ (W.matrix b e) :=
    exists_algebraic_unitary_from_slice (V i).matrix (slice i) (V i).unitary
      (s i) (hs i) (he i) (fun b e => ha _ _)
  choose W θ hθ hW hWa using hex
  let t : ℂ := ∏ i, θ i
  have ht : ‖t‖ = 1 := by simp [t,norm_prod,hθ]
  have ht0 : t ≠ 0 := by intro hz; simp [hz] at ht
  have hT : tensorFactors (fun i => (W i).matrix) =
      t • tensorFactors (fun i => (V i).matrix) := by
    simp only [hW]
    exact tensorFactors_scalar_factors _ θ
  let d : ℂ := c / t
  have hd : ‖d‖ = 1 := by simp [d,hc,ht]
  have hdec : A = d • tensorFactors (fun i => (W i).matrix) := by
    rw [hT,smul_smul]
    dsimp [d]
    rw [div_mul_cancel₀ _ ht0]
    exact hA
  have hbase : tensorFactors (fun i => (W i).matrix) y x ≠ 0 := by
    have hh := hentry
    rw [hdec] at hh
    exact (mul_ne_zero_iff.mp hh).2
  have hdcoord : d = A y x / tensorFactors (fun i => (W i).matrix) y x := by
    apply (eq_div_iff hbase).mpr
    exact (congrArg (fun M : QubitMatrix n => M y x) hdec).symm
  refine ⟨W,d,hd,?_,hWa,hdec⟩
  rw [hdcoord,div_eq_mul_inv]
  exact (ha y x).mul (tensorFactors_algebraic _ hWa y x).inv

end
end AdditiveDichotomyRebuild.ProductPreserverAlgebraicFactors
