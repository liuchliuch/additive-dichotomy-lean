import AdditiveDichotomyRebuild.MixedWordNormBounds
import AdditiveDichotomyRebuild.PolynomialAdjointWordRepresentation
import AdditiveDichotomyRebuild.CoherentPolynomialEnergy

/-!
# The actual homogeneous kernel energy is uniformly O(1/N)

The constant depends only on the fixed polynomial, its degree, and alphabet.
The hypotheses are the original homogeneous polynomial, its actual operator
kernel on an embedded symmetric tensor, and its norm. No commutator estimate,
word presentation, sphere identity, or coefficient budget is an oracle.
-/
namespace AdditiveDichotomyRebuild.HomogeneousPolynomialEnergyBounds
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open PolynomialEnergyCommutator PolynomialAdjointWordRepresentation MixedWordNormBounds
open CoherentSphereResolution CoherentPolynomialEnergy MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 800000
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Linear combination preserves the proved degree drop, with the genuine
conjugated coefficients of the adjoint representation. -/
theorem polynomial_commutator_mem_span {κ : Type*} [Fintype κ]
    (r : ℕ) (f : MvPolynomial α ℂ) (hf : f.IsHomogeneous r)
    (c : κ → ℂ) (v : κ → Fin r → α) :
    polynomialOperator f * polynomialWordCreator c v - polynomialWordCreator c v * polynomialOperator f ∈
      mixedWordSpan (α := α) (2 * r - 2) := by
  unfold polynomialWordCreator
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro k hk
  have h := homogeneous_word_commutator_mem_span f r hf (List.ofFn (v k)) (by simp)
  simpa only [mul_smul_comm, smul_mul_assoc, smul_sub] using
    (mixedWordSpan (2 * r - 2)).smul_mem (star (c k)) h

/-- The uniform C*N^(r−1) numerator estimate follows from the actual
finite-sector commutator and Cauchy–Schwarz. -/
theorem homogeneous_kernel_numerator_bound (r : ℕ) (f : MvPolynomial α ℂ)
    (hf : f.IsHomogeneous r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → r ≤ N →
      ∀ x : symmetricSector (α := α) N,
        polynomialOperator f (sectorEmbedding N x) = 0 →
        ‖polynomialSectorCreation N r f x‖ ^ 2 ≤ C * (N : ℝ) ^ (r - 1) * ‖x‖ ^ 2 := by
  obtain ⟨v, hv, hcreation, hcomm⟩ := homogeneous_polynomial_adjoint_representation r f hf
  let A := polynomialOperator f * polynomialWordCreator (fun d : f.support => f.coeff d.val) v -
    polynomialWordCreator (fun d : f.support => f.coeff d.val) v * polynomialOperator f
  have hA : A ∈ mixedWordSpan (α := α) (2 * r - 2) :=
    polynomial_commutator_mem_span r f hf _ v
  obtain ⟨C, hC, hbound⟩ := even_span_sector_bound r A hA
  refine ⟨C, hC, ?_⟩
  intro N hN hrN x hx
  obtain ⟨n, hNn⟩ : ∃ n, N = n + r := ⟨N - r, by omega⟩
  subst N
  have hk := polynomialSector_kernel_of_product_kernel n r f x hx
  have he := polynomial_energy_eq_commutator_of_kernel n r f x hk
  rw [polynomial_energy_eq_norm_sq] at he
  have hn : ‖polynomialSectorCreation (n + r) r f x‖ ^ 2 =
      ‖⟪x, polynomialSectorCommutator n r f x⟫_ℂ‖ := by
    rw [← he, norm_pow, Complex.norm_real, norm_norm]
  have hb : ‖polynomialSectorCommutator n r f x‖ ≤ C * (n + r : ℕ) ^ (r - 1) * ‖x‖ := by
    rw [hcomm n x]
    exact hbound (n + r) hN x
  calc
    _ = ‖⟪x, polynomialSectorCommutator n r f x⟫_ℂ‖ := hn
    _ ≤ ‖x‖ * ‖polynomialSectorCommutator n r f x‖ := norm_inner_le_norm (𝕜 := ℂ) (E := symmetricSector (α := α) (n + r)) _ _
    _ ≤ ‖x‖ * (C * (n + r : ℕ) ^ (r - 1) * ‖x‖) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring

/-- Elementary lower bound for the actual rising factorial. -/
theorem power_le_rising_denominator (N D r : ℕ) :
    (N : ℝ) ^ r ≤ ((N + D).ascFactorial r : ℝ) := by
  exact_mod_cast (Nat.pow_le_pow_left (show N ≤ N + D by omega) r).trans
    (Nat.pow_succ_le_ascFactorial (N + D) r)

/-- The degree drop cancels all but one power of N in the actual denominator. -/
theorem degree_drop_div_rising_le (N D r : ℕ) (hN : 1 ≤ N) (hr : 1 ≤ r) :
    (N : ℝ) ^ (r - 1) / ((N + D).ascFactorial r : ℝ) ≤ 1 / N := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpow : (0 : ℝ) < (N : ℝ) ^ r := pow_pos hNp _
  have hden := power_le_rising_denominator N D r
  calc
    _ ≤ (N : ℝ) ^ (r - 1) / (N : ℝ) ^ r :=
      div_le_div_of_nonneg_left (by positivity) hpow hden
    _ = 1 / N := by
      have hp : (N : ℝ) ^ r = (N : ℝ) ^ (r - 1) * N := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      rw [hp]
      field_simp

variable [Nonempty α]

/-- Quantitative source `analytic:energy`, uniform in the original width N.
The original polynomial annihilation condition is the only operator premise. -/
theorem homogeneous_kernel_energy_le_inv (r : ℕ) (hr : 1 ≤ r)
    (f : MvPolynomial α ℂ) (hf : f.IsHomogeneous r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → r ≤ N →
      ∀ x : symmetricSector (α := α) N,
        polynomialOperator f (sectorEmbedding N x) = 0 →
        (∫ z : ComplexSphere α, ‖MvPolynomial.eval z.val f‖ ^ 2 ∂coherentMeasure N x.val) ≤
          (C / (N : ℝ)) * ‖x‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := homogeneous_kernel_numerator_bound r f hf
  refine ⟨C, hC, ?_⟩
  intro N hN hrN x hx
  rw [integral_polynomial_energy N r f hf x]
  calc
    _ ≤ (C * (N : ℝ) ^ (r - 1) * ‖x‖ ^ 2) / ((N + Fintype.card α).ascFactorial r : ℝ) :=
      div_le_div_of_nonneg_right (hbound N hN hrN x hx) (energyDenominator_pos N r).le
    _ = C * ((N : ℝ) ^ (r - 1) / ((N + Fintype.card α).ascFactorial r : ℝ)) * ‖x‖ ^ 2 := by ring
    _ ≤ C * (1 / N) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (degree_drop_div_rising_le N (Fintype.card α) r hN hr) hC)
        (sq_nonneg _)
    _ = _ := by ring

/-- A homogeneous constant with an actual nonzero kernel vector is zero. -/
theorem zero_degree_polynomial_eq_zero_of_unit_kernel
    (f : MvPolynomial α ℂ) (hf : f.IsHomogeneous 0)
    (N : ℕ) (x : symmetricSector (α := α) N) (hxnorm : ‖x‖ = 1)
    (hx : polynomialOperator f (sectorEmbedding N x) = 0) : f = 0 := by
  have hc : f = MvPolynomial.C (f.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hf.totalDegree_le)
  have hk := congrFun hx N
  rw [hc, polynomialOperator_C] at hk
  change f.coeff 0 • sectorEmbedding N x N = 0 at hk
  rw [sectorEmbedding_same] at hk
  have hx0 : x ≠ 0 := by intro h; simp [h] at hxnorm
  have hz : f.coeff 0 = 0 := (smul_eq_zero.mp hk).resolve_right hx0
  rw [hc, hz, map_zero]

/-- A width-uniform bound with the parent localization interface C/(N+1).
It includes the degree-zero endpoint and uses the original actual kernel. -/
theorem homogeneous_unit_kernel_energy_bound (r : ℕ) (f : MvPolynomial α ℂ)
    (hf : f.IsHomogeneous r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, max 1 r ≤ N →
      ∀ x : symmetricSector (α := α) N, ‖x‖ = 1 →
        polynomialOperator f (sectorEmbedding N x) = 0 →
        (∫ z : ComplexSphere α, ‖MvPolynomial.eval z.val f‖ ^ 2 ∂coherentMeasure N x.val) ≤
          C / (N + 1 : ℝ) := by
  by_cases hr : r = 0
  · subst r
    refine ⟨0, le_rfl, ?_⟩
    intro N hN x hxnorm hx
    have hf0 := zero_degree_polynomial_eq_zero_of_unit_kernel f hf N x hxnorm hx
    simp [hf0]
  · obtain ⟨C, hC, hbound⟩ := homogeneous_kernel_energy_le_inv r (by omega) f hf
    refine ⟨2 * C, by positivity, ?_⟩
    intro N hN x hxnorm hx
    have hN1 : 1 ≤ N := (le_max_left 1 r).trans hN
    have hrN : r ≤ N := (le_max_right 1 r).trans hN
    have h := hbound N hN1 hrN x hx
    rw [hxnorm, one_pow, mul_one] at h
    apply h.trans
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    apply (div_le_div_iff₀ hNp (by positivity : (0 : ℝ) < N + 1)).mpr
    nlinarith

/-- The coherent energy tends to zero along any sequence of widths tending
to infinity. Unit kernel vectors are required only at those widths. -/
theorem homogeneous_unit_kernel_energy_tendsto_zero
    (r : ℕ) (f : MvPolynomial α ℂ) (hf : f.IsHomogeneous r)
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (x : ∀ k, symmetricSector (α := α) (w k))
    (hxnorm : ∀ k, ‖x k‖ = 1)
    (hx : ∀ k, polynomialOperator f (sectorEmbedding (w k) (x k)) = 0) :
    Tendsto (fun k => ∫ z : ComplexSphere α,
      ‖MvPolynomial.eval z.val f‖ ^ 2 ∂coherentMeasure (w k) (x k).val) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := homogeneous_unit_kernel_energy_bound r f hf
  apply squeeze_zero'
  · exact Eventually.of_forall (fun k => integral_nonneg (fun z => sq_nonneg _))
  · filter_upwards [hw.eventually (eventually_ge_atTop (max 1 r))] with k hk
    exact hbound (w k) hk (x k) (hxnorm k) (hx k)
  · apply tendsto_const_nhds.div_atTop
    exact Filter.tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hw)

end
end AdditiveDichotomyRebuild.HomogeneousPolynomialEnergyBounds
