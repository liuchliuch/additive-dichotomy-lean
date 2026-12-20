import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Taylor linear combinations from an injective polynomial Jacobian

This is an algebraic affine-chart step in `analytic:localization`.
The input consists of actual multivariate polynomials vanishing at zero.
The Jacobian is built from their partial derivatives, not supplied as an
unrelated matrix. Injectivity produces fixed linear combinations with
linear term exactly X_j and with no constant or linear remainder.
Homogenization and transport to the bosonic operators are separate bridges.
-/
namespace AdditiveDichotomyRebuild.PolynomialJacobianNormalForm
open scoped BigOperators
noncomputable section
variable {β ν : Type*} [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν]

/-- The Jacobian of actual affine-chart polynomials at the zero vector. -/
def jacobianAtZero (p : ν → MvPolynomial β ℂ) : (β → ℂ) →ₗ[ℂ] (ν → ℂ) where
  toFun v k := ∑ j, v j * MvPolynomial.eval (fun _ => 0) (MvPolynomial.pderiv j (p k))
  map_add' v w := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by ext k; simp [Finset.mul_sum, mul_assoc]

/-- Derivative coefficients are exactly the Taylor linear coefficients. -/
theorem derivative_at_zero (p : MvPolynomial β ℂ) (j : β) :
    MvPolynomial.eval (fun _ => 0) (MvPolynomial.pderiv j p) =
      p.coeff (Finsupp.single j 1) := by
  rw [MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
  simp

@[simp] theorem jacobianAtZero_apply (p : ν → MvPolynomial β ℂ) (v : β → ℂ) (k : ν) :
    jacobianAtZero p v k = ∑ j, v j * (p k).coeff (Finsupp.single j 1) := by
  simp only [jacobianAtZero, LinearMap.coe_mk, AddHom.coe_mk, derivative_at_zero]

/-- Coefficients of a linear map in the canonical finite coordinate basis. -/
theorem linearMap_coordinate_sum (T : (ν → ℂ) →ₗ[ℂ] (β → ℂ)) (v : ν → ℂ) (j : β) :
    T v j = ∑ k, v k * T (Pi.single k 1) j := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [map_sum, map_smul]

/-- Injectivity of the genuine polynomial Jacobian supplies a fixed left
inverse coefficient matrix, hence the required polynomial combinations. -/
theorem exists_normalized_linear_combinations (p : ν → MvPolynomial β ℂ)
    (hzero : ∀ k, MvPolynomial.eval (fun _ => 0) (p k) = 0)
    (hinj : Function.Injective (jacobianAtZero p)) :
    ∃ c : β → ν → ℂ, ∀ j : β,
      let g : MvPolynomial β ℂ := ∑ k, c j k • p k
      g.coeff 0 = 0 ∧ ∀ i : β, g.coeff (Finsupp.single i 1) = if j = i then 1 else 0 := by
  obtain ⟨T, hT⟩ := (jacobianAtZero p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨fun j k => T (Pi.single k 1) j, ?_⟩
  intro j
  dsimp only
  constructor
  · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have h := hzero k
    rw [MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq] at h
    rw [h, mul_zero]
  · intro i
    have ht := congrArg (fun v : β → ℂ => v j)
      (LinearMap.congr_fun hT (Pi.single i 1))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at ht
    rw [linearMap_coordinate_sum] at ht
    have hj : ∀ k, jacobianAtZero p (Pi.single i 1) k = (p k).coeff (Finsupp.single i 1) := by
      intro k
      simp [Pi.single_apply]
    simp only [hj] at ht
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, Pi.single_apply,
      mul_comm, eq_comm] using ht

/-- The normalized polynomials have an actual remainder with no Taylor
terms of orders zero or one. The equality is literal in MvPolynomial. -/
theorem exists_taylor_linear_normal_form (p : ν → MvPolynomial β ℂ)
    (hzero : ∀ k, MvPolynomial.eval (fun _ => 0) (p k) = 0)
    (hinj : Function.Injective (jacobianAtZero p)) :
    ∃ (c : β → ν → ℂ) (r : β → MvPolynomial β ℂ), ∀ j,
      (∑ k, c j k • p k) = MvPolynomial.X j + r j ∧
      (r j).coeff 0 = 0 ∧ ∀ i, (r j).coeff (Finsupp.single i 1) = 0 := by
  obtain ⟨c, hc⟩ := exists_normalized_linear_combinations p hzero hinj
  refine ⟨c, fun j => (∑ k, c j k • p k) - MvPolynomial.X j, ?_⟩
  intro j
  obtain ⟨hz, hl⟩ := hc j
  refine ⟨by simp, ?_, ?_⟩
  · change ((∑ k, c j k • p k) - MvPolynomial.X j).coeff 0 = 0
    rw [MvPolynomial.coeff_sub, hz]
    simp
  · intro i
    change ((∑ k, c j k • p k) - MvPolynomial.X j).coeff (Finsupp.single i 1) = 0
    rw [MvPolynomial.coeff_sub, hl i]
    simp [MvPolynomial.coeff_single_X, eq_comm]

/-- No constant or linear coefficient means every coefficient of total
exponent degree below two vanishes, not merely selected coordinate values. -/
theorem coeff_low_degree_eq_zero (p : MvPolynomial β ℂ)
    (hzero : p.coeff 0 = 0) (hlinear : ∀ i, p.coeff (Finsupp.single i 1) = 0)
    (d : β →₀ ℕ) (hd : d.degree < 2) : p.coeff d = 0 := by
  have hh : d.degree = 0 ∨ d.degree = 1 := by omega
  rcases hh with hz | ho
  · have he := (Finsupp.degree_eq_zero_iff d).mp hz
    simpa [he] using hzero
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp ho
    exact hlinear i

/-- The actual remainder decomposes into its homogeneous terms of degrees
at least two. No Taylor expansion or homogeneous-block oracle is assumed. -/
theorem polynomial_eq_sum_high_components (p : MvPolynomial β ℂ)
    (hzero : p.coeff 0 = 0) (hlinear : ∀ i, p.coeff (Finsupp.single i 1) = 0) :
    (∑ s ∈ (Finset.range (p.totalDegree + 1)).filter (fun s => 2 ≤ s),
      MvPolynomial.homogeneousComponent s p) = p := by
  calc
    _ = ∑ s ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent s p := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro s hs hnot
      have hs2 : s < 2 := by simpa only [Finset.mem_filter, hs, true_and, not_le] using hnot
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hd : d.degree = s
      · simp [hd, coeff_low_degree_eq_zero p hzero hlinear d (by omega)]
      · simp [hd]
    _ = p := MvPolynomial.sum_homogeneousComponent p

/-- Jacobian injectivity yields actual fixed polynomial combinations whose
Taylor form is X_j plus a finite sum of homogeneous transverse terms s≥2. -/
theorem exists_homogeneous_taylor_normal_form (p : ν → MvPolynomial β ℂ)
    (hzero : ∀ k, MvPolynomial.eval (fun _ => 0) (p k) = 0)
    (hinj : Function.Injective (jacobianAtZero p)) :
    ∃ (c : β → ν → ℂ) (r : β → MvPolynomial β ℂ), ∀ j,
      (∑ k, c j k • p k) = MvPolynomial.X j +
        ∑ s ∈ (Finset.range ((r j).totalDegree + 1)).filter (fun s => 2 ≤ s),
          MvPolynomial.homogeneousComponent s (r j) := by
  obtain ⟨c, r, h⟩ := exists_taylor_linear_normal_form p hzero hinj
  refine ⟨c, r, ?_⟩
  intro j
  obtain ⟨he, hz, hl⟩ := h j
  rw [polynomial_eq_sum_high_components (r j) hz hl]
  exact he

end
end AdditiveDichotomyRebuild.PolynomialJacobianNormalForm
