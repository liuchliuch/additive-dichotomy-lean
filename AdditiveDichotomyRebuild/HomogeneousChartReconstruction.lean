import AdditiveDichotomyRebuild.PolynomialJacobianNormalForm
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Actual dehomogenization and common-degree reconstruction in the vacuum chart. -/
namespace AdditiveDichotomyRebuild.HomogeneousChartReconstruction
open scoped BigOperators
noncomputable section
variable {β : Type*} [Fintype β] [DecidableEq β]

/-- Set the vacuum coordinate to one, keeping all transverse variables. -/
def chartRestriction : MvPolynomial (Option β) ℂ →ₐ[ℂ] MvPolynomial β ℂ :=
  ((Polynomial.aeval (1 : MvPolynomial β ℂ)).restrictScalars ℂ).comp
    (MvPolynomial.optionEquivLeft ℂ β).toAlgHom

theorem chartRestriction_apply (F : MvPolynomial (Option β) ℂ) :
    chartRestriction F = Polynomial.eval 1 (MvPolynomial.optionEquivLeft ℂ β F) := by
  simp [chartRestriction, Polynomial.coe_aeval_eq_eval]

@[simp] theorem chartRestriction_X_none :
    chartRestriction (β := β) (MvPolynomial.X none) = 1 := by
  simp [chartRestriction_apply]

@[simp] theorem chartRestriction_X_some (j : β) :
    chartRestriction (MvPolynomial.X (some j)) = MvPolynomial.X j := by
  simp [chartRestriction_apply]

theorem optionEquivLeft_rename_some (p : MvPolynomial β ℂ) :
    MvPolynomial.optionEquivLeft ℂ β (MvPolynomial.rename some p) = Polynomial.C p := by
  have h : (MvPolynomial.optionEquivLeft ℂ β).toAlgHom.comp (MvPolynomial.rename some) =
      (Polynomial.CAlgHom : MvPolynomial β ℂ →ₐ[ℂ] Polynomial (MvPolynomial β ℂ)) := by
    ext j
    simp
  exact AlgHom.congr_fun h p

theorem vacuumPolynomial_natDegree_le (R : ℕ) (F : MvPolynomial (Option β) ℂ)
    (hF : F.IsHomogeneous R) : (MvPolynomial.optionEquivLeft ℂ β F).natDegree ≤ R := by
  rw [MvPolynomial.natDegree_optionEquivLeft]
  exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hF.totalDegree_le

theorem chartRestriction_eq_sum_coeff (R : ℕ) (F : MvPolynomial (Option β) ℂ)
    (hF : F.IsHomogeneous R) : chartRestriction F =
      ∑ i ∈ Finset.range (R + 1), (MvPolynomial.optionEquivLeft ℂ β F).coeff i := by
  rw [chartRestriction_apply, Polynomial.eval_eq_sum_range'
    (show (MvPolynomial.optionEquivLeft ℂ β F).natDegree < R + 1 from
      Nat.lt_succ_of_le (vacuumPolynomial_natDegree_le R F hF))]
  simp

/-- Each chart homogeneous component is the complementary vacuum coefficient. -/
theorem chart_homogeneousComponent (R s : ℕ) (hs : s ≤ R)
    (F : MvPolynomial (Option β) ℂ) (hF : F.IsHomogeneous R) :
    MvPolynomial.homogeneousComponent s (chartRestriction F) =
      (MvPolynomial.optionEquivLeft ℂ β F).coeff (R - s) := by
  rw [chartRestriction_eq_sum_coeff R F hF, map_sum]
  have hcoeff (i : ℕ) (hi : i ≤ R) :
      ((MvPolynomial.optionEquivLeft ℂ β F).coeff i).IsHomogeneous (R - i) := by
    apply MvPolynomial.IsHomogeneous.coeff_isHomogeneous_of_optionEquivLeft_symm
      (p := MvPolynomial.optionEquivLeft ℂ β F)
      (by simpa using hF) i (R - i)
    omega
  rw [Finset.sum_eq_single (R - s)]
  · rw [MvPolynomial.homogeneousComponent_of_mem (hcoeff (R - s) (by omega))]
    simp [show R - (R - s) = s by omega]
  · intro i hi hine
    rw [MvPolynomial.homogeneousComponent_of_mem (hcoeff i (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)))]
    have he : s ≠ R - i := by have := Finset.mem_range.mp hi; omega
    simp [he]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

/-- Homogenization of the actual chart restriction reconstructs the original
homogeneous polynomial, with all vacuum powers and degrees verified. -/
theorem reconstruct_from_chart (R : ℕ) (F : MvPolynomial (Option β) ℂ)
    (hF : F.IsHomogeneous R) :
    (∑ s ∈ Finset.range (R + 1), MvPolynomial.X none ^ (R - s) *
      MvPolynomial.rename some (MvPolynomial.homogeneousComponent s (chartRestriction F))) = F := by
  apply (MvPolynomial.optionEquivLeft ℂ β).injective
  simp only [map_sum, map_mul, map_pow, MvPolynomial.optionEquivLeft_X_none,
    optionEquivLeft_rename_some]
  calc
    _ = ∑ s ∈ Finset.range (R + 1), Polynomial.X ^ (R - s) *
        Polynomial.C ((MvPolynomial.optionEquivLeft ℂ β F).coeff (R - s)) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [chart_homogeneousComponent R s (by have := Finset.mem_range.mp hs; omega) F hF]
    _ = ∑ i ∈ Finset.range (R + 1), Polynomial.X ^ i *
        Polynomial.C ((MvPolynomial.optionEquivLeft ℂ β F).coeff i) := by
      simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect
        (fun i => Polynomial.X ^ i * Polynomial.C ((MvPolynomial.optionEquivLeft ℂ β F).coeff i)) (R + 1)
    _ = _ := by
      symm
      simpa only [mul_comm] using (MvPolynomial.optionEquivLeft ℂ β F).as_sum_range_C_mul_X_pow'
        (show (MvPolynomial.optionEquivLeft ℂ β F).natDegree < R + 1 from
          Nat.lt_succ_of_le (vacuumPolynomial_natDegree_le R F hF))

/-- A polynomial with normalized linear Taylor coefficients has exactly X_j
as its degree-one homogeneous component. -/
theorem homogeneousComponent_one_eq_X (p : MvPolynomial β ℂ) (j : β)
    (hlinear : ∀ i, p.coeff (Finsupp.single i 1) = if j = i then 1 else 0) :
    MvPolynomial.homogeneousComponent 1 p = MvPolynomial.X j := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hd : d.degree = 1
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp hd
    simp [hlinear, MvPolynomial.coeff_single_X]
  · have hx := (MvPolynomial.isHomogeneous_X ℂ j).coeff_eq_zero hd
    simp [hd, hx]

/-- Common-degree homogeneous constraints obtain a literal vacuum-leading
normal form from the actual affine Jacobian, rather than an assumed expansion. -/
theorem exists_homogeneous_normal_form {ν : Type*} [Fintype ν] [DecidableEq ν]
    (r : ℕ) (F : ν → MvPolynomial (Option β) ℂ)
    (hF : ∀ k, (F k).IsHomogeneous (r + 1))
    (hzero : ∀ k, MvPolynomial.eval (fun _ => 0) (chartRestriction (F k)) = 0)
    (hinj : Function.Injective (PolynomialJacobianNormalForm.jacobianAtZero
      (fun k => chartRestriction (F k)))) :
    ∃ c : β → ν → ℂ, ∀ j : β,
      let G := ∑ k, c j k • F k
      G.IsHomogeneous (r + 1) ∧
      G = MvPolynomial.X none ^ r * MvPolynomial.X (some j) +
        ∑ u ∈ Finset.range r, MvPolynomial.X none ^ (r + 1 - (u + 2)) *
          MvPolynomial.rename some (MvPolynomial.homogeneousComponent (u + 2) (chartRestriction G)) := by
  obtain ⟨c, hc⟩ := PolynomialJacobianNormalForm.exists_normalized_linear_combinations
    (fun k => chartRestriction (F k)) hzero hinj
  refine ⟨c, ?_⟩
  intro j
  dsimp only
  have hG : (∑ k, c j k • F k).IsHomogeneous (r + 1) := by
    apply MvPolynomial.IsHomogeneous.sum
    intro k hk
    exact (MvPolynomial.homogeneousSubmodule (Option β) ℂ (r + 1)).smul_mem (c j k) (hF k)
  refine ⟨hG, ?_⟩
  obtain ⟨hz, hl⟩ := hc j
  have hchart : chartRestriction (∑ k, c j k • F k) = ∑ k, c j k • chartRestriction (F k) := by simp
  have h0 : MvPolynomial.homogeneousComponent 0 (chartRestriction (∑ k, c j k • F k)) = 0 := by
    rw [MvPolynomial.homogeneousComponent_zero, hchart, hz]
    simp
  have h1 : MvPolynomial.homogeneousComponent 1 (chartRestriction (∑ k, c j k • F k)) = MvPolynomial.X j := by
    rw [hchart]
    exact homogeneousComponent_one_eq_X _ j hl
  have hr := reconstruct_from_chart (r + 1) (∑ k, c j k • F k) hG
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hr
  simp only [Nat.zero_add, zero_add, Nat.sub_zero, Nat.add_sub_cancel,
    h0, h1, map_zero, mul_zero, add_zero, MvPolynomial.rename_X] at hr
  simpa only [Nat.add_assoc] using hr.symm.trans (add_comm _ _)

def vacuumPoint : Option β → ℂ := fun o => o.elim 1 (fun _ => 0)

theorem chart_eval_zero (F : MvPolynomial (Option β) ℂ) :
    MvPolynomial.eval (fun _ => 0) (chartRestriction F) = MvPolynomial.eval vacuumPoint F := by
  have he : (MvPolynomial.aeval (R := ℂ) (fun _ : β => (0 : ℂ))).comp chartRestriction =
      MvPolynomial.aeval (R := ℂ) (vacuumPoint (β := β)) := by
    ext o
    cases o <;> simp [vacuumPoint]
  exact AlgHom.congr_fun he F

theorem optionDegree_split (d : Option β →₀ ℕ) :
    d.degree = d none + d.some.degree := by
  simp only [Finsupp.degree_eq_sum, Fintype.sum_option, Finsupp.some_apply]

/-- On fixed total degree, dehomogenization retains every original
coefficient with its uniquely determined vacuum exponent. -/
theorem homogeneous_coeff_from_chart (R : ℕ) (F : MvPolynomial (Option β) ℂ)
    (hF : F.IsHomogeneous R) (d : Option β →₀ ℕ) (hd : d.degree = R) :
    F.coeff d = (chartRestriction F).coeff d.some := by
  have hsplit := optionDegree_split d
  have hs : d.some.degree ≤ R := by omega
  have hi : R - d.some.degree = d none := by omega
  have he := congrArg (fun p : MvPolynomial β ℂ => p.coeff d.some)
    (chart_homogeneousComponent R d.some.degree hs F hF)
  rw [hi, MvPolynomial.optionEquivLeft_coeff_some_coeff_none] at he
  simp only [MvPolynomial.coeff_homogeneousComponent, ite_true] at he
  exact he.symm

/-- Fixed linear combinations of the original homogeneous polynomials have
only genuinely high-transverse monomials after their normalized leading term
is removed. Both the homogeneity and support conclusion are derived. -/
theorem exists_normalized_remainders {ν : Type*} [Fintype ν] [DecidableEq ν]
    (r : ℕ) (F : ν → MvPolynomial (Option β) ℂ)
    (hF : ∀ k, (F k).IsHomogeneous (r + 1))
    (hzero : ∀ k, MvPolynomial.eval vacuumPoint (F k) = 0)
    (hinj : Function.Injective (PolynomialJacobianNormalForm.jacobianAtZero
      (fun k => chartRestriction (F k)))) :
    ∃ (c : β → ν → ℂ) (H : β → MvPolynomial (Option β) ℂ), ∀ j,
      (∑ k, c j k • F k) = MvPolynomial.X none ^ r * MvPolynomial.X (some j) + H j ∧
      (H j).IsHomogeneous (r + 1) ∧
      ∀ d, d ∈ (H j).support → 2 ≤ (r + 1) - d none := by
  obtain ⟨c, hc⟩ := PolynomialJacobianNormalForm.exists_normalized_linear_combinations
    (fun k => chartRestriction (F k)) (by intro k; rw [chart_eval_zero]; exact hzero k) hinj
  let G : β → MvPolynomial (Option β) ℂ := fun j => ∑ k, c j k • F k
  let H : β → MvPolynomial (Option β) ℂ := fun j => G j - MvPolynomial.X none ^ r * MvPolynomial.X (some j)
  refine ⟨c, H, ?_⟩
  intro j
  have hG : (G j).IsHomogeneous (r + 1) := by
    apply MvPolynomial.IsHomogeneous.sum
    intro k hk
    exact (MvPolynomial.homogeneousSubmodule (Option β) ℂ (r + 1)).smul_mem (c j k) (hF k)
  have hlead : (MvPolynomial.X none ^ r * MvPolynomial.X (some j) : MvPolynomial (Option β) ℂ).IsHomogeneous (r + 1) :=
    (MvPolynomial.isHomogeneous_X_pow none r).mul (MvPolynomial.isHomogeneous_X ℂ (some j))
  have hH : (H j).IsHomogeneous (r + 1) := hG.sub hlead
  have hchart : chartRestriction (H j) =
      (∑ k, c j k • chartRestriction (F k)) - MvPolynomial.X j := by simp [H, G]
  obtain ⟨hz, hl⟩ := hc j
  have hzH : (chartRestriction (H j)).coeff 0 = 0 := by
    rw [hchart, MvPolynomial.coeff_sub, hz]
    simp
  have hlH : ∀ i, (chartRestriction (H j)).coeff (Finsupp.single i 1) = 0 := by
    intro i
    rw [hchart, MvPolynomial.coeff_sub, hl i]
    simp [MvPolynomial.coeff_single_X]
  refine ⟨by dsimp [H, G]; ring, hH, ?_⟩
  intro d hd
  have hdR : d.degree = r + 1 := (hH.degree_eq_sum_deg_support hd).symm
  have he := homogeneous_coeff_from_chart (r + 1) (H j) hH d hdR
  have hsplit := optionDegree_split d
  by_contra hh
  have hsmall : d.some.degree < 2 := by omega
  have hcoeff := PolynomialJacobianNormalForm.coeff_low_degree_eq_zero
    (chartRestriction (H j)) hzH hlH d.some hsmall
  rw [← he] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hd) hcoeff

end
end AdditiveDichotomyRebuild.HomogeneousChartReconstruction
