import AdditiveDichotomyRebuild.HomogeneousChartReconstruction
import AdditiveDichotomyRebuild.HomogeneousWordPresentation
import AdditiveDichotomyRebuild.PolynomialExcitationBudget

/-!
# Uniform fixed-cap decay from original polynomial annihilation and Jacobian

The normalized kernels and coefficient budget are derived inside the proof.
The fixed vacuum is the coordinate `none`; all polynomial data and the cap
fraction are independent of tensor width.
-/
namespace AdditiveDichotomyRebuild.OriginalPolynomialExcitationDecay
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialExcitationBudget
open PolynomialAnnihilationBridge HomogeneousChartReconstruction HomogeneousWordPresentation
open scoped BigOperators
noncomputable section
variable {β ν : Type*} [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν]

/-- From original common-degree constraints and their genuine chart Jacobian
to a uniform contracting recurrence, with no normalized-kernel or row-budget
hypothesis left in the conclusion. -/
theorem original_constraints_uniform_stepBound
    (r : ℕ) (F : ν → MvPolynomial (Option β) ℂ)
    (hF : ∀ k, (F k).IsHomogeneous (r + 1))
    (hzero : ∀ k, MvPolynomial.eval vacuumPoint (F k) = 0)
    (hinj : Function.Injective (PolynomialJacobianNormalForm.jacobianAtZero
      (fun k => chartRestriction (F k)))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ n : ℕ, 4 * (r + 1) ≤ n + r + 1 →
      ∀ x : symmetricSector (α := Option β) (n + r + 1),
        (∀ k, polynomialOperator (F k) (sectorEmbedding (n + r + 1) x) = 0) →
        StepBound (sectorAmplitude (excitationNumber none) x.val)
          ⌊δ * (n + r + 1 : ℕ)⌋₊ r (1 / 2) := by
  obtain ⟨c, H, hH⟩ := exists_normalized_remainders r F hF hzero hinj
  obtain ⟨S, v, hv, hp⟩ := family_word_presentation (r + 1) (none : Option β) H
    (fun j => (hH j).2.1) (fun j => (hH j).2.2)
  let C : Option β → S → ℂ := fun j d => j.elim 0 (fun i => (H i).coeff d.val)
  let V : Option β → S → Fin (r + 1) → Option β := fun _ => v
  refine ⟨cutoffFraction r none C, cutoffFraction_pos r none C,
    (cutoffFraction_le_quarter r none C).trans (by norm_num), ?_⟩
  intro n hn x hx
  apply uniform_half_stepBound n r none C V (by intro j hj k; exact hv k) hn x.val x.property
  intro j hj
  cases j with
  | none => exact (hj rfl).elim
  | some j =>
      have hk := polynomialOperator_linearCombination_zero F (c j)
        (sectorEmbedding (n + r + 1) x) hx
      rw [(hH j).1, ← hp j] at hk
      have he := congrArg (fun y : SectorProduct (Option β) => (y n).val) hk
      rw [polynomialOperator_normal_form_component] at he
      simpa [C, V] using he

/-- Exponential coherent-overlap decay near the coordinate projective zero
from the original common-degree polynomial kernels and Jacobian alone. -/
theorem original_constraints_uniform_coherent_decay
    (r : ℕ) (hr : 0 < r) (F : ν → MvPolynomial (Option β) ℂ)
    (hF : ∀ k, (F k).IsHomogeneous (r + 1))
    (hzero : ∀ k, MvPolynomial.eval vacuumPoint (F k) = 0)
    (hinj : Function.Injective (PolynomialJacobianNormalForm.jacobianAtZero
      (fun k => chartRestriction (F k)))) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (x : symmetricSector (α := Option β) (n + r + 1))
        (z : EuclideanSpace ℂ (Option β)),
        ‖x.val‖ = 1 → ‖z‖ = 1 →
        (∀ k, polynomialOperator (F k) (sectorEmbedding (n + r + 1) x) = 0) →
        inner ℂ (EuclideanSpace.single (fun _ : Fin (n + r + 1) => none) 1) x.val = 0 →
        transverseMass none z ≤ δ / 8 →
        ‖inner ℂ (coherentTensor (n + r + 1) z) x.val‖ ^ 2 ≤
          Real.exp (-c * (n + r + 1 : ℕ)) := by
  obtain ⟨δ, hδ, hδ1, hstep⟩ := original_constraints_uniform_stepBound r F hF hzero hinj
  obtain ⟨c, hc, hev⟩ := coherent_overlap_eventually_exp r (none : Option β) δ (1 / 2)
    hr hδ hδ1 (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  refine ⟨δ, c, hδ, hδ1, hc, max K (4 * (r + 1)), ?_⟩
  intro n hn x z hx hz hker horth hcap
  apply hK (n + r + 1) (by omega) x.val z hx hz
    (sectorAmplitude_zero_of_vacuum_orthogonal none x.val horth)
    (hstep n (by omega) x hker) hcap

/-- Padding multiplies actual original constraints by a vacuum power. -/
def paddedConstraint (R d : ℕ) (F : MvPolynomial (Option β) ℂ) : MvPolynomial (Option β) ℂ :=
  MvPolynomial.X none ^ (R - d) * F

theorem paddedConstraint_homogeneous (R d : ℕ) (hd : d ≤ R)
    (F : MvPolynomial (Option β) ℂ) (hF : F.IsHomogeneous d) :
    (paddedConstraint R d F).IsHomogeneous R := by
  simpa only [paddedConstraint, Nat.sub_add_cancel hd] using (MvPolynomial.isHomogeneous_X_pow (none : Option β) (R - d)).mul hF

@[simp] theorem chartRestriction_paddedConstraint (R d : ℕ) (F : MvPolynomial (Option β) ℂ) :
    chartRestriction (paddedConstraint R d F) = chartRestriction F := by
  simp [paddedConstraint]

theorem paddedConstraint_zero (R d : ℕ) (F : MvPolynomial (Option β) ℂ)
    (hF : MvPolynomial.eval vacuumPoint F = 0) :
    MvPolynomial.eval vacuumPoint (paddedConstraint R d F) = 0 := by
  simp [paddedConstraint, map_mul, hF]

theorem paddedConstraint_kernel (R d : ℕ) (F : MvPolynomial (Option β) ℂ)
    (x : SectorProduct (Option β)) (hF : polynomialOperator F x = 0) :
    polynomialOperator (paddedConstraint R d F) x = 0 :=
  polynomialOperator_mul_zero F (MvPolynomial.X none ^ (R - d)) x hF

/-- Different original degrees cause no extra hypothesis. A common degree
and all normalized operator data are constructed from the original family.
The result's δ, c and width threshold are chosen before all input vectors. -/
theorem homogeneous_constraints_uniform_coherent_decay
    (d : ν → ℕ) (F : ν → MvPolynomial (Option β) ℂ)
    (hF : ∀ k, (F k).IsHomogeneous (d k))
    (hzero : ∀ k, MvPolynomial.eval vacuumPoint (F k) = 0)
    (hinj : Function.Injective (PolynomialJacobianNormalForm.jacobianAtZero
      (fun k => chartRestriction (F k)))) :
    ∃ (r : ℕ) (δ c : ℝ), 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (x : symmetricSector (α := Option β) (n + r + 1))
        (z : EuclideanSpace ℂ (Option β)),
        ‖x.val‖ = 1 → ‖z‖ = 1 →
        (∀ k, polynomialOperator (F k) (sectorEmbedding (n + r + 1) x) = 0) →
        inner ℂ (EuclideanSpace.single (fun _ : Fin (n + r + 1) => none) 1) x.val = 0 →
        transverseMass none z ≤ δ / 8 →
        ‖inner ℂ (coherentTensor (n + r + 1) z) x.val‖ ^ 2 ≤
          Real.exp (-c * (n + r + 1 : ℕ)) := by
  let r := Finset.univ.sup d + 1
  have hr : 0 < r := by dsimp [r]; omega
  let P : ν → MvPolynomial (Option β) ℂ := fun k => paddedConstraint (r + 1) (d k) (F k)
  have hd (k : ν) : d k ≤ r + 1 := by
    have h := Finset.le_sup (s := Finset.univ) (f := d) (Finset.mem_univ k)
    dsimp [r]
    omega
  have hP : ∀ k, (P k).IsHomogeneous (r + 1) := fun k => paddedConstraint_homogeneous _ _ (hd k) _ (hF k)
  have hP0 : ∀ k, MvPolynomial.eval vacuumPoint (P k) = 0 := fun k => paddedConstraint_zero _ _ _ (hzero k)
  have hPJ : Function.Injective (PolynomialJacobianNormalForm.jacobianAtZero
      (fun k => chartRestriction (P k))) := by simpa [P] using hinj
  obtain ⟨δ, c, hδ, hδ1, hc, n₀, hdecay⟩ := original_constraints_uniform_coherent_decay r hr P hP hP0 hPJ
  refine ⟨r, δ, c, hr, hδ, hδ1, hc, n₀, ?_⟩
  intro n hn x z hx hz hker horth hcap
  exact hdecay n hn x z hx hz (fun k => paddedConstraint_kernel _ _ _ _ (hker k)) horth hcap

/-- Final unshifted-width form: a fixed cap and exponential rate work for
every sufficiently large width and every unit vector satisfying the original
homogeneous polynomial constraints and vacuum orthogonality. -/
theorem homogeneous_constraints_fixed_cap_decay
    (d : ν → ℕ) (F : ν → MvPolynomial (Option β) ℂ)
    (hF : ∀ k, (F k).IsHomogeneous (d k))
    (hzero : ∀ k, MvPolynomial.eval vacuumPoint (F k) = 0)
    (hinj : Function.Injective (PolynomialJacobianNormalForm.jacobianAtZero
      (fun k => chartRestriction (F k)))) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (x : symmetricSector (α := Option β) N) (z : EuclideanSpace ℂ (Option β)),
        ‖x.val‖ = 1 → ‖z‖ = 1 →
        (∀ k, polynomialOperator (F k) (sectorEmbedding N x) = 0) →
        inner ℂ (EuclideanSpace.single (fun _ : Fin N => none) 1) x.val = 0 →
        transverseMass none z ≤ δ / 8 →
        ‖inner ℂ (coherentTensor N z) x.val‖ ^ 2 ≤ Real.exp (-c * N) := by
  obtain ⟨r, δ, c, hr, hδ, hδ1, hc, n₀, hdecay⟩ :=
    homogeneous_constraints_uniform_coherent_decay d F hF hzero hinj
  refine ⟨δ, c, hδ, hδ1, hc, n₀ + r + 1, ?_⟩
  intro N hN
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show r + 1 ≤ N by omega)
  have he : N = n + r + 1 := by omega
  clear hn
  subst N
  exact hdecay n (by omega)

end
end AdditiveDichotomyRebuild.OriginalPolynomialExcitationDecay
