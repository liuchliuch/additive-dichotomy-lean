import CFSG.LocalAnalysis.ComponentInitial.SymplecticHigherProjective

namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher

attribute [local instance] Classical.propDecidable

/-- In rank at least two, the invariant matrices for the simultaneous symplectic
action on projective points are linear combinations of the diagonal indicator,
the orthogonality indicator including the diagonal, and the constant matrix. -/
theorem spPoint_invariant_matrix_coefficients {r : ℕ} {K : Type} [Field K]
    (hr : 2 ≤ r) (M : Matrix (SpPoint r K) (SpPoint r K) ℂ)
    (hM : ∀ (g : StatedSp r K) (x y : SpPoint r K), M (g • x) (g • y) = M x y) :
    ∃ α β γ : ℂ, ∀ x y : SpPoint r K,
      M x y = α * (if x = y then 1 else 0) + β * (if SpOrth x y then 1 else 0) + γ := by
  classical
  have horbits := symplectic_projective_orbits (r := r) (K := K)
  obtain ⟨⟨x₀, y₀, hx₀y₀, horth₀⟩, ⟨x₁, y₁, hx₁y₁, hnonorth₁⟩⟩ := horbits.2.2.2 hr
  let diagonal := M x₀ x₀
  let orthogonal := M x₀ y₀
  let nonorthogonal := M x₁ y₁
  refine ⟨diagonal - orthogonal, orthogonal - nonorthogonal, nonorthogonal, ?_⟩
  intro x y
  by_cases hxy : x = y
  · subst y
    obtain ⟨g, hg⟩ := exists_smul_eq_point x₀ x
    have hentry : M x x = diagonal := by simpa only [hg] using hM g x₀ x₀
    rw [hentry, ite_eq_left rfl, ite_eq_left (spOrth_self x), mul_one, mul_one]
    abel
  · rw [ite_eq_right hxy, mul_zero, zero_add]
    by_cases horth : SpOrth x y
    · obtain ⟨g, hgx, hgy⟩ := (horbits.2.1 x₀ y₀ x y hx₀y₀ hxy).mpr
        ⟨fun _ => horth, fun _ => horth₀⟩
      have hentry : M x y = orthogonal := by simpa only [hgx, hgy] using hM g x₀ y₀
      rw [hentry, ite_eq_left horth, mul_one, sub_add_cancel]
    · obtain ⟨g, hgx, hgy⟩ := (horbits.2.1 x₁ y₁ x y hx₁y₁ hxy).mpr
        ⟨fun h => (hnonorth₁ h).elim, fun h => (horth h).elim⟩
      have hentry : M x y = nonorthogonal := by simpa only [hgx, hgy] using hM g x₁ y₁
      rw [hentry, ite_eq_right horth, mul_zero, zero_add]

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
