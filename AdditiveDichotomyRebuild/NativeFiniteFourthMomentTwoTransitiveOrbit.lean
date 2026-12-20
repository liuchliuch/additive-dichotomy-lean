import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrbitGram

/-! In a doubly transitive orbit, the nonzero irreducible spanning part
with vanishing sum has dimension one less than the number of points. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Representation
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 1300000

variable {G X W : Type*} [Group G] [MulAction G X] [Fintype X] [Nontrivial X]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

private theorem trace_of_two_transitive_projection
    (h₂ : MulAction.IsMultiplyPretransitive G X 2)
    (P : Matrix X X ℂ) (hP0 : P ≠ 0)
    (hPP : P * P = P) (hconst : P * rankThreeAllOnes X = 0)
    (hInv : ∀ (g : G) (x y : X), P (g • x) (g • y) = P x y) :
    P.trace + 1 = Fintype.card X := by
  classical
  obtain ⟨x₀,y₀,hxy⟩ := exists_pair_ne X
  let a := P x₀ x₀
  let b := P x₀ y₀
  have hoff {i j : X} (hij : i ≠ j) : P i j = b := by
    obtain ⟨g,hi,hj⟩ := MulAction.is_two_pretransitive_iff.mp h₂ hxy hij
    simpa only [hi,hj] using hInv g x₀ y₀
  have hdiag (i : X) : P i i = a := by
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨g,hi,-⟩ := MulAction.is_two_pretransitive_iff.mp h₂ hxy hj.symm
    simpa only [hi] using hInv g x₀ x₀
  have hshape : P = (a - b) • (1 : Matrix X X ℂ) + b • rankThreeAllOnes X := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hdiag, rankThreeAllOnes]
    · simp [Matrix.one_apply_ne hij, hoff hij, rankThreeAllOnes]
  have he : (a - b) • P = P := by
    nth_rw 2 [hshape] at hPP
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one,hconst, smul_zero, add_zero] at hPP
    exact hPP
  have hab : a - b = 1 := smul_left_injective ℂ hP0 (he.trans (one_smul ℂ P).symm)
  have hrow := congrArg (fun M : Matrix X X ℂ => M x₀ x₀) hconst
  have hrow' : ∑ j, P x₀ j = 0 := by
    simpa only [Matrix.mul_apply, rankThreeAllOnes, mul_one, Matrix.zero_apply] using hrow
  have ha0 : (a - b) + (Fintype.card X : ℂ) * b = 0 := by
    rw [hshape] at hrow'
    simpa [Matrix.one_apply, rankThreeAllOnes, smul_eq_mul, Finset.sum_add_distrib, mul_ite,
      mul_comm b (Fintype.card X : ℂ)] using hrow'
  have htrace : P.trace = (Fintype.card X : ℂ) * a := by
    simp [Matrix.trace, Matrix.diag, hdiag, nsmul_eq_mul]
  rw [htrace]
  linear_combination ha0 + ((Fintype.card X : ℂ) - 1) * hab

/-- The exact dimension of an irreducible fourth-moment constituent
spanned by a genuine doubly transitive matrix orbit. -/
theorem finrank_of_two_transitive_orbit
    (h₂ : MulAction.IsMultiplyPretransitive G X 2)
    (σ : Representation ℂ G W) [σ.IsIrreducible]
    (L : X → W) (B : X → W →ₗ[ℂ] ℂ)
    (hL : ∀ g x, L (g • x) = σ g (L x))
    (hB : ∀ g x v, B (g • x) (σ g v) = B x v)
    (hsum : ∑ x, L x = 0)
    (hne : Matrix.trace (fun x y => B x (L y) : Matrix X X ℂ) ≠ 0) :
    finrank ℂ W + 1 = Fintype.card X := by
  obtain ⟨c,hc0,hK,hPP,hconst,htr,hInv⟩ := orbitGram_projection σ L B hL hB hsum hne
  let P : Matrix X X ℂ := c⁻¹ • (fun x y => B x (L y) : Matrix X X ℂ)
  have hP0 : P ≠ 0 := by
    intro h
    have he := congrArg Matrix.trace h
    have hz : (finrank ℂ W : ℂ) = 0 := htr.symm.trans (he.trans (Matrix.trace_zero X ℂ))
    exact hne (hK.trans (by rw [hz,mul_zero]))
  have he := trace_of_two_transitive_projection h₂ P hP0 hPP hconst hInv
  change P.trace = (finrank ℂ W : ℂ) at htr
  rw [htr] at he
  exact_mod_cast he

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
