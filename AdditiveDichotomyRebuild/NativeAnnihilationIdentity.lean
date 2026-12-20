import AdditiveDichotomyRebuild.NativePolynomialCommutantBridge

/-!
# Exact original-polynomial annihilation identity at every width

The converse uses the nonzero falling-factorial normalization, trace
nondegeneracy, and physical permutation transport. It supplies no extra
kernel, invertibility, positivity or nonzero-input assumption.
-/
namespace AdditiveDichotomyRebuild.NativeAnnihilationIdentity
open GateSemantics ProjectiveTower ReplicaTensorEquations SymmetricCommutantContractions
open NativePolynomialCommutantBridge PolynomialAnnihilationBridge PolynomialExcitationRecurrence
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

theorem wordNormalization_ne_zero (k r : ℕ) : wordNormalization k r ≠ 0 := by
  have h : 0 < (k + r).descFactorial r := Nat.descFactorial_pos.mpr (by omega)
  have hr : 0 < Real.sqrt (((k + r).descFactorial r : ℕ) : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast h)
  unfold wordNormalization
  exact_mod_cast ne_of_gt hr

theorem native_polynomial_add_zero_iff (G : GateLibrary) (k t : ℕ)
    (e : EquationIndex G t) (X : symmetricMatrices (k + G.arity e.1) t) :
    polynomialOperator (tensorEquationPolynomial G t e)
      (sectorEmbedding (k + G.arity e.1) (matrixSectorEquiv _ t X)) = 0 ↔
        finalNativeContraction G k t e X.val = 0 := by
  constructor
  · intro h
    ext y x
    have hv := congrArg (fun Z : SectorProduct (Bits t × Bits t) =>
      (Z k).val (fun i => (y i, x i))) h
    rw [native_substitution_eq_normalized_contraction] at hv
    change wordNormalization k (G.arity e.1) * finalNativeContraction G k t e X.val y x = 0 at hv
    exact (mul_eq_zero.mp hv).resolve_left (wordNormalization_ne_zero k (G.arity e.1))
  · intro h
    funext m
    by_cases hm : m = k
    · subst m
      apply Subtype.ext
      ext w
      rw [native_substitution_eq_normalized_contraction, h]
      simp
    · exact native_polynomial_sector_support G (k + G.arity e.1) t m e _ (by omega)

theorem finalNativeContraction_zero_iff (G : GateLibrary) (k t : ℕ)
    (e : EquationIndex G t) (X : SiteMatrix (k + G.arity e.1) t) :
    finalNativeContraction G k t e X = 0 ↔
      coordinateContraction (finalPlacement k (G.arity e.1))
        (replicated t (G.matrix e.1)) e.2.1 e.2.2 X = 0 := by
  let E := matrixReindexLinearEquiv (frontWordsEquiv k (G.arity e.1) t).symm
  change E.toLinearMap (coordinateContraction (finalPlacement k (G.arity e.1))
    (replicated t (G.matrix e.1)) e.2.1 e.2.2 X) = 0 ↔ _ = 0
  constructor
  · intro h
    exact E.injective (by simpa using h)
  · intro h
    rw [h, map_zero]

/-- The manuscript's exact every-width criterion with the original native
polynomials substituted into the actual generic bosonic annihilators. -/
theorem native_generic_kernels_iff_commutant (G : GateLibrary) (n t : ℕ)
    (X : symmetricMatrices n t) :
    (∀ e : EquationIndex G t, polynomialOperator (tensorEquationPolynomial G t e)
      (sectorEmbedding n (matrixSectorEquiv n t X)) = 0) ↔
        CommutesWithReplicatedWidthGroup G n t X.val := by
  constructor
  · intro h
    apply (symmetric_nativeContractions_iff_commutant G n t X.val).mp
    refine ⟨X.property, ?_⟩
    apply (nativeContractionsVanish_iff_initial G n t X.val).mpr
    intro g hn
    obtain ⟨k, hk⟩ : ∃ k, n = k + G.arity g :=
      ⟨n - G.arity g, (Nat.sub_add_cancel hn).symm⟩
    subst n
    have hf : sitePlace (finalPlacement k (G.arity g)) (replicated t (G.matrix g)) * X.val =
        X.val * sitePlace (finalPlacement k (G.arity g)) (replicated t (G.matrix g)) := by
      apply (coordinateContractions_zero_iff (finalPlacement k (G.arity g)) _ X.val).mp
      intro y x
      exact (finalNativeContraction_zero_iff G k t ⟨g, y, x⟩ X.val).mp
        ((native_polynomial_add_zero_iff G k t ⟨g, y, x⟩ X).mp (h ⟨g, y, x⟩))
    exact symmetric_commutes_transport (finalPlacement k (G.arity g))
      (initialPlacement hn) (G.matrix g) X.val X.property hf
  · exact native_commutant_generic_kernels G n t X

/-- The commutant criterion on the symmetric sector used in the bulk estimates. -/
theorem symmetricSector_kernels_iff_commutant (G : GateLibrary) (n t : ℕ)
    (X : symmetricSector (α := Bits t × Bits t) n) :
    (∀ e : EquationIndex G t, polynomialOperator (tensorEquationPolynomial G t e)
      (sectorEmbedding n X) = 0) ↔
      CommutesWithReplicatedWidthGroup G n t (fun y x => X.val (fun i => (y i, x i))) := by
  have h := native_generic_kernels_iff_commutant G n t ((matrixSectorEquiv n t).symm X)
  have hm : ((matrixSectorEquiv n t).symm X).val =
      (fun y x => X.val (fun i => (y i, x i)) : SiteMatrix n t) := rfl
  rw [hm] at h
  simpa only [LinearEquiv.apply_symm_apply] using h

/-- A linear finite-sector embedding, retaining the actual bosonic product. -/
def matrixSectorEmbedding (n t : ℕ) : symmetricMatrices n t →ₗ[ℂ] SectorProduct (Bits t × Bits t) where
  toFun X := sectorEmbedding n (matrixSectorEquiv n t X)
  map_add' X Y := by
    funext k
    by_cases hk : k = n
    · subst k; simp
    · simp [sectorEmbedding, hk]
  map_smul' c X := by
    funext k
    by_cases hk : k = n
    · subst k; simp
    · simp [sectorEmbedding, hk]

/-- Literal original polynomial substitution restricted to width n. -/
def nativePolynomialRestriction (G : GateLibrary) (n t : ℕ) (e : EquationIndex G t) :
    symmetricMatrices n t →ₗ[ℂ] SectorProduct (Bits t × Bits t) :=
  (polynomialOperator (tensorEquationPolynomial G t e)).comp (matrixSectorEmbedding n t)

/-- The subspace equality in `tensor:annihilator` under the explicit
Hilbert–Schmidt coordinate isometry. This includes every width and
every native arity, including zero and arities exceeding the width. -/
theorem native_polynomial_kernel_intersection (G : GateLibrary) (n t : ℕ) :
    (⨅ e : EquationIndex G t, LinearMap.ker (nativePolynomialRestriction G n t e)).map
      (symmetricMatrices n t).subtype = actualWidthCommutant G n t := by
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    apply (native_generic_kernels_iff_commutant G n t Y).mp
    intro e
    exact (Submodule.mem_iInf _).mp hY e
  · intro hX
    have hs := ((symmetric_nativeContractions_iff_commutant G n t X).mpr hX).1
    refine ⟨⟨X, hs⟩, ?_, rfl⟩
    exact (Submodule.mem_iInf _).mpr (fun e =>
      (native_generic_kernels_iff_commutant G n t ⟨X, hs⟩).mpr hX e)

end
end AdditiveDichotomyRebuild.NativeAnnihilationIdentity
