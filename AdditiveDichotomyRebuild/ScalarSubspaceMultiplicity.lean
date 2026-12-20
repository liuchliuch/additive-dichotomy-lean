import AdditiveDichotomyRebuild.ScalarEigenvalueSeparable

/-!
# Scalar subspaces and characteristic-polynomial multiplicity

Suppose a matrix acts by `z` on a subspace `W` over the extension field.
Choosing a complement over that field gives a block triangular matrix with
scalar block `z I`, so its characteristic polynomial is divisible by
`(X - C z) ^ dim W`. The complement need not be invariant.

For a matrix over a characteristic-zero base field `F`, compatibility of
the characteristic polynomial with scalar extension and `IsIntegral F z`
give divisibility by `(minpoly F z) ^ dim W` over `F`. This yields a degree
bound without assuming that `W` descends to `F`.
-/

namespace AdditiveDichotomyRebuild
namespace ScalarSubspaceMultiplicity

open Polynomial

section ProductBasis

variable {K V U : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- In a product basis, an actual scalar action on the first summand
produces a scalar upper-left block and a zero lower-left block. The second
summand is not assumed invariant, so the upper-right block is unrestricted.

This is a factorization theorem, not a multiplicity premise. -/
theorem charpoly_eq_rootFactor_pow_mul_of_scalar_left
    (T : Module.End K (V × U)) (z : K)
    (hscalar : ∀ v : V, T (v, 0) = (z • v, 0)) :
    ∃ q : K[X],
      T.charpoly = (X - C z) ^ Module.finrank K V * q := by
  classical
  let bV := Module.finBasis K V
  let bU := Module.finBasis K U
  let b := bV.prod bU
  let M := LinearMap.toMatrix b b T
  let B : Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K U)) K :=
    fun i j => M (Sum.inl i) (Sum.inr j)
  let D : Matrix (Fin (Module.finrank K U)) (Fin (Module.finrank K U)) K :=
    fun i j => M (Sum.inr i) (Sum.inr j)
  have hM : M = Matrix.fromBlocks
      (Matrix.diagonal (fun _ : Fin (Module.finrank K V) => z)) B 0 D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [M, b, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
        hscalar, Matrix.fromBlocks, Matrix.diagonal, Finsupp.single_apply, eq_comm]
    · rfl
    · simp [M, b, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
        hscalar, Matrix.fromBlocks]
    · rfl
  refine ⟨D.charpoly, ?_⟩
  calc
    T.charpoly = M.charpoly := (LinearMap.charpoly_toMatrix T b).symm
    _ = (X - C z) ^ Module.finrank K V * D.charpoly := by
      rw [hM, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_diagonal]
      simp

end ProductBasis

section ScalarSubspace

variable {K V : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- An actual `K`-subspace on which `T` acts by `z` contributes at least its
dimension to the multiplicity of `z` in the characteristic polynomial.

We choose a `K`-linear complement, conjugate to the product, prove the
scalar action there, and use the product-basis factorization. No invariant
complement or subspace descent is assumed. The zero subspace is included. -/
theorem rootFactor_pow_finrank_dvd_charpoly_of_scalar_subspace
    (T : Module.End K V) (W : Submodule K V) (z : K)
    (hscalar : ∀ w : W, T (w : V) = z • (w : V)) :
    (X - C z : K[X]) ^ Module.finrank K W ∣ T.charpoly := by
  classical
  obtain ⟨U, hU⟩ := W.exists_isCompl
  let e : (W × U) ≃ₗ[K] V := W.prodEquivOfIsCompl U hU
  let S : Module.End K (W × U) := e.symm.conj T
  have hscalarS : ∀ w : W, S (w, 0) = (z • w, 0) := by
    intro w
    apply e.injective
    change e (e.symm (T (e (w, 0)))) = e (z • w, 0)
    rw [e.apply_symm_apply]
    simpa [e] using hscalar w
  obtain ⟨q, hq⟩ := charpoly_eq_rootFactor_pow_mul_of_scalar_left S z hscalarS
  refine ⟨q, ?_⟩
  calc
    T.charpoly = S.charpoly := (LinearEquiv.charpoly_conj e.symm T).symm
    _ = (X - C z) ^ Module.finrank K W * q := hq

end ScalarSubspace

section BaseFieldMatrix

variable {F K ι : Type*} [Field F] [Field K] [Algebra F K]
variable [Fintype ι] [DecidableEq ι]

/-- The scalar-subspace factor divides the coefficient extension of the
characteristic polynomial of the original `F`-matrix. `W` is only a
`K`-subspace of `K^ι`; no `F`-structure on `W` is requested. -/
theorem rootFactor_pow_finrank_dvd_map_charpoly_of_scalar_subspace
    (A : Matrix ι ι F) (W : Submodule K (ι → K)) (z : K)
    (hscalar : ∀ w : W,
      (A.map (algebraMap F K)).mulVecLin (w : ι → K) = z • (w : ι → K)) :
    (X - C z : K[X]) ^ Module.finrank K W ∣
      A.charpoly.map (algebraMap F K) := by
  have h := rootFactor_pow_finrank_dvd_charpoly_of_scalar_subspace
    (A.map (algebraMap F K)).mulVecLin W z hscalar
  simpa only [Matrix.charpoly_mulVecLin, Matrix.charpoly_map] using h

/-- All copies of the linear scalar factor force equally many copies of
the entire minimal polynomial over the original characteristic-zero base
field. The power-divisibility conclusion is derived, not assumed. -/
theorem minpoly_pow_finrank_dvd_charpoly_of_scalar_subspace_charZero
    [CharZero F] (A : Matrix ι ι F) (W : Submodule K (ι → K)) (z : K)
    (hz : IsIntegral F z)
    (hscalar : ∀ w : W,
      (A.map (algebraMap F K)).mulVecLin (w : ι → K) = z • (w : ι → K)) :
    (minpoly F z) ^ Module.finrank K W ∣ A.charpoly := by
  exact ScalarEigenvalueSeparable.minpoly_pow_dvd_of_rootFactor_pow_dvd_charZero
    hz (Module.finrank K W)
    (rootFactor_pow_finrank_dvd_map_charpoly_of_scalar_subspace A W z hscalar)

/-- The actual matrix degree bound needed for the first assertion of
`lem:scalar-prime-bound`:
`natDegree (minpoly F z) * dim_K W ≤ card ι`.

The only scalar algebraicity input is `IsIntegral F z`. Monicity,
nonvanishing, ambient degree, and scalar-subspace multiplicity are all
supplied by the actual matrix argument. Finite-order integrality and the
identification with the simple-extension field degree are separate adapters. -/
theorem minpoly_natDegree_mul_finrank_le_card_of_scalar_subspace_charZero
    [CharZero F] (A : Matrix ι ι F) (W : Submodule K (ι → K)) (z : K)
    (hz : IsIntegral F z)
    (hscalar : ∀ w : W,
      (A.map (algebraMap F K)).mulVecLin (w : ι → K) = z • (w : ι → K)) :
    (minpoly F z).natDegree * Module.finrank K W ≤ Fintype.card ι := by
  have hdegree := ScalarEigenvalueDivisibility.natDegree_mul_le_of_pow_dvd
    A.charpoly_monic.ne_zero (Module.finrank K W)
    (minpoly_pow_finrank_dvd_charpoly_of_scalar_subspace_charZero
      A W z hz hscalar)
  simpa only [Matrix.charpoly_natDegree_eq_dim] using hdegree

end BaseFieldMatrix

end ScalarSubspaceMultiplicity
end AdditiveDichotomyRebuild
