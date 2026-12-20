import AdditiveDichotomyRebuild.ScalarSubspaceMultiplicity
import AdditiveDichotomyRebuild.FiniteOrderScalarArithmetic

/-!
# Field degrees of scalars on subspaces

Let a finite matrix group over a characteristic-zero field `F` act after
extending scalars to `K`. If a group element acts by `z` on a nonzero
`K`-subspace `W`, then `z` is integral over `F`. The characteristic-polynomial
multiplicity bound gives `[F(z) : F] * dim_K W ≤ |ι|`, where `ι` indexes
the matrix rows. The inequality also holds for `W = 0`, when the scalar
condition alone gives no integrality information.

For a number field `F` and a primitive `p`th root `z` with `p` prime,
the bound becomes `p - 1 ≤ [F : ℚ] * |ι| / dim_K W` when `W` is nonzero.
The subspace need not descend to `F`.
-/

namespace AdditiveDichotomyRebuild
namespace ScalarFieldDegreeBound

section MatrixAction

variable {F K ι H : Type*} [Field F] [Field K] [Algebra F K]
variable [Fintype ι] [DecidableEq ι]

/-- Extend the coefficients of the actual input matrix, then act on
column vectors. Both monoid laws are proved from matrix-map laws and
the matrix-to-linear-map multiplication theorem. -/
def matrixToExtendedEnd : Matrix ι ι F →* Module.End K (ι → K) where
  toFun A := (A.map (algebraMap F K)).mulVecLin
  map_one' := by
    change (((algebraMap F K).mapMatrix (1 : Matrix ι ι F)).mulVecLin) = 1
    rw [map_one, Matrix.mulVecLin_one]
    rfl
  map_mul' A B := by
    change (((algebraMap F K).mapMatrix (A * B)).mulVecLin) =
      (A.map (algebraMap F K)).mulVecLin * (B.map (algebraMap F K)).mulVecLin
    rw [map_mul, Matrix.mulVecLin_mul]
    rfl

@[simp]
theorem matrixToExtendedEnd_apply (A : Matrix ι ι F) :
    matrixToExtendedEnd (K := K) A = (A.map (algebraMap F K)).mulVecLin := rfl

/-- The finite-group endomorphism representation is constructed from the
actual matrices; it is not an extra representation hypothesis. -/
def extendedMatrixAction [Monoid H] (ρ : H →* Matrix ι ι F) :
    H →* Module.End K (ι → K) :=
  (matrixToExtendedEnd (K := K)).comp ρ

@[simp]
theorem extendedMatrixAction_apply [Monoid H]
    (ρ : H →* Matrix ι ι F) (g : H) :
    extendedMatrixAction (K := K) ρ g =
      ((ρ g).map (algebraMap F K)).mulVecLin := rfl

/-- The defining representation of an actual subgroup of `GL_ι(F)`,
forgetting invertibility but retaining the same `F`-matrix entries. -/
def matrixSubgroupRepresentation (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) :
    Δ →* Matrix ι ι F :=
  (Units.coeHom (Matrix ι ι F)).comp Δ.subtype

@[simp]
theorem matrixSubgroupRepresentation_apply
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) (g : Δ) :
    matrixSubgroupRepresentation Δ g =
      ((g : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F) := rfl

/-- Finiteness of the original matrix-group action supplies integrality
on a nontrivial extension-field subspace. -/
theorem isIntegral_of_finite_matrix_action_scalar_subspace
    [Group H] [Finite H] (ρ : H →* Matrix ι ι F) (g : H)
    (W : Submodule K (ι → K)) [Nontrivial W] {z : K}
    (hscalar : ∀ w : W,
      ((ρ g).map (algebraMap F K)).mulVecLin (w : ι → K) = z • (w : ι → K)) :
    IsIntegral F z := by
  exact FiniteOrderScalarArithmetic.isIntegral_of_finiteGroup_scalar_subspace
    (extendedMatrixAction (K := K) ρ) g W hscalar

end MatrixAction

section ScalarFieldDegree

variable {F K ι H : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
variable [Fintype ι] [DecidableEq ι]

/-- Minimal-polynomial degree is replaced by the degree of the actual
simple intermediate field, with scalar-subspace multiplicity derived
from the original matrix. -/
theorem adjoin_finrank_mul_finrank_le_card_of_scalar_subspace
    (A : Matrix ι ι F) (W : Submodule K (ι → K)) (z : K)
    (hz : IsIntegral F z)
    (hscalar : ∀ w : W,
      (A.map (algebraMap F K)).mulVecLin (w : ι → K) = z • (w : ι → K)) :
    Module.finrank F ↥(IntermediateField.adjoin F ({z} : Set K)) *
      Module.finrank K W ≤ Fintype.card ι := by
  rw [FiniteOrderScalarArithmetic.adjoin_finrank_eq_minpoly_natDegree hz]
  exact ScalarSubspaceMultiplicity.minpoly_natDegree_mul_finrank_le_card_of_scalar_subspace_charZero
    A W z hz hscalar

/-- The field-degree bound for an actual finite matrix action, without
an integrality premise, multiplicity premise, or base-defined subspace.
Zero dimension is included without incorrectly deducing finite order of
a scalar from its vacuous restriction to the zero space. -/
theorem adjoin_finrank_mul_finrank_le_card_of_finite_matrix_action
    [Group H] [Finite H] (ρ : H →* Matrix ι ι F) (g : H)
    (W : Submodule K (ι → K)) (z : K)
    (hscalar : ∀ w : W,
      ((ρ g).map (algebraMap F K)).mulVecLin (w : ι → K) = z • (w : ι → K)) :
    Module.finrank F ↥(IntermediateField.adjoin F ({z} : Set K)) *
      Module.finrank K W ≤ Fintype.card ι := by
  by_cases hd : Module.finrank K W = 0
  · simp only [hd, mul_zero, Nat.zero_le]
  · letI : Nontrivial W := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hd)
    exact adjoin_finrank_mul_finrank_le_card_of_scalar_subspace (ρ g) W z
      (isIntegral_of_finite_matrix_action_scalar_subspace ρ g W hscalar) hscalar

/-- Source first assertion: an actual element of the actual finite
subgroup of `GL_ι(F)` acts as the displayed scalar on the actual
`K`-subspace. Global invariance of `W` is not needed after this witness
has been supplied, so this statement is slightly stronger than the source.
Taking `K = ℂ` and `ι = Fin N` gives `[F(z):F] dim_K W ≤ N`. -/
theorem scalar_field_degree_bound
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) [Finite Δ]
    (W : Submodule K (ι → K)) (z : K)
    (hscalar : ∃ g : Δ, ∀ w : W,
      ((((g : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F).map
        (algebraMap F K)).mulVecLin) (w : ι → K) = z • (w : ι → K)) :
    Module.finrank F ↥(IntermediateField.adjoin F ({z} : Set K)) *
      Module.finrank K W ≤ Fintype.card ι := by
  obtain ⟨g, hg⟩ := hscalar
  exact adjoin_finrank_mul_finrank_le_card_of_finite_matrix_action
    (matrixSubgroupRepresentation Δ) g W z hg

end ScalarFieldDegree

section TowerDegree

variable {R F K : Type*} [Field R] [Field F] [Field K]
variable [Algebra R F] [Algebra F K] [Algebra R K] [IsScalarTower R F K]
variable [FiniteDimensional R F]

/-- Base restriction can increase the degree of a scalar by at most the
degree of the base-field extension. The proof uses the actual field
`E = F(z)`, its integral generator as an element of `E`, equality of
minimal polynomials under the injective inclusion into `K`, and tower
multiplication. Neither `K/F` nor `K/R` is assumed finite-dimensional. -/
theorem minpoly_natDegree_le_finrank_mul_minpoly_natDegree
    {z : K} (hz : IsIntegral F z) :
    (minpoly R z).natDegree ≤ Module.finrank R F * (minpoly F z).natDegree := by
  let E := IntermediateField.adjoin F ({z} : Set K)
  let zE : E := ⟨z, IntermediateField.subset_adjoin F ({z} : Set K)
    (Set.mem_singleton z)⟩
  letI : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hz
  letI : FiniteDimensional R E := FiniteDimensional.trans R F E
  let e : E →ₐ[R] K := E.val.restrictScalars R
  have hmin : minpoly R z = minpoly R zE := by
    exact minpoly.algHom_eq e e.injective zE
  have hdegree : (minpoly R zE).natDegree ≤ Module.finrank R E :=
    Nat.le_of_dvd Module.finrank_pos
      (minpoly.degree_dvd (IsIntegral.of_finite R zE))
  calc
    (minpoly R z).natDegree = (minpoly R zE).natDegree :=
      congrArg Polynomial.natDegree hmin
    _ ≤ Module.finrank R E := hdegree
    _ = Module.finrank R F * Module.finrank F E :=
      (Module.finrank_mul_finrank R F E).symm
    _ = Module.finrank R F * (minpoly F z).natDegree := by
      rw [show Module.finrank F E = (minpoly F z).natDegree from
        FiniteOrderScalarArithmetic.adjoin_finrank_eq_minpoly_natDegree hz]

end TowerDegree

section PrimeBound

variable {F K ι : Type*} [Field F] [CharZero F] [Field K] [CharZero K]
variable [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional ℚ F]
variable [Fintype ι] [DecidableEq ι]

/-- Rational/base-field comparison with the original number-field
hypothesis explicit as finite dimensionality over `ℚ`. -/
theorem minpoly_rat_natDegree_le_finrank_mul_minpoly_natDegree
    {z : K} (hz : IsIntegral F z) :
    (minpoly ℚ z).natDegree ≤ Module.finrank ℚ F * (minpoly F z).natDegree := by
  exact minpoly_natDegree_le_finrank_mul_minpoly_natDegree hz

/-- Integer form of the prime bound for an actual primitive scalar
restriction of an actual `F`-matrix. Primitivity supplies integrality;
there is no further group or multiplicity assumption. This theorem does
not obtain the primitive scalar from extraspecial classification. -/
theorem prime_sub_one_mul_finrank_le
    (A : Matrix ι ι F) (W : Submodule K (ι → K)) {z : K} {p : ℕ}
    (hp : p.Prime) (hz : IsPrimitiveRoot z p)
    (hscalar : ∀ w : W,
      (A.map (algebraMap F K)).mulVecLin (w : ι → K) = z • (w : ι → K)) :
    (p - 1) * Module.finrank K W ≤ Module.finrank ℚ F * Fintype.card ι := by
  have hzi : IsIntegral F z :=
    FiniteOrderScalarArithmetic.isIntegral_of_pow_eq_one hp.pos hz.pow_eq_one
  have hrat := minpoly_rat_natDegree_le_finrank_mul_minpoly_natDegree (F := F) hzi
  have hmatrix :=
    ScalarSubspaceMultiplicity.minpoly_natDegree_mul_finrank_le_card_of_scalar_subspace_charZero
      A W z hzi hscalar
  calc
    (p - 1) * Module.finrank K W =
        (minpoly ℚ z).natDegree * Module.finrank K W := by
      rw [FiniteOrderScalarArithmetic.minpoly_rat_natDegree_eq_prime_sub_one hp hz]
    _ ≤ (Module.finrank ℚ F * (minpoly F z).natDegree) * Module.finrank K W :=
      Nat.mul_le_mul_right _ hrat
    _ = Module.finrank ℚ F * ((minpoly F z).natDegree * Module.finrank K W) :=
      Nat.mul_assoc _ _ _
    _ ≤ Module.finrank ℚ F * Fintype.card ι := Nat.mul_le_mul_left _ hmatrix

/-- The manuscript's quotient inequality over `ℚ`; positive dimension
is explicit, and all divisions are rational rather than natural division. -/
theorem prime_sub_one_le_rat_degree_mul_card_div_finrank
    (A : Matrix ι ι F) (W : Submodule K (ι → K)) {z : K} {p : ℕ}
    (hp : p.Prime) (hz : IsPrimitiveRoot z p)
    (hd : 0 < Module.finrank K W)
    (hscalar : ∀ w : W,
      (A.map (algebraMap F K)).mulVecLin (w : ι → K) = z • (w : ι → K)) :
    (p : ℚ) - 1 ≤
      (Module.finrank ℚ F : ℚ) * (Fintype.card ι : ℚ) / (Module.finrank K W : ℚ) := by
  have hnat := prime_sub_one_mul_finrank_le A W hp hz hscalar
  have hrat : ((p - 1 : ℕ) : ℚ) * (Module.finrank K W : ℚ) ≤
      (Module.finrank ℚ F : ℚ) * (Fintype.card ι : ℚ) := by
    exact_mod_cast hnat
  have hdq : 0 < (Module.finrank K W : ℚ) := by exact_mod_cast hd
  apply (le_div_iff₀ hdq).2
  simpa only [Nat.cast_sub hp.one_lt.le, Nat.cast_one] using hrat

/-- Actual finite source-group specialization of the prime bound.
The existential witness is precisely the unfilled classification-to-
actual-scalar bridge, not a numeric prime bound or multiplicity premise. -/
theorem scalar_prime_bound_of_primitive_witness
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) [Finite Δ]
    (W : Submodule K (ι → K)) {z : K} {p : ℕ}
    (hp : p.Prime) (hz : IsPrimitiveRoot z p)
    (hd : 0 < Module.finrank K W)
    (hscalar : ∃ g : Δ, ∀ w : W,
      ((((g : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F).map
        (algebraMap F K)).mulVecLin) (w : ι → K) = z • (w : ι → K)) :
    (p : ℚ) - 1 ≤
      (Module.finrank ℚ F : ℚ) * (Fintype.card ι : ℚ) / (Module.finrank K W : ℚ) := by
  obtain ⟨g, hg⟩ := hscalar
  exact prime_sub_one_le_rat_degree_mul_card_div_finrank
    ((g : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F) W hp hz hd hg

end PrimeBound

end ScalarFieldDegreeBound
end AdditiveDichotomyRebuild
