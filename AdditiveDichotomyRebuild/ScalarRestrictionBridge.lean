import AdditiveDichotomyRebuild.ScalarFieldDegreeBound
import AdditiveDichotomyRebuild.ScalarCommutatorPrimeWitness
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Restriction to invariant subspaces and the prime bound

After extending scalars from `F` to `K`, choose a basis of an invariant
`K`-subspace `W` and form the matrices of the restricted representation.
A scalar restriction in this basis is equivalent to the original matrix
acting by that scalar on `W`. The subspace need not descend to `F`.

Now let `F` be a number field, the group finite and `W` a nonzero complex
subspace. If two restrictions have a nontrivial scalar commutator and the
first has scalar `p`th power for a prime `p`, the commutator scalar is a
primitive `p`th root. The prime bound uses the degree of `F` over `ℚ`.
-/

namespace AdditiveDichotomyRebuild.ScalarRestrictionBridge

open ScalarFieldDegreeBound
open PerfectProjectiveCentralizer FormConventionBridge
open scoped BigOperators

noncomputable section

section Restriction

variable {F K ι κ : Type*} [Field F] [Field K] [Algebra F K]
variable [Fintype ι] [DecidableEq ι]

/-- Coefficient extension of the actual defining representation of Δ.
The original matrices still have entries in F. -/
def ambientRepresentation (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) :
    Δ →* Module.End K (ι → K) :=
  extendedMatrixAction (K := K) (matrixSubgroupRepresentation Δ)

@[simp]
theorem ambientRepresentation_apply
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) (g : Δ) (v : ι → K) :
    ambientRepresentation (K := K) Δ g v =
      ((((g : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F).map
        (algebraMap F K)).mulVecLin) v := rfl

/-- Invariance of the actual K-subspace under the actual extended action.
No F-subspace whose scalar extension equals W is part of this predicate. -/
def IsInvariant (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule K (ι → K)) : Prop :=
  ∀ g : Δ, ∀ w : W, ambientRepresentation (K := K) Δ g (w : ι → K) ∈ W

/-- Restrict each extended F-matrix to W. The monoid laws are inherited
from the actual ambient representation, not supplied as hypotheses. -/
def restrictedEnd (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule K (ι → K)) (hW : IsInvariant Δ W) :
    Δ →* Module.End K W where
  toFun g :=
    { toFun := fun w => ⟨ambientRepresentation (K := K) Δ g (w : ι → K), hW g w⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        exact map_add (ambientRepresentation (K := K) Δ g) (v : ι → K) (w : ι → K)
      map_smul' := by
        intro c w
        apply Subtype.ext
        exact map_smul (ambientRepresentation (K := K) Δ g) c (w : ι → K) }
  map_one' := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change ambientRepresentation (K := K) Δ 1 (w : ι → K) = (w : ι → K)
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change ambientRepresentation (K := K) Δ (g * h) (w : ι → K) =
      ambientRepresentation (K := K) Δ g
        (ambientRepresentation (K := K) Δ h (w : ι → K))
    rw [map_mul]
    rfl

@[simp]
theorem restrictedEnd_coe_apply
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule K (ι → K)) (hW : IsInvariant Δ W) (g : Δ) (w : W) :
    ((restrictedEnd Δ W hW g) w : ι → K) =
      ((((g : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F).map
        (algebraMap F K)).mulVecLin) (w : ι → K) := rfl

variable [Fintype κ] [DecidableEq κ]

/-- Actual coordinate matrices of the restriction in the selected basis.
The basis is over K, not over F. -/
def restrictedMatrixHom (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule K (ι → K)) (hW : IsInvariant Δ W)
    (β : Module.Basis κ K W) : Δ →* Matrix κ κ K where
  toFun g := LinearMap.toMatrixAlgEquiv β (restrictedEnd Δ W hW g)
  map_one' := by simp only [map_one]
  map_mul' g h := by simp only [map_mul]

/-- The inverse is the restriction of the actual inverse source element.
Invariance for all of Δ therefore constructs invertibility on W. -/
def restrictedMatrixUnits (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule K (ι → K)) (hW : IsInvariant Δ W)
    (β : Module.Basis κ K W) : Δ →* (Matrix κ κ K)ˣ where
  toFun g :=
    { val := restrictedMatrixHom Δ W hW β g
      inv := restrictedMatrixHom Δ W hW β g⁻¹
      val_inv := by
        rw [← map_mul, mul_inv_cancel, map_one]
      inv_val := by
        rw [← map_mul, inv_mul_cancel, map_one] }
  map_one' := by
    apply Units.ext
    exact map_one (restrictedMatrixHom Δ W hW β)
  map_mul' g h := by
    apply Units.ext
    exact map_mul (restrictedMatrixHom Δ W hW β) g h

/-- The entry formula identifies these matrices with actual restricted
matrix multiplication, rather than an abstractly isomorphic group. -/
theorem restrictedMatrixUnits_entry
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule K (ι → K)) (hW : IsInvariant Δ W)
    (β : Module.Basis κ K W) (g : Δ) (i j : κ) :
    (restrictedMatrixUnits Δ W hW β g : Matrix κ κ K) i j =
      β.repr (⟨((((g : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F).map
        (algebraMap F K)).mulVecLin) (β j : ι → K), hW g (β j)⟩ : W) i := by
  exact LinearMap.toMatrixAlgEquiv_apply β (restrictedEnd Δ W hW g) i j

/-- Scalar coordinate matrices are equivalent to scalar action of the
same original F-matrix on the actual vectors of W. The only equivalence
used is the coordinate equivalence constructed from the actual basis. -/
theorem restrictedMatrix_scalar_iff
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule K (ι → K)) (hW : IsInvariant Δ W)
    (β : Module.Basis κ K W) (g : Δ) (z : K) :
    (restrictedMatrixUnits Δ W hW β g : Matrix κ κ K) = z • 1 ↔
      ∀ w : W, ((((g : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F).map
        (algebraMap F K)).mulVecLin) (w : ι → K) = z • (w : ι → K) := by
  constructor
  · intro h w
    have he : restrictedEnd Δ W hW g = z • (1 : Module.End K W) := by
      apply (LinearMap.toMatrixAlgEquiv β).injective
      change LinearMap.toMatrixAlgEquiv β (restrictedEnd Δ W hW g) = z • 1 at h
      simpa only [map_smul, map_one] using h
    exact congrArg (fun f : Module.End K W => (f w : ι → K)) he
  · intro h
    have he : restrictedEnd Δ W hW g = z • (1 : Module.End K W) := by
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      exact h w
    change LinearMap.toMatrixAlgEquiv β (restrictedEnd Δ W hW g) = z • 1
    simpa only [map_smul, map_one] using congrArg (LinearMap.toMatrixAlgEquiv β) he

/-- The scalar-transfer equality also holds entry by entry in the original
ambient coordinates. All coefficients inside algebraMap are still in F. -/
theorem original_entrywise_scalar_of_restrictedMatrix_scalar
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule K (ι → K)) (hW : IsInvariant Δ W)
    (β : Module.Basis κ K W) (g : Δ) (z : K)
    (h : (restrictedMatrixUnits Δ W hW β g : Matrix κ κ K) = z • 1)
    (w : W) (i : ι) :
    (∑ j, algebraMap F K
      (((g : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F) i j) * (w : ι → K) j) =
        z * (w : ι → K) i := by
  have hw := congrArg (fun v : ι → K => v i)
    ((restrictedMatrix_scalar_iff Δ W hW β g z).mp h w)
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hw

/-- Finite dimensionality is inherited from the ambient K^ι. Thus a
coordinate representation exists without a basis being extra input. -/
def finiteBasisRepresentation (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule K (ι → K)) (hW : IsInvariant Δ W) :
    Δ →* (Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K W)) K)ˣ :=
  restrictedMatrixUnits Δ W hW (Module.finBasis K W)

/-- The first assertion of scalar-prime-bound accepts the actual coordinate
scalar witness directly, including W = 0. -/
theorem scalar_field_degree_bound_of_restrictedMatrix_scalar [CharZero F]
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) [Finite Δ]
    (W : Submodule K (ι → K)) (hW : IsInvariant Δ W)
    (β : Module.Basis κ K W) (g : Δ) (z : K)
    (h : (restrictedMatrixUnits Δ W hW β g : Matrix κ κ K) = z • 1) :
    Module.finrank F ↥(IntermediateField.adjoin F ({z} : Set K)) *
      Module.finrank K W ≤ Fintype.card ι := by
  exact scalar_field_degree_bound Δ W z
    ⟨g, (restrictedMatrix_scalar_iff Δ W hW β g z).mp h⟩

end Restriction

section ComplexCommutator

variable {F ι κ : Type*} [Field F] [Algebra F ℂ]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Complex unit-valued version of the scalar-transfer equivalence. -/
theorem restrictedMatrixUnits_eq_scalar_iff
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule ℂ (ι → ℂ)) (hW : IsInvariant Δ W)
    (β : Module.Basis κ ℂ W) (g : Δ) (z : ℂˣ) :
    restrictedMatrixUnits Δ W hW β g = scalarMatrixUnit z ↔
      ∀ w : W, ((((g : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F).map
        (algebraMap F ℂ)).mulVecLin) (w : ι → ℂ) = (z : ℂ) • (w : ι → ℂ) := by
  constructor
  · intro h
    apply (restrictedMatrix_scalar_iff Δ W hW β g (z : ℂ)).mp
    exact congrArg (fun u : (Matrix κ κ ℂ)ˣ => (u : Matrix κ κ ℂ)) h
  · intro h
    apply Units.ext
    exact (restrictedMatrix_scalar_iff Δ W hW β g (z : ℂ)).mpr h

variable [Nonempty κ]

/-- The source witness is exactly [a,b] in the original subgroup Δ.
Neither a fresh scalar element nor a new field is adjoined to Δ. -/
theorem primitive_and_original_commutator_scalar
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule ℂ (ι → ℂ)) (hW : IsInvariant Δ W)
    (β : Module.Basis κ ℂ W) (a b : Δ) (z : ℂˣ) {p : ℕ}
    (hp : p.Prime)
    (hcomm : groupCommutator (restrictedMatrixUnits Δ W hW β a)
      (restrictedMatrixUnits Δ W hW β b) = scalarMatrixUnit z)
    (hne : groupCommutator (restrictedMatrixUnits Δ W hW β a)
      (restrictedMatrixUnits Δ W hW β b) ≠ 1)
    (hpcentral : ∃ c : ℂˣ, (restrictedMatrixUnits Δ W hW β a) ^ p =
      scalarMatrixUnit c) :
    IsPrimitiveRoot (z : ℂ) p ∧
      ∀ w : W,
        ((((groupCommutator a b : Δ) : Matrix.GeneralLinearGroup ι F) :
          Matrix ι ι F).map (algebraMap F ℂ)).mulVecLin (w : ι → ℂ) =
            (z : ℂ) • (w : ι → ℂ) := by
  have hprimitive := ScalarCommutatorPrimeWitness.matrix_scalar_commutator_primitive
    (restrictedMatrixUnits Δ W hW β a) (restrictedMatrixUnits Δ W hW β b)
    z hp hcomm hne hpcentral
  have hsource : restrictedMatrixUnits Δ W hW β (groupCommutator a b) =
      scalarMatrixUnit z := by
    simpa only [groupCommutator, map_mul, map_inv] using hcomm
  exact ⟨hprimitive,
    (restrictedMatrixUnits_eq_scalar_iff Δ W hW β (groupCommutator a b) z).mp hsource⟩

variable [CharZero F] [IsScalarTower ℚ F ℂ] [FiniteDimensional ℚ F]

/-- Integer form of the bound, obtained from the same original source
commutator matrix and the derived primitive root. -/
theorem prime_sub_one_mul_finrank_le_of_restricted_commutator
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule ℂ (ι → ℂ)) (hW : IsInvariant Δ W)
    (β : Module.Basis κ ℂ W) (a b : Δ) (z : ℂˣ) {p : ℕ}
    (hp : p.Prime)
    (hcomm : groupCommutator (restrictedMatrixUnits Δ W hW β a)
      (restrictedMatrixUnits Δ W hW β b) = scalarMatrixUnit z)
    (hne : groupCommutator (restrictedMatrixUnits Δ W hW β a)
      (restrictedMatrixUnits Δ W hW β b) ≠ 1)
    (hpcentral : ∃ c : ℂˣ, (restrictedMatrixUnits Δ W hW β a) ^ p =
      scalarMatrixUnit c) :
    (p - 1) * Module.finrank ℂ W ≤ Module.finrank ℚ F * Fintype.card ι := by
  obtain ⟨hz, hg⟩ := primitive_and_original_commutator_scalar
    Δ W hW β a b z hp hcomm hne hpcentral
  exact ScalarFieldDegreeBound.prime_sub_one_mul_finrank_le
    (((groupCommutator a b : Δ) : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F)
    W hp hz hg

/-- The source's quotient bound for a finite original matrix subgroup.
The premises concern actual restrictions, not an abstract extraspecial
group, and the primitive-root hypothesis of the arithmetic lemma is
discharged here. The quotient requires positive actual dimension. -/
theorem scalar_prime_bound_of_restricted_commutator
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) [Finite Δ]
    (W : Submodule ℂ (ι → ℂ)) (hW : IsInvariant Δ W)
    (β : Module.Basis κ ℂ W) (a b : Δ) (z : ℂˣ) {p : ℕ}
    (hp : p.Prime) (hd : 0 < Module.finrank ℂ W)
    (hcomm : groupCommutator (restrictedMatrixUnits Δ W hW β a)
      (restrictedMatrixUnits Δ W hW β b) = scalarMatrixUnit z)
    (hne : groupCommutator (restrictedMatrixUnits Δ W hW β a)
      (restrictedMatrixUnits Δ W hW β b) ≠ 1)
    (hpcentral : ∃ c : ℂˣ, (restrictedMatrixUnits Δ W hW β a) ^ p =
      scalarMatrixUnit c) :
    IsPrimitiveRoot (z : ℂ) p ∧
      (p : ℚ) - 1 ≤ (Module.finrank ℚ F : ℚ) * (Fintype.card ι : ℚ) /
        (Module.finrank ℂ W : ℚ) := by
  obtain ⟨hz, hg⟩ := primitive_and_original_commutator_scalar
    Δ W hW β a b z hp hcomm hne hpcentral
  exact ⟨hz, scalar_prime_bound_of_primitive_witness Δ W hp hz hd
    ⟨groupCommutator a b, hg⟩⟩

end ComplexCommutator

section CanonicalBasis

variable {F ι : Type*} [Field F] [CharZero F] [Algebra F ℂ]
variable [IsScalarTower ℚ F ℂ] [FiniteDimensional ℚ F]
variable [Fintype ι] [DecidableEq ι]

/-- A basis need not be supplied: use the finite basis of the actual W.
Positive dimension supplies a nonempty coordinate index, as required for
injectivity of the scalar-matrix embedding. -/
theorem scalar_prime_bound_of_finiteBasis_commutator
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) [Finite Δ]
    (W : Submodule ℂ (ι → ℂ)) (hW : IsInvariant Δ W)
    (a b : Δ) (z : ℂˣ) {p : ℕ} (hp : p.Prime)
    (hd : 0 < Module.finrank ℂ W)
    (hcomm : groupCommutator (finiteBasisRepresentation Δ W hW a)
      (finiteBasisRepresentation Δ W hW b) = scalarMatrixUnit z)
    (hne : groupCommutator (finiteBasisRepresentation Δ W hW a)
      (finiteBasisRepresentation Δ W hW b) ≠ 1)
    (hpcentral : ∃ c : ℂˣ, (finiteBasisRepresentation Δ W hW a) ^ p =
      scalarMatrixUnit c) :
    IsPrimitiveRoot (z : ℂ) p ∧
      (p : ℚ) - 1 ≤ (Module.finrank ℚ F : ℚ) * (Fintype.card ι : ℚ) /
        (Module.finrank ℂ W : ℚ) := by
  letI : Nonempty (Fin (Module.finrank ℂ W)) := ⟨⟨0, hd⟩⟩
  exact scalar_prime_bound_of_restricted_commutator Δ W hW
    (Module.finBasis ℂ W) a b z hp hd hcomm hne hpcentral

end CanonicalBasis

end

end AdditiveDichotomyRebuild.ScalarRestrictionBridge
