import AdditiveDichotomyRebuild.ScalarRestrictionBridge

/-!
# A prime bound from a nondegenerate projective pairing

Let `Δ` be a finite matrix group over a number field `F` and `W` a nonzero
invariant complex subspace. Suppose a subgroup `S` of `Δ` maps onto a
nontrivial abelian group of exponent `p` for a prime `p`. The kernel must
consist precisely of the elements acting by scalars on `W`, and commutators
on `W` must realize the given nondegenerate pairing of the labels.

Lifting two labels with nontrivial pairing gives a group element acting on
`W` by a primitive `p`th root. The resulting bound
`(p - 1) * dim_ℂ W ≤ [F : ℚ] * |ι|` uses the original matrix field.
-/

namespace AdditiveDichotomyRebuild.ScalarPrimeClassificationInterface

open ScalarRestrictionBridge ScalarFieldDegreeBound
open PerfectProjectiveCentralizer FormConventionBridge

noncomputable section

variable {F ι P : Type*} [Field F] [CharZero F] [Algebra F ℂ]
variable [IsScalarTower ℚ F ℂ] [FiniteDimensional ℚ F]
variable [Fintype ι] [DecidableEq ι] [CommGroup P] [Nontrivial P]

/-- Nondegeneracy and nontriviality of the projective label group produce
an actual pair of source lifts with nontrivial pairing. The projective
exponent then makes the first lifted `p`th power scalar. -/
theorem exists_actual_primitive_scalar_of_projective_pairing
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F))
    (W : Submodule ℂ (ι → ℂ)) (hW : IsInvariant Δ W)
    (hd : 0 < Module.finrank ℂ W)
    (S : Subgroup Δ) (q : S →* P) (hq : Function.Surjective q)
    (pairing : P →* P →* ℂˣ)
    (hnondegenerate : ∀ x : P, (∀ y : P, pairing x y = 1) → x = 1)
    {p : ℕ} (hp : p.Prime) (hexponent : ∀ x : P, x ^ p = 1)
    (hscalarKernel : ∀ a : S, q a = 1 ↔ ∃ c : ℂˣ,
      finiteBasisRepresentation Δ W hW (a : Δ) = scalarMatrixUnit c)
    (hpairing : ∀ a b : S,
      groupCommutator (finiteBasisRepresentation Δ W hW (a : Δ))
        (finiteBasisRepresentation Δ W hW (b : Δ)) =
          scalarMatrixUnit (pairing (q a) (q b))) :
    ∃ z : ℂˣ, IsPrimitiveRoot (z : ℂ) p ∧
      ∃ g : Δ, ∀ w : W,
        ((((g : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F).map
          (algebraMap F ℂ)).mulVecLin) (w : ι → ℂ) =
            (z : ℂ) • (w : ι → ℂ) := by
  classical
  letI : Nonempty (Fin (Module.finrank ℂ W)) := ⟨⟨0, hd⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : P)
  have hnot : ¬ ∀ y : P, pairing x y = 1 := fun h => hx (hnondegenerate x h)
  obtain ⟨y, hy⟩ := not_forall.mp hnot
  obtain ⟨a, ha⟩ := hq x
  obtain ⟨b, hb⟩ := hq y
  have hcomm : groupCommutator (finiteBasisRepresentation Δ W hW (a : Δ))
      (finiteBasisRepresentation Δ W hW (b : Δ)) = scalarMatrixUnit (pairing x y) := by
    simpa only [ha, hb] using hpairing a b
  have hne : groupCommutator (finiteBasisRepresentation Δ W hW (a : Δ))
      (finiteBasisRepresentation Δ W hW (b : Δ)) ≠ 1 := by
    intro h
    apply hy
    apply ScalarCommutatorPrimeWitness.matrixScalarHom_injective
      (ι := Fin (Module.finrank ℂ W))
    change scalarMatrixUnit (pairing x y) = scalarMatrixUnit 1
    rw [← hcomm, h]
    exact (ScalarCommutatorPrimeWitness.matrixScalarHom
      (ι := Fin (Module.finrank ℂ W))).map_one.symm
  have hpcentral : ∃ c : ℂˣ,
      (finiteBasisRepresentation Δ W hW (a : Δ)) ^ p = scalarMatrixUnit c := by
    have hqa : q (a ^ p) = 1 := by rw [map_pow, hexponent]
    obtain ⟨c, hc⟩ := (hscalarKernel (a ^ p)).mp hqa
    refine ⟨c, ?_⟩
    simpa only [Subgroup.coe_pow, map_pow] using hc
  obtain ⟨hz, hg⟩ := primitive_and_original_commutator_scalar Δ W hW
    (Module.finBasis ℂ W) (a : Δ) (b : Δ) (pairing x y) hp hcomm hne hpcentral
  exact ⟨pairing x y, hz, groupCommutator (a : Δ) (b : Δ), hg⟩

/-- The scalar-prime inequality in integer and rational forms,
assuming the classification data `S`, `q` and the nondegenerate
commutator pairing. -/
theorem scalar_prime_bound_of_projective_pairing
    (Δ : Subgroup (Matrix.GeneralLinearGroup ι F)) [Finite Δ]
    (W : Submodule ℂ (ι → ℂ)) (hW : IsInvariant Δ W)
    (hd : 0 < Module.finrank ℂ W)
    (S : Subgroup Δ) (q : S →* P) (hq : Function.Surjective q)
    (pairing : P →* P →* ℂˣ)
    (hnondegenerate : ∀ x : P, (∀ y : P, pairing x y = 1) → x = 1)
    {p : ℕ} (hp : p.Prime) (hexponent : ∀ x : P, x ^ p = 1)
    (hscalarKernel : ∀ a : S, q a = 1 ↔ ∃ c : ℂˣ,
      finiteBasisRepresentation Δ W hW (a : Δ) = scalarMatrixUnit c)
    (hpairing : ∀ a b : S,
      groupCommutator (finiteBasisRepresentation Δ W hW (a : Δ))
        (finiteBasisRepresentation Δ W hW (b : Δ)) =
          scalarMatrixUnit (pairing (q a) (q b))) :
    (p - 1) * Module.finrank ℂ W ≤ Module.finrank ℚ F * Fintype.card ι ∧
      (p : ℚ) - 1 ≤ (Module.finrank ℚ F : ℚ) * (Fintype.card ι : ℚ) /
        (Module.finrank ℂ W : ℚ) := by
  obtain ⟨z, hz, g, hg⟩ := exists_actual_primitive_scalar_of_projective_pairing
    Δ W hW hd S q hq pairing hnondegenerate hp hexponent hscalarKernel hpairing
  exact ⟨prime_sub_one_mul_finrank_le
      ((g : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F) W hp hz hg,
    scalar_prime_bound_of_primitive_witness Δ W hp hz hd ⟨g, hg⟩⟩

end

end AdditiveDichotomyRebuild.ScalarPrimeClassificationInterface
