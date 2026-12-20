import AdditiveDichotomyRebuild.PerfectProjectiveCentralizer
import AdditiveDichotomyRebuild.FiniteFormExtension

/-!
# Scalar commutators under changes of lift and basis

Multiplying either lift by a central scalar leaves the commutator unchanged.
Simultaneous conjugation preserves a scalar commutator, so the same scalar
occurs for any projectively equivalent lifts in the new basis.
-/

namespace AdditiveDichotomyRebuild.ScalarCommutatorInvariance

open PerfectProjectiveCentralizer

section Group
variable {G : Type*} [Group G]

theorem central_twist_conjugation (c a b : G)
    (hc : ∀ g : G, c * g = g * c) :
    (c * a) * b * (c * a)⁻¹ = a * b * a⁻¹ := by
  calc
    (c * a) * b * (c * a)⁻¹ = c * (a * b * a⁻¹) * c⁻¹ := by group
    _ = (a * b * a⁻¹) * c * c⁻¹ := by rw [hc (a * b * a⁻¹)]
    _ = a * b * a⁻¹ := by group

theorem commutator_central_twists (c d a b : G)
    (hc : ∀ g : G, c * g = g * c)
    (hd : ∀ g : G, d * g = g * d) :
    groupCommutator (c * a) (d * b) = groupCommutator a b := by
  unfold groupCommutator
  rw [central_twist_conjugation c a (d * b) hc]
  calc
    a * (d * b) * a⁻¹ * (d * b)⁻¹ =
        (a * d) * b * a⁻¹ * (b⁻¹ * d⁻¹) := by group
    _ = (d * a) * b * a⁻¹ * (b⁻¹ * d⁻¹) := by rw [← hd a]
    _ = d * (a * b * a⁻¹ * b⁻¹) * d⁻¹ := by group
    _ = (a * b * a⁻¹ * b⁻¹) * d * d⁻¹ := by
      rw [hd (a * b * a⁻¹ * b⁻¹)]
    _ = a * b * a⁻¹ * b⁻¹ := by group

theorem commutator_conjugates (t a b : G) :
    groupCommutator (t * a * t⁻¹) (t * b * t⁻¹) =
      t * groupCommutator a b * t⁻¹ := by
  unfold groupCommutator
  group

end Group

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open FormConventionBridge

abbrev MatUnit := (Matrix ι ι ℂ)ˣ

theorem matrix_commutator_scalar_twists (c d : ℂˣ) (A B : MatUnit (ι := ι)) :
    groupCommutator (scalarMatrixUnit c * A) (scalarMatrixUnit d * B) =
      groupCommutator A B := by
  exact commutator_central_twists _ _ A B
    (fun u => scalarMatrixUnit_commute c u)
    (fun u => scalarMatrixUnit_commute d u)

/-- Independently changing the scalar representatives preserves the literal
matrix commutator, not only its projective class. -/
theorem matrix_commutator_eq_of_projectivelyEquivalent
    {A A' B B' : MatUnit (ι := ι)}
    (hA : FiniteFormExtension.ProjectivelyEquivalent A' A)
    (hB : FiniteFormExtension.ProjectivelyEquivalent B' B) :
    groupCommutator A' B' = groupCommutator A B := by
  rcases hA with ⟨c, rfl⟩
  rcases hB with ⟨d, rfl⟩
  exact matrix_commutator_scalar_twists c d A B

/-- An actual scalar commutator witness is unchanged by scalar choices and
one simultaneous basis conjugation. Primitivity of z, if proved separately,
is therefore preserved as a scalar identity for the original matrices.
This does not claim that scalar-rescaled or conjugated matrices remain over
the original field of definition. -/
theorem scalar_witness_survives_projective_conjugates
    (A B t : MatUnit (ι := ι)) (c d z : ℂˣ)
    (hcomm : groupCommutator A B = scalarMatrixUnit z) :
    groupCommutator (scalarMatrixUnit c * (t * A * t⁻¹))
      (scalarMatrixUnit d * (t * B * t⁻¹)) = scalarMatrixUnit z := by
  rw [matrix_commutator_scalar_twists, commutator_conjugates, hcomm]
  calc
    t * scalarMatrixUnit z * t⁻¹ = scalarMatrixUnit z * t * t⁻¹ := by
      rw [← scalarMatrixUnit_commute z t]
    _ = scalarMatrixUnit z := by group

end

end AdditiveDichotomyRebuild.ScalarCommutatorInvariance
