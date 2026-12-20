import AdditiveDichotomyRebuild.NativeParityOrthogonalGraph
import AdditiveDichotomyRebuild.SmallMomentIrreducibility
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! The cross tensor action and the actual off-diagonal action have
equal commutant dimensions, by the finite character pairing. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open NativeExtraspecialOperatorBasis NativeParityOrthogonalGraph
open FiniteMomentCommutant SmallMomentIrreducibility Representation
open scoped BigOperators Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]

/-- Literal matrices of the cross tensor action of the two sector units. -/
def crossTensorUnits (u v : Γ →* MatUnit ι) : Γ →* MatUnit (ι × ι) where
  toFun g := Matrix.GeneralLinearGroup.kronecker (u g) (v g)
  map_one' := by
    apply Units.ext
    change (u 1 : Mat ι) ⊗ₖ (v 1 : Mat ι) = 1
    simp only [map_one, Units.val_one, Matrix.one_kronecker_one]
  map_mul' g h := by
    apply Units.ext
    change (u (g*h) : Mat ι) ⊗ₖ (v (g*h) : Mat ι) =
      ((u g : Mat ι) ⊗ₖ (v g : Mat ι)) * ((u h : Mat ι) ⊗ₖ (v h : Mat ι))
    simp only [map_mul, Units.val_mul, Matrix.mul_kronecker_mul]

@[simp] theorem crossTensorUnits_val (u v : Γ →* MatUnit ι) (g : Γ) :
    (crossTensorUnits u v g : Mat (ι × ι)) = (u g : Mat ι) ⊗ₖ (v g : Mat ι) := rfl

private theorem crossTensor_character (u v : Γ →* MatUnit ι) (g : Γ) :
    (matrixRepresentation (crossTensorUnits u v)).character g =
      Matrix.trace (u g : Mat ι) * Matrix.trace (v g : Mat ι) := by
  rw [matrixRepresentation_character]
  exact Matrix.trace_kronecker _ _

/-- The actual mixed matrix action is the ordinary action on linear maps
in the same finite coordinate bases. -/
def offDiagonalEquiv_linHom (u v : Γ →* MatUnit ι) :
    (offDiagonal u v).Equiv (linHom (matrixRepresentation v) (matrixRepresentation u)) :=
  Representation.Equiv.mk Matrix.toLin' fun g => by
    apply LinearMap.ext
    intro A
    change Matrix.toLin' ((u g : Mat ι) * A * (↑(v g)⁻¹ : Mat ι)) =
      (Matrix.toLin' (u g : Mat ι)).comp
        ((Matrix.toLin' A).comp (Matrix.toLin' (v g⁻¹ : Mat ι)))
    simp only [map_inv, Matrix.toLin'_mul, LinearMap.comp_assoc]

private theorem offDiagonal_character (u v : Γ →* MatUnit ι) (g : Γ) :
    (offDiagonal u v).character g =
      Matrix.trace (v g⁻¹ : Mat ι) * Matrix.trace (u g : Mat ι) := by
  rw [Representation.char_iso (offDiagonalEquiv_linHom u v), Representation.char_linHom,
    matrixRepresentation_character, matrixRepresentation_character]
  rfl

private theorem character_pairing_finrank [Fintype Γ] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V) :
    (Fintype.card Γ : ℂ)⁻¹ * (∑ g, ρ.character g * ρ.character g⁻¹) =
      (Module.finrank ℂ (commutant ρ) : ℂ) := by
  simpa only [commutant, conjugation, Representation.char_linHom, mul_comm] using
    mean_character_eq_finrank (conjugation ρ)

/-- Changing one tensor factor to its dual preserves the dimension of the
actual commutant. Here the dualized action is written as a mixed matrix
action. The equality uses the trace pairing at g and its inverse. -/
theorem finrank_offDiagonal_commutant_eq_crossTensor [Fintype Γ] (u v : Γ →* MatUnit ι) :
    Module.finrank ℂ (commutant (offDiagonal u v)) =
      Module.finrank ℂ (commutant (matrixRepresentation (crossTensorUnits u v))) := by
  have he :
      (Module.finrank ℂ (commutant (offDiagonal u v)) : ℂ) =
        (Module.finrank ℂ (commutant (matrixRepresentation (crossTensorUnits u v))) : ℂ) := by
    rw [← character_pairing_finrank, ← character_pairing_finrank]
    apply congrArg ((Fintype.card Γ : ℂ)⁻¹ * ·)
    apply Finset.sum_congr rfl
    intro g _
    simp only [offDiagonal_character, crossTensor_character, inv_inv]
    ring
  exact_mod_cast he

/-- A scalar matrix commutant is a one-dimensional commutant in the
corresponding coordinate representation. -/
theorem finrank_matrix_commutant_eq_one_of_scalars
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (ρ : Γ →* MatUnit κ)
    (h : ∀ T : Mat κ, (∀ g, Commute T (ρ g : Mat κ)) → ∃ c : ℂ, T = c • 1) :
    Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 1 := by
  let I : Module.End ℂ (κ → ℂ) := LinearMap.id
  have hI : I ∈ commutant (matrixRepresentation ρ) := by
    apply (mem_commutant_iff _ _).2
    intro g
    simp [I]
  have hle : commutant (matrixRepresentation ρ) ≤ ℂ ∙ I := by
    intro A hA
    let M : Mat κ := LinearMap.toMatrix' A
    have hM : Matrix.toLin' M = A := Matrix.toLin'_toMatrix' _
    have hc (g : Γ) : Commute M (ρ g : Mat κ) := by
      change M * (ρ g : Mat κ) = (ρ g : Mat κ) * M
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, hM]
      exact (mem_commutant_iff _ _).mp hA g
    obtain ⟨c, hscalar⟩ := h M hc
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, ?_⟩
    calc
      c • I = Matrix.toLin' (c • (1 : Mat κ)) := by simp [I]
      _ = Matrix.toLin' M := congrArg Matrix.toLin' hscalar.symm
      _ = A := hM
  have he : commutant (matrixRepresentation ρ) = ℂ ∙ I :=
    le_antisymm hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hI))
  rw [he, finrank_span_singleton (by exact one_ne_zero : I ≠ 0)]

/-- A scalar commutant on the cross tensor block forces the actual
off-diagonal representation to be irreducible. -/
theorem offDiagonal_irreducible_of_scalar_cross_tensor_commutant [Fintype Γ] [Nonempty ι]
    (u v : Γ →* MatUnit ι)
    (hcross : ∀ T : Mat (ι × ι),
      (∀ g, Commute T ((u g : Mat ι) ⊗ₖ (v g : Mat ι))) → ∃ c : ℂ, T = c • 1) :
    IsIrreducible (offDiagonal u v) := by
  apply isIrreducible_of_finrank_commutant_eq_one
  rw [finrank_offDiagonal_commutant_eq_crossTensor]
  exact finrank_matrix_commutant_eq_one_of_scalars (crossTensorUnits u v) hcross

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
