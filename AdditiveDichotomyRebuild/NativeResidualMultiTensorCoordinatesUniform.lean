import AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesFinite
import AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesSites
import AdditiveDichotomyRebuild.NativeMultiTensorAlgebraNormalizerBasic

/-! Transport the one common tensor basis to the common simple-factor
degree and identify its literal sites with the full matrix site algebras. -/
namespace AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesUniform
open Representation FiniteMomentCommutant NativeNormalPRestrictionCoordinates
open NativeResidualMultiTensorCoordinatesSites
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

section Uniformize
variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  {P : ι → Type*} [∀ i, Group (P i)]
  [AddCommGroup V] [Module ℂ V]

/-- All coordinate objects are transported together along equality of
the local degrees, preserving the actual product-entry equation. -/
theorem uniformize_coordinates (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i = D)
    (ρ : Representation ℂ (∀ i, P i) V)
    (b : Module.Basis (∀ i, Fin (d i)) ℂ V)
    (τ : ∀ i, P i →* (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ)
    (hτ : ∀ i, IsIrreducible (matrixRepresentation (τ i)))
    (hm : ∀ g x y, LinearMap.toMatrix b b (ρ g) x y =
      ∏ i, (τ i (g i)).val (x i) (y i)) :
    ∃ b' : Module.Basis (ι → Fin D) ℂ V,
    ∃ τ' : ∀ i, P i →* (Matrix (Fin D) (Fin D) ℂ)ˣ,
      (∀ i, IsIrreducible (matrixRepresentation (τ' i))) ∧
      ∀ g x y, LinearMap.toMatrix b' b' (ρ g) x y =
        ∏ i, (τ' i (g i)).val (x i) (y i) := by
  have he : d = fun _ => D := funext hd
  subst d
  exact ⟨b,τ,hτ,hm⟩

/-- The uniform dependent-coordinate site is literally the matrix
embedding used by the generic tensor-algebra normalizer theorem. -/
theorem uniform_siteMatrix_eq (D : ℕ) (i : ι) (A : Matrix (Fin D) (Fin D) ℂ) :
    siteMatrix (fun _ : ι => D) i A =
      NativeMultiTensorAlgebraNormalizer.siteMatrix i A := by
  ext x y
  rw [NativeMultiTensorAlgebraNormalizer.siteMatrix_apply_ite]
  rfl

end Uniformize

section ActualSubgroups
variable {ι M V : Type*} [Fintype ι] [DecidableEq ι] [Group M]
  [AddCommGroup V] [Module ℂ V]

/-- This endpoint supplies the actual single-site action directly in the
normalizer's full site-matrix convention. -/
theorem uniformize_actual_coordinates
    (Q : ι → Subgroup M) (a : (∀ i, Q i) →* M)
    (ha : ∀ i (p : Q i), a (Pi.mulSingle i p) = p.val)
    (ρ : Representation ℂ M V)
    (d : ι → ℕ) (D : ℕ) (hd : ∀ i, d i = D)
    (b : Module.Basis (∀ i, Fin (d i)) ℂ V)
    (τ : ∀ i, Q i →* (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ)
    (hτ : ∀ i, IsIrreducible (matrixRepresentation (τ i)))
    (hm : ∀ g x y, LinearMap.toMatrix b b ((ρ.comp a) g) x y =
      ∏ i, (τ i (g i)).val (x i) (y i)) :
    ∃ b' : Module.Basis (ι → Fin D) ℂ V,
    ∃ τ' : ∀ i, Q i →* (Matrix (Fin D) (Fin D) ℂ)ˣ,
      (∀ i, IsIrreducible (matrixRepresentation (τ' i))) ∧
      (∀ g x y, LinearMap.toMatrix b' b' ((ρ.comp a) g) x y =
        ∏ i, (τ' i (g i)).val (x i) (y i)) ∧
      ∀ i (p : Q i), (coordinateMatrices ρ b' p.val).val =
        NativeMultiTensorAlgebraNormalizer.siteMatrix i (τ' i p).val := by
  obtain ⟨b',τ',hτ',hm'⟩ := uniformize_coordinates d D hd (ρ.comp a) b τ hτ hm
  refine ⟨b',τ',hτ',hm',?_⟩
  intro i p
  rw [actual_coordinates_single (fun _ : ι => D) Q a ha ρ b' τ' hm' i p,
    uniform_siteMatrix_eq]

end ActualSubgroups
end
end AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesUniform
