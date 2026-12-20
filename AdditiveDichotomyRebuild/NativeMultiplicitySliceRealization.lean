import AdditiveDichotomyRebuild.NativeMultiplicityOccurrence
import AdditiveDichotomyRebuild.NativeIrreducibleSliceCoordinates

/-!
# Actual multiplicity spaces as physical invariant slices

Evaluation on a nonzero vector of an irreducible finite-lift type is injective.
Its physical range realizes the actual Hom-space multiplicity representation
inside the canonical native bulk, with no chosen embedding assumption.
-/
namespace AdditiveDichotomyRebuild.NativeMultiplicitySliceRealization

open GateSemantics ProjectiveTower TensorSquareReduction Representation
open NativeUnaryBootstrapAssembly NativeMultiplicityOccurrence CanonicalNativeBulk
open MultiplicityDeficitBounds NativeIrreducibleSliceCoordinates
open scoped MonoidAlgebra

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance physicalHilbertInner (n : ℕ) :
    InnerProductSpace ℂ (EuclideanSpace ℂ (Bits n)) :=
  PiLp.innerProductSpace (fun _ : Bits n => ℂ)

/-- An injective equivariant map identifies its source with its actual range. -/
def intertwinerRangeEquiv {Γ X Y : Type*} [Group Γ]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ Γ X} {σ : Representation ℂ Γ Y}
    (f : IntertwiningMap ρ σ) (hf : Function.Injective f) :
    Representation.Equiv ρ f.range.toRepresentation where
  toLinearEquiv := LinearEquiv.ofInjective f.toLinearMap hf
  isIntertwining' g := by
    ext x
    exact congrArg (fun F : X →ₗ[ℂ] Y => F x) (f.isIntertwining' g)

/-- Representation equivalence transfers actual irreducibility. -/
theorem irreducible_of_equiv {Γ X Y : Type*} [Group Γ]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ Γ X} {σ : Representation ℂ Γ Y}
    (e : Representation.Equiv ρ σ) [IsIrreducible ρ] : IsIrreducible σ := by
  apply (irreducible_iff_isSimpleModule_asModule _).mpr
  let f := IntertwiningMap.equivLinearMapAsModule σ ρ e.symm.toIntertwiningMap
  apply IsSimpleModule.congr (N := ρ.asModule)
  exact
    { toFun := e.toLinearEquiv.symm
      invFun := e.toLinearEquiv
      left_inv := e.toLinearEquiv.right_inv
      right_inv := e.toLinearEquiv.left_inv
      map_add' := e.toLinearEquiv.symm.map_add
      map_smul' := f.map_smul }

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
  (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (κ : ℝ) (τ : Representation ℂ (characterLift G hf hm) V) (n : ℕ)

/-- Evaluation is a Γ-intertwiner into the literal physical register. -/
def physicalEvaluation (v : V) :
    IntertwiningMap (multiplicity G hf hm hexact κ τ n) (physicalRepresentation G n) where
  toLinearMap := (bulk G κ n).subtype.comp (evaluation τ (bulkLift G hf hm hexact κ n) v)
  isIntertwining' g := by
    ext f
    rfl

theorem physicalEvaluation_injective [IsIrreducible τ] {v : V} (hv : v ≠ 0) :
    Function.Injective (physicalEvaluation G hf hm hexact κ τ n v) :=
  Subtype.val_injective.comp (evaluation_injective τ (bulkLift G hf hm hexact κ n) hv)

/-- The invariant physical slice is the actual image of evaluation. -/
def physicalSlice (v : V) : Subrepresentation (physicalRepresentation G n) :=
  (physicalEvaluation G hf hm hexact κ τ n v).range

theorem physicalSlice_le_bulk (v : V) :
    physicalSlice G hf hm hexact κ τ n v ≤ bulkSubrepresentation G κ n := by
  rintro x ⟨f, rfl⟩
  exact (f v).property

/-- The original multiplicity module is equivariantly equivalent to its
physical slice; a supplied abstract representation is not substituted. -/
def physicalSliceEquiv [IsIrreducible τ] {v : V} (hv : v ≠ 0) :
    Representation.Equiv (multiplicity G hf hm hexact κ τ n)
      (physicalSlice G hf hm hexact κ τ n v).toRepresentation :=
  intertwinerRangeEquiv (physicalEvaluation G hf hm hexact κ τ n v)
    (physicalEvaluation_injective G hf hm hexact κ τ n hv)

theorem physicalSlice_irreducible [IsIrreducible τ]
    [IsIrreducible (multiplicity G hf hm hexact κ τ n)] {v : V} (hv : v ≠ 0) :
    IsIrreducible (physicalSlice G hf hm hexact κ τ n v).toRepresentation :=
  irreducible_of_equiv (physicalSliceEquiv G hf hm hexact κ τ n hv)

/-- The internally selected unitary matrix action on this physical slice is
an actual coordinate realization of the original multiplicity Γ-module. -/
def multiplicityCoordinateEquiv [IsIrreducible τ] {v : V} (hv : v ≠ 0) :
    Representation.Equiv
      (MultiplicityBellForms.representation
        (nativeSliceRepresentation (physicalSlice G hf hm hexact κ τ n v)))
      (multiplicity G hf hm hexact κ τ n) :=
  (NativeIrreducibleCoordinateTransport.coordinateEquiv
    (physicalSlice G hf hm hexact κ τ n v).toRepresentation
    (NativeIrreducibleCoordinateTransport.subrepresentation_unitary
      (physicalRepresentation G n) (physicalRepresentation_isUnitary G n)
      (physicalSlice G hf hm hexact κ τ n v))
    (sliceBasis (physicalSlice G hf hm hexact κ τ n v))).trans
      (physicalSliceEquiv G hf hm hexact κ τ n hv).symm

end
end AdditiveDichotomyRebuild.NativeMultiplicitySliceRealization
