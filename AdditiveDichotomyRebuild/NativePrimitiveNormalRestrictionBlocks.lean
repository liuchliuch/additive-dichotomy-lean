import AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionTypes
import AdditiveDichotomyRebuild.NativeNormalPRestrictionCoordinates
import AdditiveDichotomyRebuild.NativeDesignPrimitivity

/-! Actual ordinary coordinates of a semisimple normal restriction. Every
nonzero matrix block is a twisted intertwiner, so normality permutes the
actual irreducible-type labels in these coordinates. -/
namespace AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionBlocks
open Representation FiniteMultiplicityEvaluation NativePrimitiveNormalRestrictionTypes
open NativeFiniteIrreducibleTypes NativeNormalPRestrictionCoordinates NativeDesignPrimitivity
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {G V J : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
variable (P : Subgroup G) [P.Normal] [Fintype P]
variable [Fintype J] [DecidableEq J] {W : J → Type*}
  [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
variable (ρ : Representation ℂ G V) (τ : ∀ j, Representation ℂ P (W j))
variable (E : Representation.Equiv (ρ.comp P.subtype) (piRepresentation τ))

def normalTwist (g : G) : P ≃* P := (MulAut.conjNormal (H := P) g).symm

/-- Literal action of the original group in the actual decomposition. -/
def piAction (g : G) : Module.End ℂ (∀ j, W j) :=
  E.toLinearEquiv.toLinearMap.comp ((ρ g).comp E.symm.toLinearEquiv.toLinearMap)

/-- Literal coordinate projection of the action on one simple summand. -/
def actionBlock (g : G) (i j : J) : W j →ₗ[ℂ] W i :=
  (LinearMap.proj i).comp ((piAction P ρ τ E g).comp (LinearMap.single ℂ W j))

theorem equiv_apply (p : P) (v : V) : E (ρ p.val v) = piRepresentation τ p (E v) :=
  congrArg (fun f : V →ₗ[ℂ] (∀ j, W j) => f v) (E.isIntertwining' p)

theorem equiv_symm_apply (p : P) (v : ∀ j, W j) :
    ρ p.val (E.symm v) = E.symm (piRepresentation τ p v) := by
  apply E.injective
  change E (ρ p.val (E.symm v)) = E (E.symm (piRepresentation τ p v))
  rw [equiv_apply,Representation.Equiv.apply_symm_apply,Representation.Equiv.apply_symm_apply]

/-- Normality gives the actual twisted intertwining equation. -/
def blockIntertwiner (g : G) (i j : J) :
    IntertwiningMap ((τ j).comp (normalTwist P g).toMonoidHom) (τ i) where
  toLinearMap := actionBlock P ρ τ E g i j
  isIntertwining' p := by
    apply LinearMap.ext
    intro x
    have hs : Pi.single j (τ j (normalTwist P g p) x) =
        piRepresentation τ (normalTwist P g p) (Pi.single j x) := by
      ext k
      by_cases h : k = j
      · subst k; simp [piRepresentation]
      · simp [piRepresentation,Pi.single_eq_of_ne h]
    have hc (v : V) : ρ g (ρ (normalTwist P g p).val v) = ρ p.val (ρ g v) := by
      have hg : g * (normalTwist P g p).val = p.val * g := by
        simp [normalTwist,MulAut.conjNormal_symm_apply,mul_assoc]
      simpa only [map_mul,Module.End.mul_apply] using congrArg (fun a => ρ a v) hg
    change (E (ρ g (E.symm (Pi.single j (τ j (normalTwist P g p) x))))) i =
      τ i p ((E (ρ g (E.symm (Pi.single j x)))) i)
    rw [hs,← equiv_symm_apply,hc,equiv_apply]
    rfl

variable [∀ j, IsIrreducible (τ j)]

theorem actionBlock_eq_zero (g : G) (i j : J)
    (hne : typeOf (τ i) ≠ typePermutation (normalTwist P g) (typeOf (τ j))) :
    actionBlock P ρ τ E g i j = 0 := by
  by_contra h
  have hf : blockIntertwiner P ρ τ E g i j ≠ 0 := by
    intro hf
    exact h (congrArg IntertwiningMap.toLinearMap hf)
  exact hne (type_eq_of_nonzero_twisted_intertwiner (τ j) (τ i)
    (normalTwist P g) (blockIntertwiner P ρ τ E g i j) hf)

variable [∀ j, FiniteDimensional ℂ (W j)]
abbrev CoordinateIndex := Σ j : J, Fin (Module.finrank ℂ (W j))

def decompositionBasis : Module.Basis (CoordinateIndex (W := W)) ℂ V :=
  (Pi.basis (fun j => Module.finBasis ℂ (W j))).map E.toLinearEquiv.symm

def ambientMatrices : G →* (Matrix (CoordinateIndex (W := W)) (CoordinateIndex (W := W)) ℂ)ˣ :=
  coordinateMatrices ρ (decompositionBasis P ρ τ E)

def ambientCoordinateEquiv : Representation.Equiv
    (FiniteMomentCommutant.matrixRepresentation (ambientMatrices P ρ τ E)) ρ :=
  basisCoordinateEquiv ρ (decompositionBasis P ρ τ E)

def coordinateLabel (i : CoordinateIndex (W := W)) : TypeIndex P := typeOf (τ i.1)

local instance : DecidableEq (TypeIndex P) := Classical.decEq _

/-- The actual irreducible class labels are permuted by each original
group element in the internally chosen ordinary basis. -/
theorem maps_type_blocks (g : G) :
    MapsBlocks (FiniteMomentCommutant.matrixValue (ambientMatrices P ρ τ E) g)
      (coordinateLabel P τ) (typePermutation (normalTwist P g)) := by
  apply (mapsBlocks_iff_support _ _ _).mpr
  intro i j hne
  have hb := actionBlock_eq_zero P ρ τ E g i.1 j.1 hne
  have hv := LinearMap.congr_fun hb ((Module.finBasis ℂ (W j.1)) j.2)
  change (E (ρ g (E.symm (Pi.single j.1 ((Module.finBasis ℂ (W j.1)) j.2))))) i.1 = 0 at hv
  change LinearMap.toMatrix (decompositionBasis P ρ τ E) (decompositionBasis P ρ τ E)
    (ρ g) i j = 0
  rw [LinearMap.toMatrix_apply]
  simp only [decompositionBasis,Module.Basis.map_apply,Module.Basis.map_repr,
    LinearEquiv.symm_symm,Pi.basis_apply]
  change (Module.finBasis ℂ (W i.1)).repr
    ((E (ρ g (E.symm (Pi.single j.1 ((Module.finBasis ℂ (W j.1)) j.2))))) i.1) i.2 = 0
  rw [hv,map_zero]
  rfl

end
end AdditiveDichotomyRebuild.NativePrimitiveNormalRestrictionBlocks
