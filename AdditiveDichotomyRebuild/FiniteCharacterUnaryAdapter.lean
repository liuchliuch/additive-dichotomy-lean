import AdditiveDichotomyRebuild.FiniteCharacterLiftTransport
import AdditiveDichotomyRebuild.UnarySymmetryGroups

/-!
# Character multiplicities for the unary symmetry group

For a finite lift L satisfying `L.map projectivize = K G`, the
equivalence between the two realizations of U(2) identifies their
scalar subgroups. The induced equivalence on projective images gives
the factor `Nat.card (K G)` in the denominator of the leading term.
-/

namespace AdditiveDichotomyRebuild.FiniteCharacterUnaryAdapter

open GateSemantics FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open FiniteCharacterConjugation FiniteCharacterLiftTransport

noncomputable section

/-- The equivalence between the two presentations of U2 preserves
every complex matrix entry in both directions. -/
def unaryUnitaryEquiv : FiniteCharacterAsymptotics.U2 ≃* UnarySymmetryGroups.U2 :=
  unitaryUnitsEquiv

@[simp] theorem unaryUnitaryEquiv_matrix (a : FiniteCharacterAsymptotics.U2) :
    UnarySymmetryGroups.matrix (unaryUnitaryEquiv a) = matrix a := rfl

@[simp] theorem unaryUnitaryEquiv_symm_matrix (a : UnarySymmetryGroups.U2) :
    matrix (unaryUnitaryEquiv.symm a) = UnarySymmetryGroups.matrix a := rfl

/-- These are exactly the ambient scalar matrices in both wrappers. -/
theorem ambientScalars_map_eq :
    ambientScalars.map unaryUnitaryEquiv.toMonoidHom = UnarySymmetryGroups.scalarUnitaries := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro ha
    exact ⟨unaryUnitaryEquiv.symm a, ha, unaryUnitaryEquiv.apply_symm_apply a⟩

/-- The actual ambient projective quotients are identified, not merely their cardinalities. -/
def unaryProjectiveEquiv :
    (FiniteCharacterAsymptotics.U2 ⧸ ambientScalars) ≃* UnarySymmetryGroups.PU2 :=
  projectiveEquiv UnarySymmetryGroups.scalarUnitaries unaryUnitaryEquiv ambientScalars_map_eq

@[simp] theorem unaryProjectiveEquiv_mk (a : FiniteCharacterAsymptotics.U2) :
    unaryProjectiveEquiv (QuotientGroup.mk' ambientScalars a) =
      UnarySymmetryGroups.projectivize (unaryUnitaryEquiv a) := rfl

/-- Pull back the given ordinary finite lift, retaining precisely its matrices. -/
def pullbackLift (L : Subgroup UnarySymmetryGroups.U2) :
    Subgroup FiniteCharacterAsymptotics.U2 := L.comap unaryUnitaryEquiv.toMonoidHom

/-- The original ordinary lift itself, not an unrelated abstract finite group. -/
def pullbackLiftEquiv (L : Subgroup UnarySymmetryGroups.U2) : pullbackLift L ≃* L where
  toFun a := ⟨unaryUnitaryEquiv a.val, a.property⟩
  invFun a := ⟨unaryUnitaryEquiv.symm a.val, by
    change unaryUnitaryEquiv (unaryUnitaryEquiv.symm a.val) ∈ L
    simpa using a.property⟩
  left_inv a := by apply Subtype.ext; exact unaryUnitaryEquiv.symm_apply_apply a.val
  right_inv a := by apply Subtype.ext; exact unaryUnitaryEquiv.apply_symm_apply a.val
  map_mul' a b := by apply Subtype.ext; exact map_mul unaryUnitaryEquiv a.val b.val

noncomputable instance pullbackLiftFintype (L : Subgroup UnarySymmetryGroups.U2) [Fintype L] :
    Fintype (pullbackLift L) :=
  Fintype.ofEquiv L (pullbackLiftEquiv L).symm.toEquiv

/-- Exact projective-image identification under the source's actual finite-lift hypothesis. -/
def projectiveImageEquivK (G : GateLibrary) (L : Subgroup UnarySymmetryGroups.U2)
    (hL : L.map UnarySymmetryGroups.projectivize = UnarySymmetryGroups.K G) :
    projectiveImage (pullbackLift L) ≃* UnarySymmetryGroups.K G :=
  liftedProjectiveImageEquiv UnarySymmetryGroups.scalarUnitaries unaryUnitaryEquiv
    ambientScalars_map_eq L (UnarySymmetryGroups.K G) hL

theorem projectiveImage_card_K (G : GateLibrary) (L : Subgroup UnarySymmetryGroups.U2)
    (hL : L.map UnarySymmetryGroups.projectivize = UnarySymmetryGroups.K G) :
    Nat.card (projectiveImage (pullbackLift L)) = Nat.card (UnarySymmetryGroups.K G) :=
  Nat.card_congr (projectiveImageEquivK G L hL).toEquiv

/-- For a finite lift of `K G`, the character average equals the
multiplicity at every width. At allowed widths the leading coefficient
is the representation dimension divided by the order of `K G`. -/
theorem source_character_multiplicity_for_K
    (G : GateLibrary) (L : Subgroup UnarySymmetryGroups.U2) [Fintype L]
    (hL : L.map UnarySymmetryGroups.projectivize = UnarySymmetryGroups.K G)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (pullbackLift L) V) :
    (∀ n : ℕ, characterAverage τ n =
      (Module.finrank ℂ (multiplicitySpace τ n) : ℂ)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 ∧ 0 ≤ remainderConstant τ ∧
      ∀ n : ℕ, AllowedAt τ n →
        ‖(Module.finrank ℂ (multiplicitySpace τ n) : ℂ) -
          ((Module.finrank ℂ V : ℂ) / Nat.card (UnarySymmetryGroups.K G)) * 2 ^ n‖ ≤
          remainderConstant τ * ρ ^ n := by
  simpa only [projectiveImage_card_K G L hL] using
    source_character_multiplicity_asymptotic τ

end
end AdditiveDichotomyRebuild.FiniteCharacterUnaryAdapter
