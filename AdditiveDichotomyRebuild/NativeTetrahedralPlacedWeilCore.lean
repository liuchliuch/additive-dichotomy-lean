import AdditiveDichotomyRebuild.NativeTetrahedralDoubledWeil
import AdditiveDichotomyRebuild.NativeTetrahedralBendingPhysical
import AdditiveDichotomyRebuild.NativeFlowPlacementFamilyTransport

/-! A canonical odd-width core obtained by conjugating the actual
one-spectator placement of the even-rank Weil core. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower FiniteMomentCommutant NativeFlowPlacementFamily
open NativeFreshAncillaComposition
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def appendBit {n : ℕ} (x : Bits n) (b : Bit) : Bits (n + 1) :=
  (splitLast n).symm (x,b)

private theorem appendBit_eq {n : ℕ} (x : Bits n) (b : Bit) :
    appendBit x b = Fin.append x (fun _ : Fin 1 => b) := rfl

private theorem splitLast_appendBit {n : ℕ} (x : Bits n) (b : Bit) :
    splitLast n (appendBit x b) = (x,b) :=
  (splitLast n).apply_symm_apply (x,b)

private theorem restrict_appendBit {n : ℕ} (x : Bits n) (b : Bit) :
    restrict (leadingPlacement n 1) (appendBit x b) = x := by
  rw [appendBit_eq]
  funext i
  exact Fin.append_left _ _ i

private theorem agreeOff_appendBit {n : ℕ} (y x : Bits n) (b c : Bit) :
    AgreeOff (leadingPlacement n 1) (appendBit y b) (appendBit x c) ↔ b = c := by
  rw [appendBit_eq,appendBit_eq]
  constructor
  · intro h
    have hoff : Fin.natAdd n (0 : Fin 1) ∉ Set.range (leadingPlacement n 1) := by
      rintro ⟨i,hi⟩
      have he := congrArg Fin.val hi
      simp [leadingPlacement] at he
      omega
    simpa only [Fin.append_right] using h _ hoff
  · rintro rfl i hi
    induction i using Fin.addCases with
    | left j => exact False.elim (hi ⟨j,rfl⟩)
    | right j => simp

private theorem place_appendBit {n : ℕ} (A : QubitMatrix n) (y x : Bits n) (b c : Bit) :
    place (leadingPlacement n 1) A (appendBit y b) (appendBit x c) =
      if b = c then A y x else 0 := by
  simp only [place,agreeOff_appendBit,restrict_appendBit]

private theorem placed_mulVec_appendBit {n : ℕ} (A : QubitMatrix n)
    (ψ : Bits (n + 1) → ℂ) (y : Bits n) (b : Bit) :
    (place (leadingPlacement n 1) A *ᵥ ψ) (appendBit y b) =
      (A *ᵥ fun x => ψ (appendBit x b)) y := by
  simp only [Matrix.mulVec,dotProduct]
  rw [← Equiv.sum_comp (splitLast n).symm, Fintype.sum_prod_type]
  change (∑ x : Bits n, ∑ c : Bit,
    place (leadingPlacement n 1) A (appendBit y b) (appendBit x c) * ψ (appendBit x c)) = _
  simp [place_appendBit,ite_mul]

private def spectatorEquiv (n : ℕ) :
    (Bits (n + 1) → ℂ) ≃ₗ[ℂ] (Bits n → ℂ) × (Bits n → ℂ) where
  toFun ψ := (fun x => ψ (appendBit x 0), fun x => ψ (appendBit x 1))
  invFun ψ x := if (splitLast n x).2 = 0 then ψ.1 (splitLast n x).1 else ψ.2 (splitLast n x).1
  left_inv ψ := by
    funext x
    obtain ⟨⟨y,b⟩,rfl⟩ := (splitLast n).symm.surjective x
    change (if (splitLast n (appendBit y b)).2 = 0 then
      ψ (appendBit (splitLast n (appendBit y b)).1 0) else
      ψ (appendBit (splitLast n (appendBit y b)).1 1)) = ψ (appendBit y b)
    rw [splitLast_appendBit]
    fin_cases b <;> simp
  right_inv ψ := by
    apply Prod.ext <;> funext x
    · change (if (splitLast n (appendBit x 0)).2 = 0 then ψ.1 (splitLast n (appendBit x 0)).1
        else ψ.2 (splitLast n (appendBit x 0)).1) = ψ.1 x
      rw [splitLast_appendBit]
      rfl
    · change (if (splitLast n (appendBit x 1)).2 = 0 then ψ.1 (splitLast n (appendBit x 1)).1
        else ψ.2 (splitLast n (appendBit x 1)).1) = ψ.2 x
      rw [splitLast_appendBit]
      rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def placedCoreEquiv {G : Type*} [Group G] {n : ℕ} (ρ : G →* AmbientGroup n) :
    Representation.Equiv (matrixRepresentation ((placementUnitHom (leadingPlacement n 1)).comp ρ))
      ((matrixRepresentation ρ).prod (matrixRepresentation ρ)) :=
  Representation.Equiv.mk (spectatorEquiv n) (fun g => by
    apply LinearMap.ext
    intro ψ
    apply Prod.ext <;> funext y <;> exact placed_mulVec_appendBit (matrixValue ρ g) ψ y _)

private def conjugateCoreEquiv {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* AmbientGroup n) (C : AmbientGroup n) :
    Representation.Equiv (matrixRepresentation ((conjugationHom C).comp ρ))
      (matrixRepresentation ρ) :=
  Representation.Equiv.mk (Matrix.GeneralLinearGroup.toLin C⁻¹).toLinearEquiv (fun g => by
    let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := Bits n)
    change e (C⁻¹ : AmbientGroup n).val * e (C * ρ g * C⁻¹).val =
      e (ρ g).val * e (C⁻¹ : AmbientGroup n).val
    rw [← map_mul, ← map_mul]
    apply congrArg e
    exact congrArg Units.val (show C⁻¹ * (C * ρ g * C⁻¹) = ρ g * C⁻¹ by group))

def conjugatedPlacedCore {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* AmbientGroup n) (C : AmbientGroup (n+1)) : G →* AmbientGroup (n+1) :=
  (conjugationHom C).comp ((placementUnitHom (leadingPlacement n 1)).comp ρ)

/-- Keep the ordinary two spectator components of the canonical odd core. -/
def conjugatedPlacedCore_equiv_doubled {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* AmbientGroup n) (C : AmbientGroup (n+1)) :
    Representation.Equiv (matrixRepresentation (conjugatedPlacedCore ρ C))
      ((matrixRepresentation ρ).prod (matrixRepresentation ρ)) :=
  (conjugateCoreEquiv _ C).trans (placedCoreEquiv ρ)

/-- The one-spectator construction actually doubles the representation.
The dimension twelve here follows from rank three of the even core. -/
theorem commutant_finrank_twelve_of_conjugate_placed_weil {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* AmbientGroup n) (C : AmbientGroup (n+1))
    (hρ : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 3) :
    Module.finrank ℂ (commutant (matrixRepresentation (conjugatedPlacedCore ρ C))) = 12 :=
  commutant_finrank_twelve_of_doubled_weil (matrixRepresentation ρ) _
    (conjugatedPlacedCore_equiv_doubled ρ C) hρ

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
