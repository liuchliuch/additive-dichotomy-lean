import AdditiveDichotomyRebuild.NativeTetrahedralPlacedWeilCore
import AdditiveDichotomyRebuild.NativeTetrahedralPerfectLift
import AdditiveDichotomyRebuild.NativeCyclicWeilLabelMatch

/-! An actual odd-width candidate constructed from the placed ordinary
Weil representation and the Clifford lifting a natural change of frame. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower FiniteMomentCommutant NativeFlowPlacementFamily
open TensorFrameReflection NativeLocalFrameDescent
open NativeCanonicalWeilTrace NativePauliNormalizerTrace NativeCanonicalWeilCentralizer
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeCyclicChargeNormalizer (realizes_mul realizes_inv)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Extend the natural coordinate action by the identity on the final wire. -/
def extendNatural {F : Type*} [Field F] {n : ℕ}
    (α : (Fin n → F) ≃ₗ[F] (Fin n → F)) : (Fin (n+1) → F) ≃ₗ[F] (Fin (n+1) → F) where
  toFun x := Fin.snoc (α (Fin.init x)) (x (Fin.last n))
  invFun x := Fin.snoc (α.symm (Fin.init x)) (x (Fin.last n))
  left_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.init]
  right_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.init]
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · change Fin.snoc (α := fun _ => F)
          (α (Fin.init x + Fin.init y)) ((x+y) (Fin.last n)) j.castSucc = _
      simp
  map_smul' a x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · change Fin.snoc (α := fun _ => F)
          (α (a • Fin.init x)) ((a • x) (Fin.last n)) j.castSucc = _
      simp

theorem extendNatural_fixes_finalLine {F : Type*} [Field F] {n : ℕ}
    (α : (Fin n → F) ≃ₗ[F] (Fin n → F)) (c : F) :
    extendNatural α (Pi.single (Fin.last n) c) = Pi.single (Fin.last n) c := by
  have hzero : Fin.init (Pi.single (Fin.last n) c : Fin (n+1) → F) = 0 := by
    funext i
    simp [Fin.init, Fin.castSucc_ne_last]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [extendNatural, hzero, Fin.castSucc_ne_last]

def oddNaturalAction {F : Type*} [Field F] {n : ℕ}
    (Q : (Fin (n+1) → F) ≃ₗ[F] (Fin (n+1) → F))
    (α : (Fin n → F) ≃ₗ[F] (Fin n → F)) : (Fin (n+1) → F) ≃ₗ[F] (Fin (n+1) → F) :=
  (Q.symm.trans (extendNatural α)).trans Q

theorem oddNaturalAction_fixes_onesLine {F : Type*} [Field F] {n : ℕ}
    (Q : (Fin (n+1) → F) ≃ₗ[F] (Fin (n+1) → F))
    (hQ : Q (Pi.single (Fin.last n) 1) = (fun _ : Fin (n+1) => 1))
    (α : (Fin n → F) ≃ₗ[F] (Fin n → F)) (c : F) :
    oddNaturalAction Q α (c • (fun _ : Fin (n+1) => (1 : F))) =
      c • (fun _ : Fin (n+1) => (1 : F)) := by
  have hsingle : c • (Pi.single (Fin.last n) (1 : F)) = Pi.single (Fin.last n) c := by
    funext j
    by_cases hj : j = Fin.last n <;> simp [hj]
  rw [← hQ, ← map_smul, hsingle]
  change Q (extendNatural α (Q.symm (Q (Pi.single (Fin.last n) c)))) = _
  rw [Q.symm_apply_apply, extendNatural_fixes_finalLine]

theorem conjugatedPlacedCore_realizes_oddNaturalAction
    {F G : Type*} [Field F] [Fintype F] [DecidableEq F] [Group G] {n : ℕ}
    (s : System (Labels F (n+1)) (Bits (n+1)))
    (ρ : G →* AmbientGroup n) (W : AmbientGroup (n+1))
    (Q : (Fin (n+1) → F) ≃ₗ[F] (Fin (n+1) → F))
    (α : G → (Fin n → F) ≃ₗ[F] (Fin n → F))
    (hW : RealizesAction s W (linearLabelAction Q))
    (hρ : ∀ g, RealizesAction s (placementUnitHom (leadingPlacement n 1) (ρ g))
        (linearLabelAction (extendNatural (α g)))) (g : G) :
    RealizesAction s (conjugatedPlacedCore ρ W g) (linearLabelAction (oddNaturalAction Q (α g))) := by
  have hact := realizes_mul s (realizes_mul s hW (hρ g)) (realizes_inv s hW)
  change RealizesAction s (W * placementUnitHom (leadingPlacement n 1) (ρ g) * W⁻¹) _
  convert hact using 1
  ext p
  rfl

private theorem axis_commutes_of_realizes_fixed_label
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (s : System (Labels F n) (Bits n)) (U A : AmbientGroup n) (p : Labels F n)
    (α : (Fin n → F) ≃ₗ[F] (Fin n → F)) (hU : RealizesAction s U (linearLabelAction α))
    (hA : project A = labelProjective s p) (hp : α p.toAdd = p.toAdd) :
    Commute (project A) (project U) := by
  have h := (realizesAction_iff s _ _).mp hU p
  have he : linearLabelAction α p = p := congrArg Multiplicative.ofAdd hp
  rw [he, ← hA, MulAut.conj_apply] at h
  exact ((mul_inv_eq_iff_eq_mul).mp h).symm

theorem conjugatedPlacedCore_fixed_of_axes
    {F G : Type*} [Field F] [Fintype F] [DecidableEq F] [Group G] [Group.IsPerfect G] {n : ℕ}
    (s : System (Labels F (n+1)) (Bits (n+1)))
    (ρ : G →* AmbientGroup n) (W : AmbientGroup (n+1))
    (Q : (Fin (n+1) → F) ≃ₗ[F] (Fin (n+1) → F))
    (hQ : Q (Pi.single (Fin.last n) 1) = (fun _ : Fin (n+1) => 1))
    (α : G → (Fin n → F) ≃ₗ[F] (Fin n → F))
    (hW : RealizesAction s W (linearLabelAction Q))
    (hWT : Commute (collectiveRotationUnit (n+1)) W)
    (hρ : ∀ g, RealizesAction s (placementUnitHom (leadingPlacement n 1) (ρ g))
       (linearLabelAction (extendNatural (α g))))
    (hρT : ∀ g, Commute (tensorPower rotation n) (matrixValue ρ g))
    (cx cz : F)
    (hx : project (collectiveAxisUnit (n+1) 1) =
      labelProjective s (Multiplicative.ofAdd (cx • fun _ : Fin (n+1) => (1 : F))))
    (hz : project (collectiveAxisUnit (n+1) 3) =
      labelProjective s (Multiplicative.ofAdd (cz • fun _ : Fin (n+1) => (1 : F)))) :
    ∀ g, Fixed (matrixValue (conjugatedPlacedCore ρ W) g) := by
  apply fixed_of_perfect_projective_tetrahedral (conjugatedPlacedCore ρ W)
  · intro g
    exact axis_commutes_of_realizes_fixed_label s _ _ _ _
      (conjugatedPlacedCore_realizes_oddNaturalAction s ρ W Q α hW hρ g) hx
      (oddNaturalAction_fixes_onesLine Q hQ (α g) cx)
  · intro g
    exact axis_commutes_of_realizes_fixed_label s _ _ _ _
      (conjugatedPlacedCore_realizes_oddNaturalAction s ρ W Q α hW hρ g) hz
      (oddNaturalAction_fixes_onesLine Q hQ (α g) cz)
  · intro g
    have hp : Commute (collectiveRotationUnit (n+1)) (placementUnitHom (leadingPlacement n 1) (ρ g)) :=
      Units.ext (tensorPower_commute_place (leadingPlacement n 1) rotation (hρT g)).eq
    exact ((hWT.mul_right hp).mul_right hWT.inv_right).map project

theorem conjugatedPlacedCore_clifford {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* AmbientGroup n) (W : Matrix.unitaryGroup (Bits (n+1)) ℂ)
    (hρ : ∀ g, IsCliffordUnitary (matrixValue ρ g)) (hW : IsCliffordUnitary W.val) (g : G) :
    IsCliffordUnitary (matrixValue (conjugatedPlacedCore ρ (Unitary.toUnits W)) g) := by
  change IsCliffordUnitary (W.val * place (leadingPlacement n 1) (matrixValue ρ g) * W.val.conjTranspose)
  exact CliffordCircuitEstimator.clifford_mul
    (CliffordCircuitEstimator.clifford_mul hW
      (CliffordCircuitEstimator.place_isCliffordUnitary (leadingPlacement n 1) (hρ g)))
    (clifford_adjoint hW)

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
