import AdditiveDichotomyRebuild.NativeCyclicCliffordLabelLift
import AdditiveDichotomyRebuild.NativeCanonicalWeilCentralizer

/-! Charge-preserving Clifford representatives of matching natural Pauli
actions. Scalar commutation and equality of projective core actions are
derived from the fixed-free cubic Pauli action. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics ProjectiveTower NativeCanonicalPauliFrame
open NativeCanonicalWeilCenter NativeCanonicalWeilTypes NativeCanonicalWeilTrace
open NativeCanonicalWeilCentralizer NativePauliNormalizerTrace
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeNormalClassTwoCliffordFrameNormalizer FiniteMomentCommutant

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section Actions

variable {P I : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] [Nonempty I]
variable (s : System P I)

theorem realizes_mul {A B : MatUnit I} {α β : MulAut P}
    (ha : RealizesAction s A α) (hb : RealizesAction s B β) :
    RealizesAction s (A*B) (α*β) := by
  apply (realizesAction_iff s _ _).mpr
  intro p
  rw [map_mul,map_mul,MulAut.mul_apply,(realizesAction_iff s _ _).mp hb,
    (realizesAction_iff s _ _).mp ha]
  rfl

theorem realizes_inv {A : MatUnit I} {α : MulAut P}
    (ha : RealizesAction s A α) :
    RealizesAction s A⁻¹ α⁻¹ := by
  apply (realizesAction_iff s _ _).mpr
  intro p
  have he := (realizesAction_iff s _ _).mp ha (α⁻¹ p)
  have hep : α (α⁻¹ p) = p := α.apply_symm_apply p
  rw [hep] at he
  rw [map_inv,map_inv]
  exact (MulAut.conj (project A)).symm_apply_eq.mpr he.symm

end Actions

/-- Matching natural actions produce a genuine charge-preserving Clifford
representative for the physical induced core automorphism. -/
theorem exists_matching_clifford_of_pauli_conjugacy {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* AmbientGroup n) (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D)
    (htr : Matrix.trace D = -1)
    (τ : MulAut (BinaryLabel n))
    (hscale : RealizesAction (standardSystem n) (collectiveUnit D n hU) τ)
    (hfree : ∀ p, τ p = p → p = 1)
    (α : G → MulAut (BinaryLabel n))
    (hρ : ∀ g, RealizesAction (standardSystem n) (ρ g) (α g))
    (hρD : ∀ g, Commute (project (ρ g)) (project (collectiveUnit D n hU)))
    (A : AmbientGroup n) (f : G → G)
    (hA : ∀ g, project (conjugationHom A (ρ g)) = project (ρ (f g)))
    (σ : MulAut (BinaryLabel n))
    (hpair : ∀ a b, pairingValue (σ a) (σ b) = pairingValue a b)
    (hστ : Function.Commute σ τ)
    (haction : ∀ g, σ * α g * σ⁻¹ = α (f g)) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, IsCliffordUnitary W.val ∧
      Commute W.val (tensorPower D n) ∧ ∀ g,
        project (conjugationHom A (ρ g)) =
        project (conjugationHom (Unitary.toUnits W) (ρ g)) := by
  let s := standardSystem n
  let Q := collectiveUnit D n hU
  obtain ⟨U,_,hUact⟩ := exists_clifford_realizes_pairing_automorphism σ hpair
  obtain ⟨q,hact,hq⟩ := exists_commuting_correction s (Unitary.toUnits U) Q σ τ
    hUact hscale hστ hfree
  let P : Matrix.unitaryGroup (Bits n) ℂ := ⟨s.representative q,s.unitary q⟩
  let W := P*U
  have hW : Unitary.toUnits W = s.representative q * Unitary.toUnits U := Units.ext rfl
  have hWact : RealizesAction s (Unitary.toUnits W) σ := hW.symm ▸ hact
  have hWproj : Commute (project (Unitary.toUnits W)) (project Q) := hW.symm ▸ hq
  have hWexact : Commute (Unitary.toUnits W) Q :=
    commute_of_projective_commute _ _ hWproj (collectiveMatrix_trace_ne_zero D n htr)
  refine ⟨W,clifford_of_realizes_standard W σ hWact, congrArg Units.val hWexact.eq,?_⟩
  intro g
  rw [hA g]
  apply commuting_lift_unique s _ _ Q (α (f g)) τ (hρ (f g)) ?_ hscale (hρD (f g)) ?_ hfree
  · rw [← haction]
    exact realizes_mul s (realizes_mul s hWact (hρ g)) (realizes_inv s hWact)
  · change Commute (project (Unitary.toUnits W * ρ g * (Unitary.toUnits W)⁻¹)) (project Q)
    simp only [map_mul,map_inv]
    exact (hWproj.mul_left (hρD g)).mul_left hWproj.inv_left

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
