import AdditiveDichotomyRebuild.NativeNormalClassTwoCliffordFrameNormalizer

/-! # A normal class-two subgroup forces an actual Clifford frame

The normal subgroup and the literal representation hypotheses produce the
Pauli frame. Its normality then makes every ambient group matrix normalize
the actual finite Pauli subgroup in that same frame.
-/
namespace AdditiveDichotomyRebuild.NativeNormalClassTwoCliffordFrame
open GateSemantics PauliNormalForm NativeExtraspecialOperatorBasis NativeCanonicalPauliFrame
  NativeClassTwoOperatorSystemPairing NativeClassTwoPauliFrame
  NativeNormalClassTwoCliffordFrameNormalizer
open scoped commutatorElement
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- Change the whole actual representation by one physical unitary frame. -/
def framedRepresentation (W : Matrix.unitaryGroup (Bits n) ℂ)
    (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ) : Γ →* Matrix.unitaryGroup (Bits n) ℂ :=
  (MulAut.conj W⁻¹).toMonoidHom.comp ρ

@[simp] theorem framedRepresentation_val (W : Matrix.unitaryGroup (Bits n) ℂ)
    (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ) (g : Γ) :
    (framedRepresentation W ρ g).val = W.val.conjTranspose * (ρ g).val * W.val := by
  change ((W⁻¹ * ρ g * (W⁻¹)⁻¹ : Matrix.unitaryGroup (Bits n) ℂ) : QubitMatrix n) = _
  rw [inv_inv]
  rfl

def framedProjective (W : Matrix.unitaryGroup (Bits n) ℂ)
    (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ) : Γ →* ProjectiveMatrixGroup (Bits n) :=
  project.comp (Unitary.toUnits.comp (framedRepresentation W ρ))

@[simp] theorem framedProjective_apply (W : Matrix.unitaryGroup (Bits n) ℂ)
    (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ) (g : Γ) :
    framedProjective W ρ g = project (Unitary.toUnits (framedRepresentation W ρ g)) := rfl

theorem framed_phase_equation (W : Matrix.unitaryGroup (Bits n) ℂ)
    (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ) (g : Γ) (a b : Bits n) (c : ℂ)
    (hc : (ρ g).val = c • (W.val * normalMatrix 1 a b * W.val.conjTranspose)) :
    (framedRepresentation W ρ g).val = c • normalMatrix 1 a b := by
  rw [framedRepresentation_val, hc, mul_smul_comm, smul_mul_assoc]
  congr 1
  calc
    _ = (W.val.conjTranspose * W.val) * normalMatrix 1 a b *
        (W.val.conjTranspose * W.val) := by noncomm_ring
    _ = _ := by
      have hW : W.val.conjTranspose * W.val = 1 := W.property.1
      rw [hW]
      simp

/-- The source frame and label surjectivity determine the complete actual
projective image of the normal subgroup. -/
theorem subgroup_projective_image_eq_standard
    (P : Subgroup Γ) (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ)
    (W : Matrix.unitaryGroup (Bits n) ℂ) (e : CentralQuotient P ≃* BinaryLabel n)
    (hframe : ∀ p : P, ∃ c : ℂ, ‖c‖ = 1 ∧
      (ρ p.val).val = c • (W.val * normalMatrix 1
        (e (QuotientGroup.mk p)).1.bits (e (QuotientGroup.mk p)).2.bits * W.val.conjTranspose)) :
    P.map (framedProjective W ρ) = projectivePauli (standardSystem n) := by
  have hp (p : P) : framedProjective W ρ p.val =
      project (standardRepresentative (e (QuotientGroup.mk p))) := by
    obtain ⟨c, hc, he⟩ := hframe p
    have hn : c ≠ 0 := by intro hz; rw [hz, norm_zero] at hc; exact zero_ne_one hc
    have h := framed_phase_equation W ρ p.val _ _ c he
    apply (project_eq_iff _ _).mpr
    refine ⟨Units.mk0 c hn, ?_⟩
    apply Units.ext
    change (framedRepresentation W ρ p.val).val =
      (c • (1 : QubitMatrix n)) * normalMatrix 1
        (e (QuotientGroup.mk p)).1.bits (e (QuotientGroup.mk p)).2.bits
    rw [smul_mul_assoc, one_mul]
    exact h
  apply le_antisymm
  · intro u hu
    obtain ⟨g, hg, rfl⟩ := hu
    rw [hp ⟨g, hg⟩]
    exact Subgroup.subset_closure ⟨e (QuotientGroup.mk (⟨g, hg⟩ : P)), rfl⟩
  · intro u hu
    change u ∈ (projectivePauli (standardSystem n) : Set _) at hu
    rw [projectivePauli_eq_range] at hu
    obtain ⟨q, rfl⟩ := hu
    obtain ⟨r, hr⟩ := e.surjective q
    obtain ⟨p, hpq⟩ := QuotientGroup.mk'_surjective (Subgroup.center P) r
    refine ⟨p.val, p.property, ?_⟩
    rw [hp]
    change project (standardRepresentative (e (QuotientGroup.mk p))) =
      project (standardRepresentative q)
    change (QuotientGroup.mk p : CentralQuotient P) = r at hpq
    rw [hpq, hr]

/-- A normal subgroup's projective image is normalized by every actual
ambient represented element. -/
theorem image_normalized (P : Subgroup Γ) [P.Normal]
    {H : Type*} [Group H] (φ : Γ →* H) (g : Γ) :
    φ g ∈ Subgroup.normalizer (P.map φ : Set H) := by
  apply Subgroup.le_normalizer_map (H := P) φ
  refine ⟨g, ?_, rfl⟩
  rw [Subgroup.normalizer_eq_top]
  trivial

/-- The common frame is constructed from the actual restriction to P, and
then proven Clifford for every ambient group element using P's normality. -/
theorem normal_class_two_clifford_frame [Fintype Γ] [DecidableEq Γ]
    (P : Subgroup Γ) [P.Normal]
    (ρ : Γ →* Matrix.unitaryGroup (Bits n) ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation (ρ.comp P.subtype))]
    (hf : Function.Injective ρ)
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (hsquare : ∀ a : P, a * a ∈ Subgroup.center P) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∃ e : CentralQuotient P ≃* BinaryLabel n,
      (∀ p : P, ∃ c : ℂ, ‖c‖ = 1 ∧
        (ρ p.val).val = c • (W.val * normalMatrix 1
          (e (QuotientGroup.mk p)).1.bits (e (QuotientGroup.mk p)).2.bits * W.val.conjTranspose)) ∧
      (∀ g : Γ, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val)) := by
  classical
  let : Fintype P := Fintype.ofFinite P
  obtain ⟨W, e, hW⟩ := faithful_irreducible_class_two_standard_frame
    (ρ.comp P.subtype) (hf.comp Subtype.val_injective) hc hsquare
  have hframe : ∀ p : P, ∃ c : ℂ, ‖c‖ = 1 ∧
      (ρ p.val).val = c • (W.val * normalMatrix 1
        (e (QuotientGroup.mk p)).1.bits (e (QuotientGroup.mk p)).2.bits * W.val.conjTranspose) := hW
  have himage := subgroup_projective_image_eq_standard P ρ W e hframe
  refine ⟨W, e, hframe, fun g => ?_⟩
  have hn := image_normalized P (framedProjective W ρ) g
  rw [himage] at hn
  have hC := clifford_of_projective_normalizer (framedRepresentation W ρ g) hn
  simpa only [framedRepresentation_val] using hC

end
end AdditiveDichotomyRebuild.NativeNormalClassTwoCliffordFrame
