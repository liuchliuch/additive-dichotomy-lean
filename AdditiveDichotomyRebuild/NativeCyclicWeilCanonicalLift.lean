import AdditiveDichotomyRebuild.NativeCyclicWeilLabelMatch
import AdditiveDichotomyRebuild.NativeDeterminantNormalization
import AdditiveDichotomyRebuild.NativeBinaryUnitaryLift

/-! The finite determinant-one preimage of the canonical projective Weil
action is a central extension to which the pinned lifting theorem applies. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics ProjectiveTower Matrix NativeDeterminantNormalization
open NativeCanonicalPauliFrame NativeCanonicalWeilOrbits NativeCanonicalWeilTrace
open NativeCanonicalWeilTypes NativeCanonicalWeilCenter NativeCanonicalWeilCentralizer
open NativePauliNormalizerTrace NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.LieType.Universal.Unitary
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private def determinantPreimage (Q : Subgroup (ProjectiveMatrixGroup ι)) : Subgroup (MatUnit ι) :=
  Matrix.GeneralLinearGroup.det.ker ⊓ Q.comap project

private def determinantProjection (Q : Subgroup (ProjectiveMatrixGroup ι)) :
    determinantPreimage Q →* Q :=
  (project.comp (determinantPreimage Q).subtype).codRestrict Q (fun U => U.property.2)

private theorem det_scalarHom (c : ℂˣ) :
    Matrix.GeneralLinearGroup.det (scalarHom (ι := ι) c) = c ^ Fintype.card ι := by
  apply Units.ext
  change Matrix.det ((scalarHom c : MatUnit ι) : Mat ι) = (c ^ Fintype.card ι).val
  rw [scalarHom_val,Matrix.det_smul,Matrix.det_one,mul_one,Units.val_pow_eq_pow_val]

private theorem determinantProjection_surjective (Q : Subgroup (ProjectiveMatrixGroup ι)) :
    Function.Surjective (determinantProjection Q) := by
  intro x
  obtain ⟨A,hA⟩ := QuotientGroup.mk'_surjective (scalarSubgroup (ι := ι)) x.val
  let D := Matrix.GeneralLinearGroup.det A
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (D⁻¹ : ℂˣ).val (Fintype.card_pos (α := ι))
  have hz0 : z ≠ 0 := by
    intro h
    rw [h,zero_pow (Fintype.card_ne_zero (α := ι))] at hz
    exact (D⁻¹ : ℂˣ).ne_zero hz.symm
  let c := Units.mk0 z hz0
  let B := scalarHom (ι := ι) c * A
  have hb : project B = x.val := by
    change project (scalarHom c * A) = x.val
    rw [map_mul,project_scalar,one_mul]
    exact hA
  have hd : Matrix.GeneralLinearGroup.det B = 1 := by
    change Matrix.GeneralLinearGroup.det (scalarHom c * A) = 1
    have hc : c ^ Fintype.card ι = D⁻¹ := Units.ext (by
      simpa only [c,Units.val_pow_eq_pow_val,Units.val_mk0] using hz)
    rw [map_mul,det_scalarHom,hc]
    exact inv_mul_cancel D
  refine ⟨⟨B,hd,?_⟩,Subtype.ext hb⟩
  change project B ∈ Q
  rw [hb]
  exact x.property

private theorem determinantProjection_kernel_scalar (Q : Subgroup (ProjectiveMatrixGroup ι))
    (A : (determinantProjection Q).ker) :
    ∃ c : rootsOfUnity (Fintype.card ι) ℂ, A.val.val = scalarHom c.val := by
  have hq' : determinantProjection Q A.val = 1 := A.property
  have hq : project A.val.val = 1 := congrArg (fun x : Q => x.val) hq'
  obtain ⟨c,hc⟩ := (project_eq_iff A.val.val 1).mp (by simpa only [map_one] using hq)
  rw [mul_one] at hc
  have hd : Matrix.GeneralLinearGroup.det A.val.val = 1 := A.val.property.1
  rw [hc,det_scalarHom] at hd
  exact ⟨⟨c,hd⟩,hc⟩

private theorem determinantProjection_kernel_central (Q : Subgroup (ProjectiveMatrixGroup ι)) :
    (determinantProjection Q).ker ≤ Subgroup.center (determinantPreimage Q) := by
  intro A hA
  obtain ⟨c,hc⟩ := determinantProjection_kernel_scalar Q ⟨A,hA⟩
  rw [Subgroup.mem_center_iff]
  intro B
  apply Subtype.ext
  change B.val * A.val = A.val * B.val
  rw [show A.val = scalarHom c.val from hc]
  exact (FormConventionBridge.scalarMatrixUnit_commute c.val B.val).symm

private theorem finite_determinantPreimage (Q : Subgroup (ProjectiveMatrixGroup ι)) [Finite Q] :
    Finite (determinantPreimage Q) := by
  let π := determinantProjection Q
  apply π.finite_iff_finite_ker_range.mpr
  refine ⟨?_,inferInstance⟩
  choose c hc using determinantProjection_kernel_scalar Q
  exact Finite.of_injective c (fun A B he => Subtype.ext (Subtype.ext (by rw [hc A,hc B,he])))

private theorem isUnitary_of_project_det_one (A B : MatUnit ι)
    (hp : project A = project B) (hA : Matrix.GeneralLinearGroup.det A = 1)
    (hB : GateSemantics.IsUnitary (B : Mat ι)) : GateSemantics.IsUnitary (A : Mat ι) := by
  obtain ⟨c,hc⟩ := (project_eq_iff A B).mp hp
  have hd := congrArg Matrix.GeneralLinearGroup.det hc
  rw [hA,map_mul,det_scalarHom] at hd
  have hn := congrArg (fun x : ℂˣ => ‖(x : ℂ)‖) hd
  have hdetB : ‖(Matrix.GeneralLinearGroup.det B).val‖ = 1 := unitary_det_norm hB
  have hnorm : ‖(c : ℂ)‖ ^ Fintype.card ι = (1 : ℝ) ^ Fintype.card ι := by
    simpa only [Units.val_one,Units.val_mul,Units.val_pow_eq_pow_val,norm_one,norm_mul,norm_pow,
      hdetB,mul_one,one_pow] using hn.symm
  have hnorm' := (pow_left_inj₀ (norm_nonneg (c : ℂ)) zero_le_one Fintype.card_ne_zero).mp hnorm
  rw [hc,Units.val_mul,scalarHom_val,smul_mul_assoc,Matrix.one_mul]
  exact unitary_smul_of_norm_one hB hnorm'

/-- A unitary projective action of the even binary special unitary group
lifts to an ordinary unitary representation. -/
theorem ordinary_unitary_lift_of_even_standardSU
    {F : Type} [Field F] [Finite F] [CharP F 2] (hF : Nat.card F = 4)
    {n : ℕ} (he : Even n) (hn : 8 ≤ n)
    (f : StandardSU F n →* ProjectiveMatrixGroup ι)
    (hunit : ∀ g, f g ∈ projectiveUnitaryGroup (ι := ι)) :
    ∃ ρ : StandardSU F n →* MatUnit ι, FiniteMomentCommutant.IsUnitary ρ ∧
      ∀ g, project (ρ g) = f g := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e := equivStatedSU (p := 2) (f := 1) (show Nat.card F = (2^1)^2 from hF) n
  let Q := f.range
  let _ : Finite Q := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let _ := finite_determinantPreimage Q
  obtain ⟨β,hβ,_⟩ := NativeBinaryUnitaryLift.statedSU_existsUnique_lift_of_central_two
    (show Nat.card F = (2^1)^2 from hF) he hn (determinantProjection_surjective Q)
    (determinantProjection_kernel_central Q) (f.rangeRestrict.comp e.symm.toMonoidHom)
  let ρ := (determinantPreimage Q).subtype.comp (β.comp e.toMonoidHom)
  have hρ (g : StandardSU F n) : project (ρ g) = f g := by
    have hh := DFunLike.congr_fun hβ (e g)
    exact (congrArg Subtype.val hh).trans (congrArg f (e.symm_apply_apply g))
  refine ⟨ρ,fun g => ?_,hρ⟩
  obtain ⟨U,hU⟩ := hunit g
  exact (isUnitary_of_project_det_one (ρ g) (Unitary.toUnits U) ((hρ g).trans hU.symm)
    (β (e g)).property.1 (Unitary.mem_iff.mp U.property)).1

/-- Actual ordinary canonical Clifford lifts are constructed from their
scalar-compatible Pauli action, with projective multiplicativity forced by
commutation with the fixed-point-free scalar. -/
theorem exists_ordinary_cubic_Weil_lift
    {F : Type} [Field F] [Finite F] [CharP F 2] (hF : Nat.card F = 4) {n : ℕ}
    (he : Even n) (hn : 8 ≤ n)
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D)
    (τ : MulAut (BinaryLabel n))
    (hscale : RealizesAction (standardSystem n) (collectiveUnit D n hU) τ)
    (hfree : ∀ p, τ p = p → p = 1)
    (α : StandardSU F n →* MulAut (BinaryLabel n))
    (hpair : ∀ g a b, pairingValue (α g a) (α g b) = pairingValue a b)
    (hcomm : ∀ g, Function.Commute (α g) τ) :
    ∃ ρ : StandardSU F n →* AmbientGroup n, FiniteMomentCommutant.IsUnitary ρ ∧
      (∀ g, RealizesAction (standardSystem n) (ρ g) (α g)) ∧
      ∀ g, Commute (project (ρ g)) (project (collectiveUnit D n hU)) := by
  let s := standardSystem n
  let Q := collectiveUnit D n hU
  have hx (g : StandardSU F n) : ∃ U : Matrix.unitaryGroup (Bits n) ℂ,
      RealizesAction s (Unitary.toUnits U) (α g) ∧ Commute (project (Unitary.toUnits U)) (project Q) := by
    obtain ⟨U,_,hu⟩ := exists_clifford_realizes_pairing_automorphism (α g) (hpair g)
    obtain ⟨p,hp,hc⟩ := exists_commuting_correction s (Unitary.toUnits U) Q (α g) τ hu
      hscale (hcomm g) hfree
    let V : Matrix.unitaryGroup (Bits n) ℂ := ⟨s.representative p,s.unitary p⟩
    have hv : Unitary.toUnits (V*U) = s.representative p * Unitary.toUnits U := Units.ext rfl
    exact ⟨V*U,hv.symm ▸ hp,hv.symm ▸ hc⟩
  choose U hu hc using hx
  let f : StandardSU F n →* ProjectiveMatrixGroup (Bits n) :=
    { toFun := fun g => project (Unitary.toUnits (U g))
      map_one' := by
        have hone : RealizesAction s 1 (α 1) := by
          apply (realizesAction_iff s _ _).mpr
          simp
        simpa only [map_one] using commuting_lift_unique s (Unitary.toUnits (U 1)) 1 Q
          (α 1) τ (hu 1) hone hscale (hc 1) (by simp only [map_one]; exact Commute.one_left _) hfree
      map_mul' := fun g h => by
        have hmul : RealizesAction s (Unitary.toUnits (U g) * Unitary.toUnits (U h)) (α (g*h)) := by
          rw [map_mul]
          exact realizes_mul s (hu g) (hu h)
        have hm := commuting_lift_unique s (Unitary.toUnits (U (g*h)))
          (Unitary.toUnits (U g) * Unitary.toUnits (U h)) Q (α (g*h)) τ (hu _) hmul
          hscale (hc _) (by rw [map_mul]; exact (hc g).mul_left (hc h)) hfree
        simpa only [map_mul] using hm }
  obtain ⟨ρ,hρ,hproj⟩ := ordinary_unitary_lift_of_even_standardSU hF he hn f
    (fun g => ⟨U g,rfl⟩)
  refine ⟨ρ,hρ,fun g => ?_,fun g => ?_⟩
  · apply (realizesAction_iff s _ _).mpr
    intro p
    rw [hproj]
    exact (realizesAction_iff s _ _).mp (hu g) p
  · rw [hproj]
    exact hc g

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
