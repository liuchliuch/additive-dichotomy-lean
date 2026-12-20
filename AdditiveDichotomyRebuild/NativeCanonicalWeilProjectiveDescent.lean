import AdditiveDichotomyRebuild.NativeCanonicalWeilChargeProjective

/-! Scalar matrices in the actual special unitary cover act by scalar
charge values, giving the canonical projective PSU action. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Matrix GateSemantics Module ProjectiveTower NativeCanonicalWeilCenter
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes NativeCanonicalWeilTrace
open NativeCanonicalPauliFrame NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeCanonicalWeilCentralizer NativePauliNormalizerTrace NativeFiniteFourthMomentAlmostSimple
open NativeClassTwoOperatorSystemRepresentatives CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [Finite F] [CharP F 2] {r ε : ℕ}
local notation "n" => (2*r+ε)

private theorem unit_cube_four (hF : Nat.card F=4) (w : Fˣ) : (w:F)^3=1 := by
  letI : Fintype F := Fintype.ofFinite _
  have h := FiniteField.pow_card_sub_one_eq_one (w:F) w.ne_zero
  simpa [←Nat.card_eq_fintype_card,hF] using h

private theorem every_unit_pow (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) (c : Fˣ) :
    ∃ j : ℕ, c=w^j := by
  let a := (c:F)
  let b := (w:F)
  have hₐ : a^3=1 := unit_cube_four hF c
  have hᵦ : b^3=1 := unit_cube_four hF w
  have hb : b≠1 := by
    intro hb
    apply hw
    apply Units.ext
    simpa only [b,Units.val_one] using hb
  have hs : b^2+b+1=0 := by
    apply (mul_eq_zero.mp (show (b-1)*(b^2+b+1)=0 by linear_combination hᵦ)).resolve_left
    exact sub_ne_zero.mpr hb
  have h : (a-1)*(a-b)*(a-b^2)=0 := by
    calc
      _ = a^3-(b^2+b+1)*a^2+(b^3+b^2+b)*a-b^3 := by ring
      _ = 0 := by rw [hₐ,hᵦ,hs,show 1+b^2+b=0 by linear_combination hs]; ring
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · refine ⟨0,Units.ext ?_⟩
      simpa only [a,Units.val_pow_eq_pow_val,pow_zero,Units.val_one] using sub_eq_zero.mp h
    · refine ⟨1,Units.ext ?_⟩
      simpa only [a,b,Units.val_pow_eq_pow_val,pow_one] using sub_eq_zero.mp h
  · refine ⟨2,Units.ext ?_⟩
    simpa only [a,b,Units.val_pow_eq_pow_val] using sub_eq_zero.mp h

private theorem cubicChargeUnit_restrict_scalar (m : ℕ) (ζ : ℂ) (hζ : ζ^3=1) :
    ∀ j : ℕ, project (cubicChargeRestrictionUnit m ζ
      (cubicChargeCentralizingUnit ((cubicChargeUnit m)^j) ((Commute.refl _).pow_right j)))=1 := by
  rcases isEmpty_or_nonempty (cubicChargeIndex m ζ) with hι | hι
  · letI := hι
    intro j
    have hOne (A : MatUnit (cubicChargeIndex m ζ)) : A=1 := by
      apply Units.ext
      funext i
      exact isEmptyElim i
    rw [hOne (cubicChargeRestrictionUnit m ζ
      (cubicChargeCentralizingUnit ((cubicChargeUnit m)^j) ((Commute.refl _).pow_right j))),map_one]
  · letI := hι
    let D := cubicChargeUnit m
    let D₀ := collectiveOperator canonicalCubicUnary m
    let E := cubicChargeEigenspace m ζ
    have hζ₀ : ζ≠0 := fun he => by simp [he] at hζ
    let c : ℂˣ := Units.mk0 ζ hζ₀
    let A : cubicChargeCentralizer m := cubicChargeCentralizingUnit D (Commute.refl D)
    have hR : cubicChargeRestrictionUnit m ζ A=scalarHom c := by
      apply Units.ext
      rw [cubicChargeRestrictionUnit_val,scalarHom_val]
      have hD : commutingEigenspaceRestriction D₀ D₀ ζ (Commute.refl _)=(ζ:ℂ)•(1:Module.End ℂ E) := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact Module.End.mem_eigenspace_iff.mp v.property
      change LinearMap.toMatrixAlgEquiv _ (commutingEigenspaceRestriction D₀ D₀ ζ _) = ζ•1
      rw [hD,map_smul,map_one]
    intro j
    have he : cubicChargeCentralizingUnit (D^j) ((Commute.refl D).pow_right j)=A^j := Subtype.ext rfl
    rw [he,map_pow,map_pow,hR,project_scalar,one_pow]

/-- The canonical projective charge action is trivial on the natural
scalar subgroup of the special unitary cover. -/
theorem hypScalars_le_ker_cubicChargeProjectiveAction
    (h : UnitaryFieldData 2 1 F) (ζ : ℂ) (hζ : ζ^3=1) (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1)
    (J : hypSU h r ε→*SUid (unitaryInvolution F 2 1) n)
    (hJs : ∀ z : hypSU h r ε, z ∈ hypScalars h r ε → ∃ c : Fˣ, (J z).val.val=(c:F)•1)
    («Π» : hypSU h r ε→*ProjectiveMatrixGroup (Bits n)) (U : hypSU h r ε→MatUnit (Bits n))
    (hU : ∀ g, project (U g)=«Π» g) (hC : ∀ g, Commute (cubicChargeUnit n) (U g))
    (hAct : ∀ g, RealizesAction (standardSystem n) (U g)
      (generalLinearWeilBinaryAction hF w hw n (J g).val)) :
    hypScalars h r ε≤(cubicChargeProjectiveAction ζ «Π» U hU hC).ker := by
  intro g hg
  obtain ⟨c,hc⟩ := hJs g hg
  obtain ⟨j,rfl⟩ := every_unit_pow hF w hw c
  let D := cubicChargeUnit n
  let τ := canonicalCubicBinaryAction hF w hw n
  let f := binaryFieldLabelEquiv hF w hw n
  have hτ (x : BinaryLabel n) : (f (τ x)).toAdd=(w:F)•(f x).toAdd := by
    change (f (f.symm (linearLabelAction (scalarLinearAction w) (f x)))).toAdd=_
    rw [f.apply_symm_apply,linearLabelAction_toAdd]
    rfl
  have hfree (x : BinaryLabel n) (hx : τ x=x) : x=1 := by
    apply f.injective
    rw [map_one]
    apply scalarLabel_fixedFree w hw
    apply Multiplicative.toAdd.injective
    have he := congrArg (fun y => (f y).toAdd) hx
    rwa [hτ] at he
  have hτpow (j : ℕ) (x : BinaryLabel n) : (f ((τ^j) x)).toAdd=(w:F)^j•(f x).toAdd := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ',MulAut.mul_apply,hτ,ih,smul_smul,←pow_succ']
  have hEq : generalLinearWeilBinaryAction hF w hw n (J g).val=τ^j := by
    apply MulEquiv.ext
    intro x
    apply f.injective
    apply Multiplicative.toAdd.injective
    rw [generalLinearWeilBinaryAction_field_apply,hτpow,hc,Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl
  have hA : RealizesAction (standardSystem n) D τ := canonicalCubicBinaryAction_realized hF w hw
  have hPow (j : ℕ) : RealizesAction (standardSystem n) (D^j) (τ^j) := by
    induction j with
    | zero => exact (realizesAction_iff _ _ _).mpr (by simp)
    | succ j ih =>
        simp only [pow_succ]
        exact realizes_mul _ ih hA
  have hRep : project (D^j)=«Π» g := by
    rw [←hU]
    apply commuting_lift_unique (standardSystem n) _ _ D (τ^j) τ (hPow j) (hEq ▸ hAct g) hA
      (((Commute.refl D).pow_left j).map project) ((hC g).symm.map project) hfree
  change cubicChargeProjectiveAction ζ «Π» U hU hC g=1
  rw [cubicChargeProjectiveAction_eq ζ «Π» U hU hC g (D^j) ((Commute.refl _).pow_right j) hRep]
  exact cubicChargeUnit_restrict_scalar n ζ hζ j

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
