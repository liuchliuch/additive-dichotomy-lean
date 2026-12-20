import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUCanonicalSocle
import AdditiveDichotomyRebuild.NativeCanonicalWeilTypesPerfect

/-! Perfectness turns projective recognition of an ordinary source into
recognition of its entire, unprojectivized matrix subgroup. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Matrix GateSemantics Module ProjectiveTower NativeCanonicalWeilCenter
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes NativeCanonicalWeilTrace
open NativeCanonicalPauliFrame NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeCanonicalWeilCentralizer NativePauliNormalizerTrace NativeFiniteFourthMomentAlmostSimple
open NativeClassTwoOperatorSystemRepresentatives NativeResidualAlmostSimple
open CFSG.Blueprint CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix commutatorElement
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A central quotient distinguishes perfect subgroups: commutators of
congruent pairs agree independently of the central choices of representatives. -/
theorem perfect_subgroups_eq_of_same_central_image {H K : Type*} [Group H] [Group K]
    (f : H→*K) (hf : f.ker≤Subgroup.center H) (S T : Subgroup H)
    [Group.IsPerfect S] [Group.IsPerfect T] (he : S.map f=T.map f) : S=T := by
  have hcomm {a b c d : H} (ha : f a=f c) (hb : f b=f d) : ⁅a,b⁆=⁅c,d⁆ := by
    let x := a*c⁻¹
    let y := b*d⁻¹
    have hx : x∈Subgroup.center H := hf (show f x=1 from by simp [x,map_mul,map_inv,ha])
    have hy : y∈Subgroup.center H := hf (show f y=1 from by simp [y,map_mul,map_inv,hb])
    have hxc (z : H) : Commute x z := (Subgroup.mem_center_iff.mp hx z).symm
    have hyc (z : H) : Commute y z := (Subgroup.mem_center_iff.mp hy z).symm
    have hax : a=x*c := by dsimp [x]; group
    have hby : b=y*d := by dsimp [y]; group
    have hcd : ⁅c,y*d⁆=⁅c,d⁆ := by
      rw [commutatorElement_mul_right_eq_mul_conj,(hyc c).symm.commutator_eq,one_mul,
        (hyc ⁅c,d⁆).eq,mul_assoc,mul_inv_cancel,mul_one]
    rw [hax,hby,commutatorElement_mul_left_eq_conj_mul,hcd,(hxc (y*d)).commutator_eq,mul_one,
      (hxc ⁅c,d⁆).eq,mul_assoc,mul_inv_cancel,mul_one]
  have hle (S T : Subgroup H) [Group.IsPerfect S] (h : S.map f≤T.map f) : S≤T := by
    rw [←S.commutator_eq_self]
    refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
    obtain ⟨c,hc,hac⟩ := h (show f a ∈ S.map f from ⟨a,ha,rfl⟩)
    obtain ⟨d,hd,hbd⟩ := h (show f b ∈ S.map f from ⟨b,hb,rfl⟩)
    rw [hcomm hac.symm hbd.symm]
    exact T.mul_mem (T.mul_mem (T.mul_mem hc hd) (T.inv_mem hc)) (T.inv_mem hd)
  exact le_antisymm (hle S T he.le) (hle T S he.ge)

private theorem project_ker_is_central {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (project (ι:=ι)).ker≤Subgroup.center (MatUnit ι) := by
  intro U hU
  obtain ⟨c,hc⟩ : ∃ c : ℂˣ, U=scalarHom c*1 := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · letI := hι
      refine ⟨1, ?_⟩
      apply Units.ext
      funext i
      exact isEmptyElim i
    · letI := hι
      exact (project_eq_iff U 1).mp (by simpa using hU)
  rw [hc,mul_one]
  exact Subgroup.mem_center_iff.mpr fun V => (FormConventionBridge.scalarMatrixUnit_commute c V).symm

variable {F : Type} [Field F] [Finite F] [CharP F 2] {r ε : ℕ}
local notation "n" => (2*r+ε)

/-- The ordinary literal tensor lift and the transported, actual perfect
socle have the same full linear image on the nonreal charge. -/
theorem ordinary_charge_image_of_canonical_projective_recognition
    {H : Type*} [Group H] [Group.IsPerfect H]
    (h : UnitaryFieldData 2 1 F) (he : Even n) (hn : 8≤n)
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) (ζ : ℂ)
    (J : hypSU h r ε→*SUid (unitaryInvolution F 2 1) n) (hJ : Function.Surjective J)
    («Π» : hypSU h r ε→*ProjectiveMatrixGroup (Bits n)) (U : hypSU h r ε→MatUnit (Bits n))
    (hU : ∀ g, project (U g)=«Π» g) (hC : ∀ g, Commute (cubicChargeUnit n) (U g))
    (hA : ∀ g, RealizesAction (standardSystem n) (U g) (generalLinearWeilBinaryAction hF w hw n (J g).val))
    (S : H→*MatUnit (cubicChargeIndex n ζ))
    (hS : (project.comp S).range=(cubicChargeProjectiveAction ζ «Π» U hU hC).range)
    (W : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n) :
    ∃ (ρ : StandardSU F n→*MatUnit (Bits n)) (hρC : ∀ g, Commute (cubicChargeUnit n) (ρ g)),
      FiniteMomentCommutant.IsUnitary ρ ∧
      (∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw W g)) ∧
      S.range=((cubicChargeRestrictionUnit n ζ).comp
        (ρ.codRestrict (cubicChargeCentralizer n) (fun g => (cubicChargeCentralizingUnit (ρ g) (hρC g)).property))).range := by
  classical
  obtain ⟨ρ,hρ,hρA,hρP⟩ := exists_canonical_cubic_Weil_representation hF he hn w hw W
  have hρC (g : StandardSU F n) : Commute (cubicChargeUnit n) (ρ g) :=
    (commute_of_projective_commute (ρ g) (cubicChargeUnit n) (hρP g)
      (collectiveMatrix_trace_ne_zero _ _ canonicalCubicUnary_trace)).symm
  let κ := cubicChargeIndex n ζ
  let f := cubicChargeRestrictionUnit n ζ
  let R : StandardSU F n→*MatUnit κ := f.comp (ρ.codRestrict _
    (fun g => (cubicChargeCentralizingUnit (ρ g) (hρC g)).property))
  let Q := cubicChargeUnit n
  let a := generalLinearWeilBinaryAction hF w hw n
  let τ := canonicalCubicBinaryAction hF w hw n
  let e := binaryFieldLabelEquiv hF w hw n
  have hfree (x : BinaryLabel n) (hx : τ x=x) : x=1 := by
    apply e.injective
    rw [map_one]
    apply scalarLabel_fixedFree w hw
    have he := congrArg e hx
    change e (e.symm (linearLabelAction (scalarLinearAction w) (e x)))=e x at he
    rwa [e.apply_symm_apply] at he
  have hEq (g : hypSU h r ε) : project (ρ (W.symm (J g)))=«Π» g := by
    rw [←hU]
    apply commuting_lift_unique (standardSystem n) _ _ Q (a (J g).val) τ _ (hA g)
      (canonicalCubicBinaryAction_realized hF w hw) (hρP _) ((hC g).symm.map project) hfree
    have h := hρA (W.symm (J g))
    change RealizesAction (standardSystem n) (ρ (W.symm (J g))) (a (W (W.symm (J g))).val) at h
    rwa [W.apply_symm_apply] at h
  have hEqR (g : hypSU h r ε) :
      cubicChargeProjectiveAction ζ «Π» U hU hC g=project (R (W.symm (J g))) :=
    cubicChargeProjectiveAction_eq ζ «Π» U hU hC g _ (hρC _) (hEq g)
  have hRange : (project.comp R).range=(cubicChargeProjectiveAction ζ «Π» U hU hC).range := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨g,hg⟩ := hJ (W y)
      refine ⟨g,?_⟩
      rw [hEqR,hg,W.symm_apply_apply]
      rfl
    · rintro ⟨g,rfl⟩
      exact ⟨W.symm (J g),(hEqR g).symm⟩
  letI := standardSU_isPerfect hF (by omega : 4≤n)
  letI : Group.IsPerfect S.range := Group.IsPerfect.ofSurjective (f:=S.rangeRestrict) S.rangeRestrict_surjective
  letI : Group.IsPerfect R.range := Group.IsPerfect.ofSurjective (f:=R.rangeRestrict) R.rangeRestrict_surjective
  refine ⟨ρ,hρC,hρ,hρA,?_⟩
  change S.range=R.range
  apply perfect_subgroups_eq_of_same_central_image project project_ker_is_central
  rw [←MonoidHom.range_comp,←MonoidHom.range_comp,hS,hRange]

/-- At even natural rank the original perfect socle has, in the actual
nonreal charge coordinates, the ordinary canonical Weil subgroup itself. -/
theorem psu_two_moment_two_ordinary_canonical_charge_of_lie_model
    {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G→*Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2≤Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (eK : A.simpleSubgroup ≃* K) {m : ℕ} (he : Even m) (hm₀ : 8 ≤ m) (hK : LieModel K .PSU m 2 1)
    (ζ : ℂ) (hζ : ζ^3=1) (hζ₀ : ζ≠1) :
    let κ := cubicChargeIndex m ζ
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2) (hF : Nat.card F=4)
      (w : Fˣ) (hw : w≠1) (W : StandardSU F m ≃* SUid (unitaryInvolution F 2 1) m)
      (R : StandardSU F m→*MatUnit (Bits m)) (hRC : ∀ g, Commute (cubicChargeUnit m) (R g))
      (b : Basis ι ℂ (κ→ℂ)) (D : MatUnit ι) (S : G→*MatUnit κ),
      FiniteMomentCommutant.IsUnitary R ∧
      (∀ g, RealizesAction (standardSystem m) (R g) (canonicalWeilBinaryAction hF w hw W g)) ∧
      ((∀ g : G, jordanTargetCoordinates b (S g : Mat κ)=
          (D:Mat ι)*(ρ g).val*(↑D⁻¹:Mat ι)) ∨
       (∀ g : G, jordanTargetCoordinates b (S g : Mat κ)=
          ((D:Mat ι)*(ρ g⁻¹).val*(↑D⁻¹:Mat ι))ᵀ)) ∧
      (S.comp (socleLift A).subtype).range=((cubicChargeRestrictionUnit m ζ).comp
        (R.codRestrict (cubicChargeCentralizer m) (fun g => (cubicChargeCentralizingUnit (R g) (hRC g)).property))).range := by
  classical
  have hEven := he
  obtain ⟨r,hr⟩ := he
  have heq : m=2*r+0 := by omega
  rw [heq] at hEven hm₀ hK ⊢
  obtain ⟨F,_,_,_,h,hF,w,hw,J,«Π»,U,hU,hC,b,D,S,hJ,_,hAct,hS,hRange⟩ :=
    psu_two_moment_two_canonical_socle_of_lie_model ρ hρ hd hm A eK (by decide : (0:ℕ)≤1) hm₀ hK ζ hζ hζ₀
  letI := socleLift_perfect A
  obtain ⟨P,hP⟩ := exists_wittMatrix (p:=2) (f:=1) hF (2*r+0)
  let W := conjEquiv P hP
  obtain ⟨R,hRC,hRU,hRA,heq⟩ := ordinary_charge_image_of_canonical_projective_recognition h hEven hm₀
    hF w hw ζ J hJ «Π» U hU hC hAct (S.comp (socleLift A).subtype) hRange W
  exact ⟨F,inferInstance,inferInstance,inferInstance,hF,w,hw,W,R,hRC,b,D,S,hRU,hRA,hS,heq⟩

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
