import AdditiveDichotomyRebuild.NativeCanonicalWeilOrdinaryRecognition
import AdditiveDichotomyRebuild.NativeCyclicWeilChargeCRT
import AdditiveDichotomyRebuild.NativeCanonicalWeilIdentitySpinForm
import AdditiveDichotomyRebuild.NativeBinaryUnitaryLift
import CFSG.Open.StatedSUFieldChange
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv

/-! Reindex the ordinary recognition theorem by a specified standard
unitary cover and a specified canonical model on the actual charge. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Module Matrix GateSemantics ProjectiveTower NativeCanonicalWeilCenter NativeCanonicalWeilTypes
open NativeFiniteFourthMomentAlmostSimple NativeCanonicalWeilTrace NativeCanonicalWeilCentralizer
open NativeCanonicalPauliFrame NativePauliNormalizerTrace NativeCanonicalWeilOrbits
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective NativeResidualAlmostSimple
open NativeResidualTensorFactorsCentral CFSG.Blueprint CFSG.Assembly.LowTwoRank
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial CFSG.LinearGroups
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary
open scoped Matrix MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The literal matrix restriction of a given ordinary charge-preserving lift. -/
def actualChargeMatrixHom {H : Type*} [Group H] {n : ℕ}
    (ρ : H→*AmbientGroup n) (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g)) (ζ : ℂ) :
    H→*MatUnit (cubicChargeIndex n ζ) :=
  (cubicChargeRestrictionUnit n ζ).comp
    (ρ.codRestrict (cubicChargeCentralizer n) fun g => (cubicChargeCentralizingUnit (ρ g) (hρ g)).property)

@[simp] theorem actualChargeMatrixHom_apply {H : Type*} [Group H] {n : ℕ}
    (ρ : H→*AmbientGroup n) (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g)) (ζ : ℂ) (g : H) :
    actualChargeMatrixHom ρ hρ ζ g=
      cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (ρ g) (hρ g)) := rfl

variable {F : Type} [Field F] [Finite F] [CharP F 2] {r ε : ℕ}
local notation "n" => (2*r+ε)

/-- The actual degree-preserving identification with any given pinned
canonical lift holds on each individual natural element. -/
theorem cubicChargeProjectiveAction_eq_given_ordinary
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) (ζ : ℂ)
    {H : Type*} [Group H] (J : H→*SUid (unitaryInvolution F 2 1) n)
    («Π» : H→*ProjectiveMatrixGroup (Bits n)) (U : H→MatUnit (Bits n))
    (hU : ∀ g, project (U g)=«Π» g) (hC : ∀ g, Commute (cubicChargeUnit n) (U g))
    (hA : ∀ g, RealizesAction (standardSystem n) (U g) (generalLinearWeilBinaryAction hF w hw n (J g).val))
    (W : StandardSU F n≃*SUid (unitaryInvolution F 2 1) n)
    (ρ : StandardSU F n→*AmbientGroup n) (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hρA : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw W g))
    (g : H) : cubicChargeProjectiveAction ζ «Π» U hU hC g=project (actualChargeMatrixHom ρ hρ ζ (W.symm (J g))) := by
  let a := generalLinearWeilBinaryAction hF w hw n
  let τ := canonicalCubicBinaryAction hF w hw n
  let e := binaryFieldLabelEquiv hF w hw n
  have hf (x : BinaryLabel n) (hx : τ x=x) : x=1 := by
    apply e.injective
    rw [map_one]
    apply scalarLabel_fixedFree w hw
    have he := congrArg e hx
    change e (e.symm (linearLabelAction (scalarLinearAction w) (e x)))=e x at he
    rwa [e.apply_symm_apply] at he
  let k := W.symm (J g)
  have hρk : RealizesAction (standardSystem n) (ρ k) (a (J g).val) := by
    have ht := hρA k
    change RealizesAction (standardSystem n) (ρ k) (a (W (W.symm (J g))).val) at ht
    rwa [W.apply_symm_apply] at ht
  have hp : project (ρ k)=«Π» g := by
    rw [←hU]
    exact commuting_lift_unique (standardSystem n) _ _ (cubicChargeUnit n) _ τ hρk (hA g)
      (canonicalCubicBinaryAction_realized hF w hw) ((hρ k).symm.map project) ((hC g).symm.map project) hf
  exact cubicChargeProjectiveAction_eq ζ «Π» U hU hC g (ρ k) (hρ k) hp

/-- The actual large binary hyperbolic cover is perfect. -/
theorem hypSU_isPerfect_of_std_coordinates (hn : 8≤n) (hF : Nat.card F=4)
    (h : UnitaryFieldData 2 1 F) (W : StandardSU F n≃*SUid (unitaryInvolution F 2 1) n) :
    Group.IsPerfect (hypSU h r ε) := by
  obtain ⟨b,J,hJ,_,_,hAct⟩ := exists_hyp_orthonormal_coordinates (r := r) (ε := ε) h
  have hJi : Function.Injective J := by
    intro g k hg
    apply hypUnitary_eq_of_action h
    intro x
    apply b.equivFun.injective
    rw [hAct,hAct,hg]
  let e := MulEquiv.ofBijective J ⟨hJi,hJ⟩
  letI := standardSU_isPerfect hF (by omega : 4≤n)
  letI : Group.IsPerfect (SUid (unitaryInvolution F 2 1) n) :=
    Group.IsPerfect.ofSurjective (f:=W.toMonoidHom) W.surjective
  exact Group.IsPerfect.ofSurjective (f:=e.symm.toMonoidHom) e.symm.surjective

/-- A prescribed quotient map of binary standard SU lifts surjectively
through a finite perfect central cover. -/
theorem lift_given_standardSU_through_perfect_central
    (hn : 8≤n) (he : Even n) (hF : Nat.card F=4)
    {H Q : Type} [Group H] [Finite H] [Group.IsPerfect H] [Group Q]
    (π : H→*Q) (hπ : Function.Surjective π) (hc : π.ker≤Subgroup.center H)
    (q : StandardSU F n→*Q) (hq : Function.Surjective q) :
    ∃ L : StandardSU F n→*H, Function.Surjective L ∧ π.comp L=q := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e := equivStatedSU (p:=2) (f:=1) (show Nat.card F=(2^1)^2 from hF) n
  obtain ⟨L₀,hL₀,_⟩ := NativeBinaryUnitaryLift.statedSU_existsUnique_lift_of_central_two
    (show Nat.card F=(2^1)^2 from hF) he hn hπ hc (q.comp e.symm.toMonoidHom)
  let L := L₀.comp e.toMonoidHom
  have hL : π.comp L=q := by
    ext g
    have hg := DFunLike.congr_fun hL₀ (e g)
    change π (L₀ (e g))=q (e.symm (e g)) at hg
    rwa [e.symm_apply_apply] at hg
  have hgen : Subgroup.closure (Set.range (π ∘ L))=⊤ := by
    have heq : π ∘ L=q := funext (DFunLike.congr_fun hL)
    rw [heq,hq.range_eq,Subgroup.closure_univ]
  have htop := centralPerfect_generators_lift π hc L hgen
  change Subgroup.closure (L.range:Set H)=⊤ at htop
  rw [Subgroup.closure_eq] at htop
  exact ⟨L,L.range_eq_top.mp htop,hL⟩

/-- Lift the given standard cover to the same hyperbolic coordinates
as the root recognition. The lift surjects onto the perfect layer. -/
theorem lift_given_standardSU_to_hypSU (h : UnitaryFieldData 2 1 F) (hn : 8≤n) (he : Even n)
    (hF : Nat.card F=4) (W : StandardSU F n≃*SUid (unitaryInvolution F 2 1) n)
    (q : StandardSU F n→*hypPSU h r ε) (hq : Function.Surjective q) :
    ∃ L : StandardSU F n→*hypSU h r ε, Function.Surjective L ∧ (hypProj h r ε).comp L=q := by
  letI := hypSU_isPerfect_of_std_coordinates hn hF h W
  have hc : (hypProj h r ε).ker≤Subgroup.center (hypSU h r ε) := by
    rw [ker_hypProj]
    exact normOneScalars_le_center h _ _
  exact lift_given_standardSU_through_perfect_central hn he hF (hypProj h r ε)
    (hypProj_surjective h r ε) hc q hq

/-- The fixed standard indexing lifts through the original perfect
socle, so no ordinary graph-to-cover map needs to be assumed. -/
theorem lift_given_standardSU_to_original_socle {G : Type} [Group G] [Finite G]
    (hn : 8≤n) (he : Even n) (hF : Nat.card F=4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (q : StandardSU F n→*A.simpleSubgroup) (hq : Function.Surjective q) :
    ∃ L : StandardSU F n→*socleLift A, Function.Surjective L ∧ (socleLiftProjection A).comp L=q := by
  letI := socleLift_perfect A
  exact lift_given_standardSU_through_perfect_central hn he hF (socleLiftProjection A)
    (socleLiftProjection_surjective A) (socleLiftProjection_ker_central A) q hq

/-- Pointwise projective recognition over a specified source cover gives
one actual indexing automorphism of that cover and exact ordinary matrices. -/
theorem given_standardSU_charge_reparameterization
    (h : UnitaryFieldData 2 1 F) (hn : 8≤n) (he : Even n)
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) (ζ : ℂ)
    (J : hypSU h r ε→*SUid (unitaryInvolution F 2 1) n) (hJ : Function.Surjective J)
    («Π» : hypSU h r ε→*ProjectiveMatrixGroup (Bits n)) (U : hypSU h r ε→MatUnit (Bits n))
    (hU : ∀ g, project (U g)=«Π» g) (hC : ∀ g, Commute (cubicChargeUnit n) (U g))
    (hA : ∀ g, RealizesAction (standardSystem n) (U g) (generalLinearWeilBinaryAction hF w hw n (J g).val))
    (W : StandardSU F n≃*SUid (unitaryInvolution F 2 1) n)
    (ρ : StandardSU F n→*AmbientGroup n) (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hρA : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw W g))
    (q : StandardSU F n→*hypPSU h r ε) (hq : Function.Surjective q)
    (S : StandardSU F n→*MatUnit (cubicChargeIndex n ζ))
    (hMatch : ∀ g z, hypProj h r ε z=q g→project (S g)=cubicChargeProjectiveAction ζ «Π» U hU hC z) :
    ∃ a : MulAut (StandardSU F n), S=(actualChargeMatrixHom ρ hρ ζ).comp a.toMonoidHom := by
  obtain ⟨L,hL,hqL⟩ := lift_given_standardSU_to_hypSU h hn he hF W q hq
  let f := W.symm.toMonoidHom.comp (J.comp L)
  have hf : Function.Surjective f := W.symm.surjective.comp (hJ.comp hL)
  let a := MulEquiv.ofBijective f (Finite.surjective_iff_bijective.mp hf)
  refine ⟨a,?_⟩
  letI := standardSU_isPerfect hF (by omega : 4≤n)
  apply CFSG.LieType.Steinberg.eq_of_comp_eq_of_isPerfect
    (show (project (ι:=cubicChargeIndex n ζ)).ker≤Subgroup.center (MatUnit (cubicChargeIndex n ζ)) from by
      intro U hU
      rcases isEmpty_or_nonempty (cubicChargeIndex n ζ) with hι | hι
      · letI := hι
        apply Subgroup.mem_center_iff.mpr
        intro V
        apply Units.ext
        funext i
        exact isEmptyElim i
      · letI := hι
        obtain ⟨c,hc⟩ := (project_eq_iff U 1).mp (by simpa using hU)
        rw [hc,mul_one]
        exact Subgroup.mem_center_iff.mpr fun V =>
          (FormConventionBridge.scalarMatrixUnit_commute c V).symm)
  ext x
  exact (hMatch x (L x) (DFunLike.congr_fun hqL x)).trans
    (cubicChargeProjectiveAction_eq_given_ordinary hF w hw ζ J «Π» U hU hC hA W ρ hρ hρA (L x))

/-- Exact matrix conjugacy by a fixed invertible matrix is the
ordinary intertwining relation on the literal, unrebased eigenspace. -/
theorem ordinary_charge_match_of_coordinate_conjugacy {H : Type} [Group H] {m : ℕ}
    (σ ρ : H→*AmbientGroup m)
    (hσ : ∀ g, Commute (cubicChargeUnit m) (σ g))
    (hρ : ∀ g, Commute (cubicChargeUnit m) (ρ g))
    (ζ : ℂ) (C : MatUnit (cubicChargeIndex m ζ))
    (he : ∀ g, C*actualChargeMatrixHom σ hσ ζ g*C⁻¹=actualChargeMatrixHom ρ hρ ζ g) :
    ∃ E : cubicChargeEigenspace m ζ≃ₗ[ℂ]cubicChargeEigenspace m ζ,
      ∀ g x, E (actualCubicChargeAction σ hσ ζ g x)=actualCubicChargeAction ρ hρ ζ g (E x) := by
  let V := cubicChargeEigenspace m ζ
  let M := (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)).symm
  let E : V≃ₗ[ℂ]V :=
    { toFun := M C.val
      invFun := M C.inv
      left_inv := fun x => by
        change (M C.inv*M C.val) x=x
        rw [←map_mul,C.inv_val,map_one]
        rfl
      right_inv := fun x => by
        change (M C.val*M C.inv) x=x
        rw [←map_mul,C.val_inv,map_one]
        rfl
      map_add' := map_add (M C.val)
      map_smul' := map_smul (M C.val) }
  refine ⟨E,fun g x => ?_⟩
  let A := actualChargeMatrixHom σ hσ ζ g
  let B := actualChargeMatrixHom ρ hρ ζ g
  have hm : C*A=B*C := by
    rw [←show C*A*C⁻¹=B from he g]
    group
  have hh := congrArg (fun U : MatUnit (cubicChargeIndex m ζ) => M U.val) hm
  change M (C.val*A.val)=M (B.val*C.val) at hh
  rw [map_mul,map_mul] at hh
  have hA : M A.val=actualCubicChargeAction σ hσ ζ g := by
    change M (cubicChargeRestrictionUnit m ζ (cubicChargeCentralizingUnit (σ g) (hσ g))).val = _
    rw [cubicChargeRestrictionUnit_val]
    exact M.apply_symm_apply _
  have hB : M B.val=actualCubicChargeAction ρ hρ ζ g := by
    change M (cubicChargeRestrictionUnit m ζ (cubicChargeCentralizingUnit (ρ g) (hρ g))).val = _
    rw [cubicChargeRestrictionUnit_val]
    exact M.apply_symm_apply _
  rw [hA,hB] at hh
  exact congrArg (fun f : Module.End ℂ V => f x) hh

/-- After exact recognition in the fixed matrix coordinates, reindex
the physical canonical action and return the ordinary charge intertwiner. -/
theorem ordinary_charge_match_reindexed {H : Type} [Group H] {m : ℕ}
    (σ ρ : H→*AmbientGroup m)
    (hσ : ∀ g, Commute (cubicChargeUnit m) (σ g))
    (hρ : ∀ g, Commute (cubicChargeUnit m) (ρ g))
    (ζ : ℂ) (C : MatUnit (cubicChargeIndex m ζ)) (a : MulAut H)
    (he : ∀ g, C*actualChargeMatrixHom σ hσ ζ g*C⁻¹=actualChargeMatrixHom ρ hρ ζ (a g)) :
    ∃ E : cubicChargeEigenspace m ζ≃ₗ[ℂ]cubicChargeEigenspace m ζ,
      ∀ g x, E (actualCubicChargeAction σ hσ ζ g x)=actualCubicChargeAction ρ hρ ζ (a g) (E x) :=
  ordinary_charge_match_of_coordinate_conjugacy σ (ρ.comp a.toMonoidHom) hσ
    (fun g => hρ (a g)) ζ C he

/-- On a given canonical ordinary lift spin acts exactly, even when the
ordinary charge comparison first gives the contragredient. -/
theorem spin_fixes_given_canonical_standardSU
    (hF : Nat.card F=4) (hn : 4≤n) (w : Fˣ) (hw : w≠1)
    (W : StandardSU F n≃*SUid (unitaryInvolution F 2 1) n)
    (ρ : StandardSU F n→*AmbientGroup n) (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hA : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw W g)) :
    (spinOnUnits n).comp ρ=ρ := by
  apply lift_eq_of_projective_eq hF hn
  intro g
  exact canonicalNaturalLift_spin_projective hF w hw (W g).val (ρ g) (hA g) (hρ g)

/-- The hyperbolic model can be chosen over the already pinned field of
the given StandardSU action, rather than the field existential in LieModel. -/
theorem psu_two_hypPSU_over_given_field
    (h : UnitaryFieldData 2 1 F) {K : Type} [Group K] (hn : 8≤n)
    (hK : LieModel K .PSU n 2 1) : Nonempty (K≃*hypPSU h r ε) := by
  obtain ⟨-,F₀,_,_,hF₀,⟨e₀⟩⟩ := hK.statedClassicalModel (by decide)
  letI : Fintype F₀ := Fintype.ofFinite _
  letI : Fintype F := Fintype.ofFinite _
  have hc : Fintype.card F₀=Fintype.card F := by
    rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,hF₀,h.card]
    norm_num
  let eF := FiniteField.ringEquivOfCardEq hc
  obtain ⟨R,hR⟩ := exists_isHypTransport (r:=r) (ε:=ε) h
  exact ⟨(e₀.trans (CFSG.Open.StatedSUFieldChange.statedProjSUEquiv eF n (2^1))).trans
    (hypPSUEquivStatedProj h hR (by omega)).symm⟩

/-- A perfect original cover with the specified projective socle image
canonically factors into that original perfect socle lift. -/
theorem factor_given_perfect_cover_into_socleLift {G H : Type*} [Group G] [Group H] [Group.IsPerfect H]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (γ : H→*G)
    (hγ : ((QuotientGroup.mk' (Subgroup.center G)).comp γ).range=A.simpleSubgroup) :
    ∃ ℓ : H→*socleLift A, (socleLift A).subtype.comp ℓ=γ ∧
      Function.Surjective ((socleLiftProjection A).comp ℓ) := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  letI : Group.IsPerfect γ.range :=
    Group.IsPerfect.ofSurjective (f:=γ.rangeRestrict) γ.rangeRestrict_surjective
  have hPre : γ.range≤A.simpleSubgroup.comap π := by
    rintro _ ⟨x,rfl⟩
    change π (γ x)∈A.simpleSubgroup
    rw [←hγ]
    exact ⟨x,rfl⟩
  have hL : γ.range ≤ socleLift A := by
    rw [←γ.range.commutator_eq_self]
    exact Subgroup.commutator_mono hPre hPre
  let ℓ := γ.codRestrict (socleLift A) (fun x => hL ⟨x,rfl⟩)
  refine ⟨ℓ,rfl,?_⟩
  intro a
  have ha : a.val∈(π.comp γ).range := hγ.symm ▸ a.property
  obtain ⟨x,hx⟩ := ha
  exact ⟨x,Subtype.ext hx⟩

/-- Matrix realization of the ambient coordinate change, using the
pinned Skolem–Noether theorem for endomorphism algebras. -/
theorem matrix_algEquiv_is_inner {I : Type*} [Fintype I] [DecidableEq I]
    (f : Mat I≃ₐ[ℂ]Mat I) :
    ∃ C : MatUnit I, ∀ X : Mat I, f X=(C:Mat I)*X*(↑C⁻¹:Mat I) := by
  let L := Matrix.toLinAlgEquiv' (R := ℂ) («n» := I)
  let g := L.symm.trans (f.trans L)
  obtain ⟨E,hE⟩ := AlgEquiv.eq_linearEquivConjAlgEquiv g
  let U := LinearMap.GeneralLinearGroup.ofLinearEquiv E
  let C := Units.map L.symm.toMonoidHom U
  refine ⟨C,fun X => L.injective ?_⟩
  have h := DFunLike.congr_fun hE (L X)
  change L (f (L.symm (L X)))=E.conjAlgEquiv ℂ (L X) at h
  rw [L.symm_apply_apply] at h
  rw [h,LinearEquiv.conjAlgEquiv_apply,map_mul,map_mul]
  change _=L (L.symm E.toLinearMap)*L X*L (L.symm E.symm.toLinearMap)
  rw [L.apply_symm_apply,L.apply_symm_apply]
  rfl

/-- An exact ordinary intertwiner on a literal charge supplies the
single invertible matrix required by CubicChargeMatrixComparison. -/
theorem coordinate_conjugacy_of_ordinary_charge_match {H : Type} [Group H] {m : ℕ}
    (σ ρ : H→*AmbientGroup m)
    (hσ : ∀ g, Commute (cubicChargeUnit m) (σ g))
    (hρ : ∀ g, Commute (cubicChargeUnit m) (ρ g))
    (ζ : ℂ) (E : cubicChargeEigenspace m ζ≃ₗ[ℂ]cubicChargeEigenspace m ζ)
    (hE : ∀ g x, E (actualCubicChargeAction σ hσ ζ g x)=actualCubicChargeAction ρ hρ ζ g (E x)) :
    ∃ C : MatUnit (cubicChargeIndex m ζ), ∀ g,
      C*actualChargeMatrixHom σ hσ ζ g*C⁻¹=actualChargeMatrixHom ρ hρ ζ g := by
  let V := cubicChargeEigenspace m ζ
  let L := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)
  let C := Units.map L.toMonoidHom (LinearMap.GeneralLinearGroup.ofLinearEquiv E)
  refine ⟨C,fun g => ?_⟩
  let A := actualChargeMatrixHom σ hσ ζ g
  let B := actualChargeMatrixHom ρ hρ ζ g
  let S : Module.End ℂ V := actualCubicChargeAction σ hσ ζ g
  let T : Module.End ℂ V := actualCubicChargeAction ρ hρ ζ g
  have hA : L S=A.val := rfl
  have hB : L T=B.val := rfl
  have he :
      (E.toLinearMap : Module.End ℂ V)*S = T*(E.toLinearMap : Module.End ℂ V) := by
    apply LinearMap.ext
    intro x
    exact hE g x
  have hc := congrArg L he
  rw [map_mul,map_mul,hA,hB] at hc
  have hh : C*A=B*C := Units.ext hc
  change C*A*C⁻¹=B
  rw [hh,mul_inv_cancel_right]

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
