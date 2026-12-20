import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUIdentityChargeJordan
import AdditiveDichotomyRebuild.NativeMatrixSymmetricJordanConjugacy
import AdditiveDichotomyRebuild.NativeCanonicalWeilOrdinaryRecognition

/-! At even natural rank, the symmetric moment-three source is identified
with the ordinary canonical Weil action on the actual identity charge. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Matrix GateSemantics ProjectiveTower NativeResidualAlmostSimple
open CFSG.Blueprint CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeClassTwoOperatorSystemRepresentatives NativeCanonicalPauliFrame
open NativeCanonicalWeilCenter NativeCyclicChargeNormalizer NativeCanonicalWeilTypes
open NativePauliNormalizerTrace NativeCanonicalWeilOrbits
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The original and canonical identity charges agree at each element
with the same natural PSU quotient label. -/
theorem psu_two_moment_three_even_canonical_socle
    (ρ : G→*Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ) (hd : 3≤Fintype.card ι)
    (B : MatUnit ι) (hB : ∀ g, (ρ g).val*(B:Mat ι)*(ρ g).val.transpose=(B:Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K] (eK : A.simpleSubgroup ≃* K)
    {F : Type} [Field F] [Finite F] [CharP F 2] {r ε : ℕ} (h : UnitaryFieldData 2 1 F)
    (hε : ε≤1) (hn : 8≤2*r+ε) (he : Even (2*r+ε)) (hK : LieModel K .PSU (2*r+ε) 2 1)
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) (p : Placement 4 (2*r+ε))
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (T : UnitaryLines h r ε→socleLift A)
    (η : G→*Equiv.Perm (UnitaryLines h r ε)) (hT₂ : ∀ L, T L^2=1)
    (hTnc : ∀ L, (T L).val∉Subgroup.center G)
    (hT : ∀ L, u (socleLiftProjection A (T L))=hypProjectiveLineTransvection h (by omega) L)
    (hη : ∀ g L, g*(T L).val*g⁻¹=(T (η g L)).val)
    (hinner : ∀ q : hypPSU h r ε, ∃ g : G, η g=hypProjLineAction h r ε q) :
    let n := 2*r+ε
    let k := cubicChargeIndex n 1
    ∃ (J : hypSU h r ε→*SUid (unitaryInvolution F 2 1) n)
      («Π» : hypSU h r ε→*ProjectiveMatrixGroup (Bits n)) (U : hypSU h r ε→MatUnit (Bits n))
      (hU : ∀ g, project (U g)=«Π» g) (hC : ∀ g, Commute (cubicChargeUnit n) (U g))
      (b : Basis ι ℂ (ι→ℂ)) (c : Basis ι ℂ (k→ℂ)) (D : MatUnit ι) (S : G→*MatUnit k),
      Function.Surjective J ∧
      (∀ g, RealizesAction (standardSystem n) (U g) (generalLinearWeilBinaryAction hF w hw n (J g).val)) ∧
      (∀ g, jordanTargetCoordinates c (S g : Mat k)=
        (D:Mat ι)*jordanTargetCoordinates b (ρ g).val*(↑D⁻¹:Mat ι)) ∧
      ((project.comp S).comp (socleLift A).subtype).range=(cubicChargeProjectiveAction 1 «Π» U hU hC).range ∧
      ∀ (g : socleLift A) (z : hypSU h r ε),
        hypProj h r ε z=u (socleLiftProjection A g)→
        project (S g.val)=cubicChargeProjectiveAction 1 «Π» U hU hC z := by
  classical
  let n := 2*r+ε
  let k := cubicChargeIndex n 1
  let X := UnitaryLines h r ε
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  letI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hs : (-1:ℂ)^n=1 := he.neg_one_pow
  obtain ⟨hBs,hDegree⟩ := psu_two_moment_three_exact_degree_of_actual_form ρ hρ hd (B:Mat ι) B.ne_zero hB hm A eK hn hK
  have hCard : Fintype.card ι=Fintype.card k := by
    have hCan := identity_cubic_sector_degree n
    rw [Fintype.card_fin]
    change 3*(finrank ℂ (cubicChargeEigenspace n 1):ℤ)=(2:ℤ)^n+2*(-1:ℤ)^n at hCan
    have hOriginal := hDegree
    change 3*(Fintype.card ι:ℤ)=(2:ℤ)^n+2*(-1:ℤ)^n at hOriginal
    omega
  obtain ⟨J,«Π»,U,V,hVC,C,R₀,S₀,Φ,hJ,hJs,hUd,hV,hr,hCs,hΦ₁,hΦ,hΦJ⟩ :=
    psu_two_moment_three_identity_charge_jordan ρ hρ hd B hB hm A eK h hε hn hK hF w hw p
      u T η hT₂ hTnc hT hη hinner
  have hBsym : (B:Mat ι).transpose=(B:Mat ι) := by rwa [hs,one_smul] at hBs
  have hCsym : (C:Mat k).transpose=(C:Mat k) := by rwa [hs,one_smul] at hCs
  obtain ⟨b,c,D,hD⟩ := matrix_symmetric_form_jordan_similarity B C hCard hBsym hCsym Φ hΦJ
  let QB := jordanTargetCoordinates b
  let QC := jordanTargetCoordinates c
  let g := (Units.map QC.symm.toMonoidHom).comp
    ((MulAut.conj D).toMonoidHom.comp (Units.map QB.toMonoidHom))
  let S := g.comp (matrixUnitHom ρ)
  have hS (x : G) : QC (S x : Mat k)=(D:Mat ι)*QB (ρ x).val*(↑D⁻¹:Mat ι) := by
    change QC (QC.symm ((D:Mat ι)*QB (ρ x).val*(↑D⁻¹:Mat ι)))=_
    rw [QC.apply_symm_apply]
  have hSroot (L : X) : S (T L).val=cubicChargeRestrictionUnit n 1 (cubicChargeCentralizingUnit (V L) (hVC L)) := by
    apply Units.ext
    apply QC.injective
    rw [hS]
    have hD' := hD (R₀ L)
    change QC (Φ (R₀ L)).val=(D:Mat ι)*QB (R₀ L).val*(↑D⁻¹:Mat ι) at hD'
    rw [hΦ,(hr L).1,(hr L).2] at hD'
    exact hD'.symm
  let hU (z : hypSU h r ε) := (hUd z).1
  let hC (z : hypSU h r ε) := (hUd z).2.1
  let σ := cubicChargeProjectiveAction 1 «Π» U hU hC
  let P := S.comp (socleLift A).subtype
  let W₀ := hypUnitaryLineTransvection h (by omega : 3≤n)
  have hEq (L : X) : (project.comp P) (T L)=σ (W₀ L) := by
    rw [cubicChargeProjectiveAction_eq 1 «Π» U hU hC (W₀ L) (V L) (hVC L) (hV L)]
    exact congrArg project (hSroot L)
  have hRange : (project.comp P).range=σ.range := by
    rw [range_eq_generated_of_closure_top (project.comp P) T
      (psu_two_original_line_lifts_generate h A hn u T hT),
      range_eq_generated_of_closure_top σ W₀ (hypUnitaryLineTransvections_generate h hn)]
    exact congrArg Subgroup.closure (congrArg Set.range (funext hEq))
  let σ₀ := QuotientGroup.lift (hypScalars h r ε) σ
    (hypScalars_le_ker_cubicChargeProjectiveAction h 1 (by norm_num) hF w hw J hJs «Π» U hU hC
      (fun g => (hUd g).2.2))
  let π := u.toMonoidHom.comp (socleLiftProjection A)
  have hmatch : project.comp P=σ₀.comp π :=
    MonoidHom.eq_of_eqOn_dense (psu_two_original_line_lifts_generate h A hn u T hT) (by
      rintro _ ⟨L,rfl⟩
      change (project.comp P) (T L)=σ₀ (u (socleLiftProjection A (T L)))
      rw [hT]
      exact hEq L)
  refine ⟨J,«Π»,U,hU,hC,b,c,D,S,hJ,fun g => (hUd g).2.2,hS,hRange,?_⟩
  intro g z hz
  change (project.comp P) g=σ₀ (hypProj h r ε z)
  rw [hmatch,MonoidHom.comp_apply,hz]
  rfl

/-- Literal ordinary recognition in the symmetric binary-unitary case,
with the original and target column bases in the output. -/
theorem psu_two_moment_three_even_ordinary_canonical_socle
    (ρ : G→*Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ) (hd : 3≤Fintype.card ι)
    (B : MatUnit ι) (hB : ∀ g, (ρ g).val*(B:Mat ι)*(ρ g).val.transpose=(B:Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K] (eK : A.simpleSubgroup ≃* K)
    {F : Type} [Field F] [Finite F] [CharP F 2] {r ε : ℕ} (h : UnitaryFieldData 2 1 F)
    (hε : ε≤1) (hn : 8≤2*r+ε) (he : Even (2*r+ε)) (hK : LieModel K .PSU (2*r+ε) 2 1)
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) (p : Placement 4 (2*r+ε))
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (T : UnitaryLines h r ε→socleLift A)
    (η : G→*Equiv.Perm (UnitaryLines h r ε)) (hT₂ : ∀ L, T L^2=1)
    (hTnc : ∀ L, (T L).val∉Subgroup.center G)
    (hT : ∀ L, u (socleLiftProjection A (T L))=hypProjectiveLineTransvection h (by omega) L)
    (hη : ∀ g L, g*(T L).val*g⁻¹=(T (η g L)).val)
    (hinner : ∀ q : hypPSU h r ε, ∃ g : G, η g=hypProjLineAction h r ε q) :
    let n := 2*r+ε
    let k := cubicChargeIndex n 1
    ∃ (W : StandardSU F n≃*SUid (unitaryInvolution F 2 1) n)
      (R : StandardSU F n→*MatUnit (Bits n)) (hRC : ∀ g, Commute (cubicChargeUnit n) (R g))
      (b : Basis ι ℂ (ι→ℂ)) (c : Basis ι ℂ (k→ℂ)) (D : MatUnit ι) (S : G→*MatUnit k),
      FiniteMomentCommutant.IsUnitary R ∧
      (∀ g, RealizesAction (standardSystem n) (R g) (canonicalWeilBinaryAction hF w hw W g)) ∧
      (∀ g, jordanTargetCoordinates c (S g : Mat k)=
        (D:Mat ι)*jordanTargetCoordinates b (ρ g).val*(↑D⁻¹:Mat ι)) ∧
      (S.comp (socleLift A).subtype).range=((cubicChargeRestrictionUnit n 1).comp
        (R.codRestrict (cubicChargeCentralizer n) (fun g => (cubicChargeCentralizingUnit (R g) (hRC g)).property))).range := by
  let n := 2*r+ε
  obtain ⟨J,«Π»,U,hU,hC,b,c,D,S,hJ,hA,hS,hRange,_⟩ :=
    psu_two_moment_three_even_canonical_socle ρ hρ hd B hB hm A eK h hε hn he hK hF w hw p
      u T η hT₂ hTnc hT hη hinner
  letI := socleLift_perfect A
  obtain ⟨A₀,hA₀⟩ := exists_wittMatrix (p:=2) (f:=1) hF n
  let W := conjEquiv A₀ hA₀
  have hRange' : (project.comp (S.comp (socleLift A).subtype)).range=
      (cubicChargeProjectiveAction 1 «Π» U hU hC).range := hRange
  obtain ⟨R,hRC,hRU,hRA,hRP⟩ := ordinary_charge_image_of_canonical_projective_recognition h he hn
    hF w hw 1 J hJ «Π» U hU hC hA (S.comp (socleLift A).subtype) hRange' W
  exact ⟨W,R,hRC,b,c,D,S,hRU,hRA,hS,hRP⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
