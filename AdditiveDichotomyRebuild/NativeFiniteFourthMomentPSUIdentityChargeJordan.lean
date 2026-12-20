import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUFormGram
import AdditiveDichotomyRebuild.NativeMatrixFormFixedRootJordan
import AdditiveDichotomyRebuild.NativeCanonicalWeilIdentitySpinForm
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUAxisAction

/-! Literal identity-charge comparison for the original real or
quaternionic, moment-three binary unitary source. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open FiniteMomentCommutant NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module NativeResidualAlmostSimple
open NativeCanonicalWeilCenter NativeCyclicChargeNormalizer NativeCanonicalWeilTypes
open NativeCanonicalPauliFrame NativeExtraspecialPauliFrameProjective GateSemantics ProjectiveTower
open Matrix CFSG.Blueprint CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits NativePauliNormalizerTrace
open NativeCanonicalWeilCentralizer (realizesAction_iff)
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

private theorem commute_of_involutive_conjugation {I : Type*} [Fintype I] [DecidableEq I]
    (M N : Mat I) (hM : M*M=1) (h : M*N*M=N) : Commute M N := by
  have he := congrArg (· * M) h
  change M*N=N*M
  rwa [Matrix.mul_assoc (M*N) M M,hM,Matrix.mul_one] at he

private theorem identity_traceFree_mem_formFixedTraceless {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] (B : MatUnit I)
    (M : Mat I) (hM : formAdjoint B M=M) :
    (traceFree M).val∈formFixedTraceless B := by
  apply (mem_formFixedTraceless B _).mpr
  refine ⟨(traceFree M).property,?_⟩
  change formAdjoint B (M-(Matrix.trace M/(Fintype.card I:ℂ))•(1:Mat I))=
    M-(Matrix.trace M/(Fintype.card I:ℂ))•(1:Mat I)
  rw [map_sub,map_smul,formAdjoint_one,hM]

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

omit [Fintype G] in
private theorem involution_fixed_of_form (B : MatUnit ι) (M : Mat ι) (hM : M*M=1)
    (hB : M*(B:Mat ι)*M.transpose=(B:Mat ι)) : M∈formFixedMatrices B := by
  apply (mem_formFixedMatrices B M).mpr
  have he := congrArg (M * ·) hB
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hM,Matrix.one_mul] at he
  rw [formAdjoint_apply,he,Matrix.mul_assoc,←Units.val_mul,
    mul_inv_cancel,Units.val_one,Matrix.mul_one]

/-- The form-fixed Jordan algebra of the actual moment-three source is
identified with that on the literal canonical identity charge, root by root. -/
theorem psu_two_moment_three_identity_charge_jordan
    (ρ : G→*Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ) (hd : 3≤Fintype.card ι)
    (B : MatUnit ι) (hB : ∀ g, (ρ g).val*(B:Mat ι)*(ρ g).val.transpose=(B:Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K] (eK : A.simpleSubgroup ≃* K)
    {F : Type} [Field F] [Finite F] [CharP F 2] {r ε : ℕ} (h : UnitaryFieldData 2 1 F)
    (hε : ε≤1) (hn : 8≤2*r+ε) (hK : LieModel K .PSU (2*r+ε) 2 1)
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
      (V : UnitaryLines h r ε→MatUnit (Bits n)) (hVC : ∀ L, Commute (cubicChargeUnit n) (V L))
      (C : MatUnit k) (R : UnitaryLines h r ε→formFixedMatrices B) (S : UnitaryLines h r ε→formFixedMatrices C)
      (Φ : formFixedMatrices B≃ₗ[ℂ]formFixedMatrices C),
      Function.Surjective J ∧
      (∀ z ∈ hypScalars h r ε, ∃ c : Fˣ, (J z).val.val=(c:F)•1) ∧
      (∀ g, project (U g)=«Π» g ∧ Commute (cubicChargeUnit n) (U g) ∧
        RealizesAction (standardSystem n) (U g) (generalLinearWeilBinaryAction hF w hw n (J g).val)) ∧
      (∀ L, project (V L)=«Π» (hypUnitaryLineTransvection h (by omega) L)) ∧
      (∀ L, (R L).val=(ρ (T L).val).val ∧
        (S L).val=(cubicChargeRestrictionUnit n 1 (cubicChargeCentralizingUnit (V L) (hVC L)):Mat k)) ∧
      (C:Mat k).transpose=((-1:ℂ)^n)•(C:Mat k) ∧
      Φ (formFixedOne B)=formFixedOne C ∧ (∀ L, Φ (R L)=S L) ∧
      ∀ M N, Φ (formFixedJordan B M N)=formFixedJordan C (Φ M) (Φ N) := by
  classical
  let n := 2*r+ε
  let X : Type := ↥(UnitaryLines h r ε)
  let k := cubicChargeIndex n 1
  let d := Fintype.card ι
  let a := (2:ℕ)^(n-2)
  let s := (-1:ℤ)^n
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  letI : Fintype X := Fintype.ofFinite _
  let f := (Units.coeHom (Mat ι)).comp ((matrixUnitHom ρ).comp (socleLift A).subtype)
  let Q (L : X) : Mat ι := f (T L)
  have hQval (L : X) : Q L=(ρ (T L).val).val := rfl
  let third (L M : X) := hypUnitaryLineTransvection h (by omega : 3≤n) L • M
  have hS₂ : s^2=1 := by dsimp only [s]; rw [←pow_mul,mul_comm n 2,pow_mul]; norm_num
  have hs : s=1 ∨ s= -1 := mul_self_eq_one_iff.mp (by simpa only [pow_two] using hS₂)
  have hsℂ : (s:ℂ)=(-1:ℂ)^n := by change (((-1:ℤ)^n:ℤ):ℂ)=_; push_cast; norm_num
  have hsC : (s:ℂ)=1 ∨ (s:ℂ)= -1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  obtain ⟨hsB,hdegree⟩ := psu_two_moment_three_exact_degree_of_actual_form ρ hρ hd (B:Mat ι)
    B.ne_zero hB hm A eK hn hK
  have hB' : (B:Mat ι).transpose=(s:ℂ)•(B:Mat ι) := by rw [hsℂ]; exact hsB
  have hDp : 3*(d:ℤ)=4*(a:ℤ)+2*s := by
    change 3*(d:ℤ)=(2:ℤ)^n+2*s at hdegree
    rw [hdegree]
    have hpow : (2:ℤ)^n=4*(a:ℤ) := by
      conv_lhs => rw [show n=2+(n-2) by omega,pow_add]
      norm_num [a]
    rw [hpow]
  have ha8 : 8∣a := by
    change 8∣(2:ℕ)^(n-2)
    rw [show n-2=3+(n-5) by omega,pow_add]
    exact dvd_mul_right _ _
  have hmLess : d<2*a := by
    have ha : (64:ℤ)≤(a:ℤ) := by
      change (64:ℤ)≤((2:ℕ)^(n-2):ℤ)
      push_cast
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) (by omega : 6≤n-2)
    have hLess : (d:ℤ)<2*(a:ℤ) := by rcases hs with hs | hs <;> omega
    exact_mod_cast hLess
  have hQtr (L : X) : (Q L).trace=(d:ℂ)-2*(a:ℂ) := by
    obtain ⟨m,hm₀,hmd,hma,htr⟩ := psu_two_radical_negative_multiplicity ρ hρ A eK h hn hK u L
      (T L) (hT₂ L) (hT L)
    obtain ⟨b,hb⟩ := hma
    change m=a*b at hb
    have h₀ : 0<b := by
      by_contra! he
      have he' : b=0 := by omega
      rw [he',mul_zero] at hb
      omega
    have h₁ : b<2 := by
      by_contra! he
      have hle := Nat.mul_le_mul_left a he
      omega
    have hma : m=a := by simpa only [show b=1 by omega,mul_one] using hb
    simpa only [hQval,d,hma] using htr
  have hQ₂ (L : X) : Q L*Q L=1 := by
    change f (T L)*f (T L)=1
    rw [←map_mul,←pow_two,hT₂,map_one]
  have hQconj (L M : X) : Q L*Q M*Q L=Q (third L M) := by
    change f (T L)*f (T M)*f (T L)=f (T (third L M))
    rw [←map_mul,←map_mul,psu_two_lifted_line_inner h A eK hn hK u T hT₂ hT]
  have hQpair := psu_two_moment_three_line_pair_trace ρ hd B hB hm h (by omega) hn hsB hdegree
    (fun L => (T L).val) η (fun L => congrArg Subtype.val (hT₂ L))
    (fun L => by simpa [hQval,a,d,n] using hQtr L) hη hinner
  have hCrd : Fintype.card k=d := by
    have hC := identity_cubic_sector_degree n
    rw [Fintype.card_fin]
    change 3*(finrank ℂ (cubicChargeEigenspace n 1):ℤ)=(2:ℤ)^n+2*(-1:ℤ)^n at hC
    have hD := hdegree
    change 3*(d:ℤ)=(2:ℤ)^n+2*(-1:ℤ)^n at hD
    omega
  obtain ⟨J,«Π»,U,V,hVC,S₀,hJ,hJs,hUd,hVproj,hVL,hS₂,hSpair,hSconj,hSJ,hVphysical⟩ :=
    canonical_charge_root_family h hn hF w hw p 1 (by norm_num)
  obtain ⟨C,hCS,hCphys⟩ := canonical_identity_charge_spin_form n
  have hSval (L : X) : S₀ L=(cubicChargeRestrictionUnit n 1 (cubicChargeCentralizingUnit (V L) (hVC L)):Mat k) := by
    rw [cubicChargeRestrictionUnit_val]
    exact hVL L
  have hSfixed (L : X) : S₀ L∈formFixedMatrices C := by
    apply involution_fixed_of_form C _ (hS₂ L).1
    let t := hypUnitaryLineTransvection h (by omega : 3≤n) L
    have hproj : project (V L)=project (U t) := (hVproj L).trans ((hUd t).1.symm)
    have hAct : RealizesAction (standardSystem n) (V L) (generalLinearWeilBinaryAction hF w hw n (J t).val) := by
      apply (realizesAction_iff _ _ _).mpr
      intro x
      rw [hproj]
      exact (realizesAction_iff _ _ _).mp (hUd t).2.2 x
    have hSpin := canonicalNaturalLift_spin_projective hF w hw (J t).val (V L) hAct (hVC L)
    have hSpin' := spin_eq_of_project_of_real_trace (V L) hSpin
      (by rw [(hVphysical L).2]; simp)
      (by rw [(hVphysical L).2]; exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
    rw [hSval]
    exact hCphys (V L) (hVphysical L).1 hSpin' (hVC L)
  let R (L : X) : formFixedMatrices B := ⟨Q L,involution_fixed_of_form B _ (hQ₂ L) (hB (T L).val)⟩
  let S (L : X) : formFixedMatrices C := ⟨S₀ L,hSfixed L⟩
  have hDe : 3*(d:ℂ)=4*(a:ℂ)+2*(s:ℂ) := by exact_mod_cast hDp
  have hST (L : X) : (S L).val.trace=(d:ℂ)-2*(a:ℂ) := by
    change (S₀ L).trace=_
    have h := (hS₂ L).2
    norm_num only [one_pow,one_add_one_eq_two] at h
    rw [h]
    have hpow : ((a:ℕ):ℂ)=(2:ℂ)^(n-2) := by simp [a]
    rw [←hpow,←hsℂ]
    linear_combination -(1/3:ℂ)*hDe
  have hGram (L M : X) : (Q L*Q M).trace=(S₀ L*S₀ M).trace := by
    by_cases hLM : L=M
    · subst M
      rw [hQ₂,(hS₂ L).1,Matrix.trace_one,Matrix.trace_one,hCrd]
    · rw [show (Q L*Q M).trace=if LineOrth h L M then ((2:ℂ)^(n-2)+2*(-1:ℂ)^n)/3 else ((2:ℂ)^(n-2)-4*(-1:ℂ)^n)/3 from by
        simpa only [hQval,n] using hQpair L M hLM,
        hSpair L M hLM]
      by_cases hO : LineOrth h L M <;> simp [hO] <;> ring
  have hOrth {L M : X} (hne : L≠M) (ho : LineOrth h L M) : (Q L*Q M).trace=(d:ℂ)-(a:ℂ) := by
    rw [show (Q L*Q M).trace=if LineOrth h L M then ((a:ℂ)+2*(s:ℂ))/3 else ((a:ℂ)-4*(s:ℂ))/3 from by
      simpa [hQval,a,hsℂ,n] using hQpair L M hne,if_pos ho]
    linear_combination -(1/3:ℂ)*hDe
  have hcQ (L M : X) (ho : LineOrth h L M) : Commute (Q L) (Q M) := by
    apply commute_of_involutive_conjugation _ _ (hQ₂ L)
    rw [hQconj,show third L M=M from (hypLineTransvection_fixed_and_self_orth h (by omega) L M).1.mpr ho]
  have hcS (L M : X) (ho : LineOrth h L M) : Commute (S₀ L) (S₀ M) := by
    apply commute_of_involutive_conjugation _ _ (hS₂ L).1
    exact (hSconj L M).trans
      (congrArg S₀ ((hypLineTransvection_fixed_and_self_orth h (by omega) L M).1.mpr ho))
  have hQJ (L M : X) (ho : ¬LineOrth h L M) : Q L*Q M+Q M*Q L= -(1:Mat ι)-Q L-Q M-Q (third L M) := by
    have ht := psu_two_lifted_linePair_cube A eK h hn hK u ho (hT₂ L) (hT₂ M) (hT L) (hT M)
    have hCube : (Q L*Q M)^3=1 := by
      change (f (T L)*f (T M))^3=1
      rw [←map_mul,←map_pow,ht,map_one]
    have htr : (Q L*Q M).trace=3*(a:ℂ)-2*(d:ℂ) := by
      have hne : L≠M := fun he => ho (he ▸ lineOrth_self h L)
      rw [show (Q L*Q M).trace=if LineOrth h L M then ((a:ℂ)+2*(s:ℂ))/3 else ((a:ℂ)-4*(s:ℂ))/3 from by
        simpa [hQval,a,hsℂ,n] using hQpair L M hne,if_neg ho]
      linear_combination (2/3:ℂ)*hDe
    rw [←hQconj L M]
    exact unitary_pair_jordan_of_traces (Q L) (Q M) (hQ₂ L) (hQ₂ M) hCube (a:ℂ) (hQtr L) (hQtr M) htr
  have hSJ' (L M : X) (ho : ¬LineOrth h L M) :
      S₀ L*S₀ M+S₀ M*S₀ L= -(1:Mat k)-S₀ L-S₀ M-S₀ (third L M) := by
    exact (hSJ L M ho).trans
      (congrArg (fun Z : Mat k => -(1:Mat k)-S₀ L-S₀ M-Z) (hSconj L M))
  let W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)) :=
    formFixedTracelessSubrep (matrixUnitHom ρ) B hB
  let σ : Representation ℂ G (formFixedTraceless B) := W.toRepresentation
  letI : Representation.IsIrreducible σ := formFixedTraceless_irreducible_of_moment_three ρ hd B hsC hB' hB hm
  have hQfixed (L : X) : formAdjoint B (Q L)=Q L :=
    (mem_formFixedMatrices B (Q L)).mp (R L).property
  let Q₀ (L : X) : formFixedTraceless B :=
    ⟨(traceFree (Q L)).val,identity_traceFree_mem_formFixedTraceless B (Q L) (hQfixed L)⟩
  have hQ₀ (g : G) (L : X) : Q₀ (η g L)=σ g (Q₀ L) := by
    apply Subtype.ext
    change (traceFree (Q (η g L))).val=conjugationRepresentation (matrixUnitHom ρ) g (traceFree (Q L)).val
    simp only [hQval]
    rw [traceFree_conjugation,psu_matrix_conj ρ g (T L).val _ (hη g L)]
  obtain ⟨L₀⟩ := unitaryLines_nonempty (ε:=ε) h (by omega : 2≤r)
  have hQne : Q₀ L₀≠0 := by
    intro hz
    apply psu_traceFree_ne_zero ρ hρ (hTnc L₀)
    apply Subtype.ext
    have he : (Q₀ L₀).val=(0:Mat ι) :=
      congrArg (fun Z : formFixedTraceless B => Z.val) hz
    change (traceFree (Q L₀)).val=0 at he
    simpa only [hQval,Submodule.coe_zero] using he
  have hspan := span_eq_top_of_irreducible_orbit σ hQne Q₀ (fun g => ⟨η g L₀,hQ₀ g L₀⟩)
  let Z := Submodule.span ℂ (insert (formFixedOne B) (Set.range R))
  have hId : formFixedOne B∈Z := Submodule.subset_span (Set.mem_insert _ _)
  let i : formFixedTraceless B→ₗ[ℂ]formFixedMatrices B := Submodule.inclusion (by
    intro M hM
    exact (mem_formFixedMatrices B M).mpr ((mem_formFixedTraceless B M).mp hM).2)
  have hsub : ⊤≤Z.comap i := by
    rw [←hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨L,rfl⟩
    change i (Q₀ L)∈Z
    have he : i (Q₀ L)=R L-((Q L).trace/(d:ℂ))•formFixedOne B := Subtype.ext rfl
    rw [he]
    exact Submodule.sub_mem Z (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨L,rfl⟩)) (Submodule.smul_mem Z _ hId)
  have hAll : Z=⊤ := eq_top_iff.mpr (by
    intro M _
    let A₀ : formFixedTraceless B := ⟨(traceFree M.val).val,
      identity_traceFree_mem_formFixedTraceless B M.val
        ((mem_formFixedMatrices B M.val).mp M.property)⟩
    have hA₀ : i A₀∈Z := hsub (Submodule.mem_top : A₀∈(⊤:Submodule ℂ (formFixedTraceless B)))
    have he : i A₀+(M.val.trace/(d:ℂ))•formFixedOne B=M := by
      apply Subtype.ext
      change M.val-(M.val.trace/(d:ℂ))•(1:Mat ι)+(M.val.trace/(d:ℂ))•(1:Mat ι)=M.val
      exact sub_add_cancel _ _
    rw [←he]
    exact Submodule.add_mem Z hA₀ (Submodule.smul_mem Z _ hId))
  obtain ⟨Φ,hΦ₁,hΦ,hΦJ⟩ := psu_form_root_jordan_equiv
    (ι:=ι) (κ:=k) (X:=X) (d:=d) (a:=a) (s:=s) B C ha8 hs hDp rfl hCrd hB'
    (by rw [hsℂ]; exact hCS) R S (LineOrth h) third hAll
    (fun L => by simpa only [pow_two] using hQ₂ L) (fun L => by simpa only [pow_two] using (hS₂ L).1)
    hQtr hST hGram hOrth hcQ hcS hQconj hSconj hQJ hSJ'
  exact ⟨J,«Π»,U,V,hVC,C,R,S,Φ,hJ,hJs,hUd,hVproj,fun L => ⟨rfl,hSval L⟩,hCS,hΦ₁,hΦ,hΦJ⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
