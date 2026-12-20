import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUCanonicalSocle
import AdditiveDichotomyRebuild.NativeCanonicalWeilCoordinateFieldWitness
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherPrimeFormRealization
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherIsotropicCentralizer
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherAntiunitaryTransport
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The actual almost-simple unitary fourth-moment image has only the
unitary part of the pinned semilinear automorphism group. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix Module GateSemantics ProjectiveTower NativeResidualAlmostSimple
open CFSG.Blueprint CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ComponentClassification.OuterAutomorphisms (inner)
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeClassTwoOperatorSystemRepresentatives NativeCanonicalPauliFrame
open NativeCanonicalWeilCenter NativeCyclicChargeNormalizer
open scoped Matrix MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [Finite F] [CharP F 2] {r ε : ℕ}
local notation "n" => (2*r+ε)
local notation "I" => (1:Matrix (Fin n) (Fin n) F)

/-- The canonical coordinates turn the given projective source into an
inner-diagonal extension. Its socle index divides three. -/
theorem psu_two_moment_two_outer_index_dvd_three
    (ρ : G→*Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2≤Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (eK : A.simpleSubgroup ≃* K) (h : UnitaryFieldData 2 1 F) (hε : ε≤1)
    (hn : 8≤n) (hK : LieModel K .PSU n 2 1) (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1)
    (p : Placement 4 n) (ζ : ℂ) (hζ : ζ^3=1) (hζ₀ : ζ≠1)
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (T : UnitaryLines h r ε→socleLift A)
    (η : G→*Equiv.Perm (UnitaryLines h r ε))
    (hT₂ : ∀ L, T L^2=1) (hTnc : ∀ L, (T L).val∉Subgroup.center G)
    (hT : ∀ L, u (socleLiftProjection A (T L))=hypProjectiveLineTransvection h (by omega) L)
    (hη : ∀ g L, g*(T L).val*g⁻¹=(T (η g L)).val)
    (hinner : ∀ q : hypPSU h r ε, ∃ g : G, η g=hypProjLineAction h r ε q) :
    A.simpleSubgroup.index ∣ 3 := by
  classical
  obtain ⟨J,«Π»,U,hU,hC,b,D,S,hJ,hJs,hA,hS,hrange,hmatch⟩ :=
    psu_two_moment_two_canonical_socle ρ hρ hd hm A eK h hε hn hK hF w hw p ζ hζ hζ₀
      u T η hT₂ hTnc hT hη hinner
  let Q := G ⧸ Subgroup.center G
  let P := primeFormP h I
  let hI : IsPrimeFormGram (1 : GL (Fin n) F) := isPrimeFormGram_one
  let π := QuotientGroup.mk' (Subgroup.center G)
  let f := socleLiftProjection A
  let σ := cubicChargeProjectiveAction ζ «Π» U hU hC
  letI : A.simpleSubgroup.Normal := A.minimalNormal.1
  letI : (socleLift A).Normal := inferInstanceAs ((socleLift A).Normal)
  have hbar : h.bar=(unitaryInvolution F 2 1).toRingHom := by
    ext x
    exact (h.bar_apply x).trans (unitaryInvolution_apply F 2 1 x).symm
  have hMem (B : GL (Fin n) F) : B∈gramSU h I ↔ B∈SUid (unitaryInvolution F 2 1) n := by
    change ((B.val.map h.bar)ᵀ*I*B.val=I ∧ B.val.det=1) ↔
      (B.val.det=1 ∧ conjTr (unitaryInvolution F 2 1) B.val*B.val=I)
    rw [hbar,conjTr,Matrix.mul_one,and_comm]
    rfl
  let J₁ : hypSU h r ε→*gramSU h I :=
    (((SUid (unitaryInvolution F 2 1) n).subtype).comp J).codRestrict _
      (fun z => (hMem (J z).val).mpr (J z).property)
  have hJ₁ : Function.Surjective J₁ := by
    intro z
    obtain ⟨g,hg⟩ := hJ ⟨z.val,(hMem z.val).mp z.property⟩
    have hg' : (J g).val=z.val :=
      congrArg (fun x : SUid (unitaryInvolution F 2 1) n => x.val) hg
    exact ⟨g,Subtype.ext hg'⟩
  let fP := QuotientGroup.mk' (normOneScalars h (gramSU h I) n)
  let J₀ : hypPSU h r ε→*P := QuotientGroup.lift (hypScalars h r ε) (fP.comp J₁) (by
    intro z hz
    obtain ⟨c,hc⟩ := hJs z hz
    have hcn : c^n=1 := by
      apply Units.ext
      have hdet := (J z).property.1
      rw [hc,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin] at hdet
      exact hdet
    have hcN : h.norm (c:F)=1 := by
      letI : Fintype F := Fintype.ofFinite _
      have he := FiniteField.pow_card_sub_one_eq_one (c:F) c.ne_zero
      have hc₃ : (c:F)^3=1 := by simpa [←Nat.card_eq_fintype_card,hF] using he
      rw [UnitaryFieldData.norm,h.bar_apply]
      change (c:F)*(c:F)^2=1
      rw [←pow_succ',hc₃]
    apply (QuotientGroup.eq_one_iff _).mpr
    refine mem_normOneScalars.mpr ⟨c,hcN,hcn,Units.ext ?_⟩
    change (J z).val.val=(GeneralLinearGroup.scalar (Fin n) c).val
    rw [hc,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.smul_one_eq_diagonal])
  have hJ₀ (z : hypSU h r ε) : J₀ (hypProj h r ε z)=fP (J₁ z) := rfl
  have hJ₀s : Function.Surjective J₀ := by
    intro y
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective _ y
    obtain ⟨x,rfl⟩ := hJ₁ z
    exact ⟨hypProj h r ε x,rfl⟩
  obtain ⟨R,hR⟩ := exists_isHypTransport (r:=r) (ε:=ε) h
  obtain ⟨eP⟩ := nonempty_primeFormP_mulEquiv h hI
  let e₀ := (hypProjTransport h hR).trans eP.symm
  let eJ : hypPSU h r ε ≃* P := MulEquiv.ofBijective J₀
    ⟨(Finite.injective_iff_surjective_of_equiv e₀.toEquiv).2 hJ₀s,hJ₀s⟩
  let e := u.trans eJ
  let α : Q→*MulAut P := (MulAut.congr e).toMonoidHom.comp (MulAut.conjNormal (H:=A.simpleSubgroup))
  have hαinj : Function.Injective α := (MulAut.congr e).injective.comp A.conjugation_injective
  have hα (x : Q) (z : A.simpleSubgroup) : α x (e z)=e (MulAut.conjNormal (H:=A.simpleSubgroup) x z) := by
    change e (MulAut.conjNormal (H:=A.simpleSubgroup) x (e.symm (e z)))=_
    rw [e.symm_apply_apply]
  have hΦ (g : G) (z : socleLift A) :
      f (MulAut.conjNormal (H:=socleLift A) g z)=
        MulAut.conjNormal (H:=A.simpleSubgroup) (π g) (f z) := by
    apply Subtype.ext
    change π (g*z.val*g⁻¹)=π g*π z.val*(π g)⁻¹
    simp only [map_mul,map_inv]
  have hfix (φ : F≃+*F) (c : F) (hc : c∈h.fixedField) : φ c=c := by
    have he := (h.mem_fixedField.mp hc)
    rw [h.bar_apply] at he
    have hzero : c*(c-1)=0 := by linear_combination he
    rcases mul_eq_zero.mp hzero with rfl | h1
    · exact map_zero φ
    · rw [sub_eq_zero.mp h1,map_one]
  have hDι : α.range≤primeFormD h I := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨⟨B,φ⟩,hαq⟩ := primeFormPsi_surjective h hI (by omega : 3≤n) (by omega) (α (π g))
    rcases ringEquiv_eq_refl_or_bar_of_fixes h (hfix φ) with hφ | hφ
    · rw [primeFormPsi_apply,hφ,show RingEquiv.refl F=(1:F≃+*F) from rfl,map_one,mul_one] at hαq
      exact ⟨B,hαq⟩
    · exfalso
      have hφ' : φ=unitaryInvolution F 2 1 := RingEquiv.ext fun c => (hφ c).trans (DFunLike.congr_fun hbar c)
      let β₁ (z : hypSU h r ε) : gramSU h I :=
        ⟨B.val*glAut φ (J₁ z).val*B.val⁻¹,
          conj_mem_gramSU h I B.property (glAut_mem_gramSU h hI φ (J₁ z).property)⟩
      let β (z : hypSU h r ε) := Classical.choose (hJ₁ (β₁ z))
      have hβ (z : hypSU h r ε) : J₁ (β z)=β₁ z := Classical.choose_spec (hJ₁ (β₁ z))
      have hβGL (z : hypSU h r ε) : (J (β z)).val=B.val*glAut (unitaryInvolution F 2 1) (J z).val*B.val⁻¹ := by
        calc
          _ = B.val*glAut φ (J z).val*B.val⁻¹ :=
            congrArg (fun x : gramSU h I => x.val) (hβ z)
          _ = _ := congrArg (fun ψ : F≃+*F => B.val*glAut ψ (J z).val*B.val⁻¹) hφ'
      have hβP (z : hypSU h r ε) : eJ (hypProj h r ε (β z))=α (π g) (eJ (hypProj h r ε z)) := by
        change J₀ (hypProj h r ε (β z))=α (π g) (J₀ (hypProj h r ε z))
        rw [hJ₀,hJ₀,hβ,←hαq,primeFormPsi_apply,MulAut.mul_apply]
        change fP (β₁ z)=primeFormConjHom h I B
          (primeFormFieldAut h hI φ ((J₁ z):P))
        rw [primeFormFieldAut_mk,primeFormConjHom_mk]
        rfl
      have hB : conjTr (unitaryInvolution F 2 1) B.val.val*B.val.val=1 := by
        have he := mem_primeFormUnitary.mp B.property
        rw [hbar] at he
        change conjTr (unitaryInvolution F 2 1) B.val.val *
          (1 : Matrix (Fin n) (Fin n) F) * B.val.val=1 at he
        simpa only [Matrix.mul_one] using he
      apply canonical_nonreal_charge_excludes_field_action hn ζ hζ hζ₀ hF w hw J hJ «Π» U hU hC hA
        B.val hB β hβGL (S g)
      intro z
      obtain ⟨s,hs⟩ := socleLiftProjection_surjective A (u.symm (hypProj h r ε z))
      have hz : hypProj h r ε z=u (f s) := by rw [hs,u.apply_symm_apply]
      let t := MulAut.conjNormal (H:=socleLift A) g s
      have ht : hypProj h r ε (β z)=u (f t) := by
        apply eJ.injective
        rw [hβP,hz,←show e (f s)=eJ (u (f s)) from rfl,hα,←hΦ]
        rfl
      rw [←hmatch s z hz,←hmatch t (β z) ht]
      change MulAut.conj (project (S g)) (project (S s.val))=project (S (g*s.val*g⁻¹))
      simp only [MulAut.conj_apply,map_mul,map_inv]
  have hinnerEq : A.simpleSubgroup.map α=CFSG.ComponentClassification.OuterAutomorphisms.inner P := by
    have he (s : A.simpleSubgroup) : α s.val=MulAut.conj (e s) := by
      apply MulEquiv.ext
      intro x
      obtain ⟨t,rfl⟩ := e.surjective x
      rw [hα,MulAut.conj_apply,←map_mul,←map_inv,←map_mul]
      exact congrArg e (Subtype.ext rfl)
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨e ⟨y,hy⟩,(he ⟨y,hy⟩).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨s,rfl⟩ := e.surjective y
      exact ⟨s.val,s.property,he s⟩
  have hIndex : (CFSG.ComponentClassification.OuterAutomorphisms.inner P).relIndex α.range=A.simpleSubgroup.index := by
    rw [←hinnerEq,α.range_eq_map,Subgroup.relIndex_map_map_of_injective _ _ hαinj,Subgroup.relIndex_top_right]
  have hDiv : (CFSG.ComponentClassification.OuterAutomorphisms.inner P).relIndex (primeFormD h I) ∣3 := by
    simpa [Subgroup.relIndex,Subgroup.index] using card_primeFormD_quotient_dvd h (1:GL (Fin n) F)
  rw [←hIndex]
  have hInnerLe : CFSG.ComponentClassification.OuterAutomorphisms.inner P ≤ α.range := by
    rw [←hinnerEq]
    exact A.simpleSubgroup.map_le_range α
  have hMul := Subgroup.relIndex_mul_relIndex
    (CFSG.ComponentClassification.OuterAutomorphisms.inner P) α.range (primeFormD h I) hInnerLe hDι
  exact (dvd_of_mul_right_eq (α.range.relIndex (primeFormD h I)) hMul).trans hDiv

/-- For the actual unitary fourth-moment source, the binary-unitary socle
has projective index one or three. -/
theorem psu_two_moment_two_outer_index_of_lie_model
    (ρ : G→*Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2≤Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (eK : A.simpleSubgroup ≃* K) {m : ℕ} (hm₀ : 8 ≤ m) (hK : LieModel K .PSU m 2 1) :
    A.simpleSubgroup.index=1 ∨ A.simpleSubgroup.index=3 := by
  classical
  obtain ⟨r,ε,hε,rfl⟩ : ∃ r ε : ℕ, ε≤1 ∧ m=2*r+ε := ⟨m/2,m%2,by omega,by omega⟩
  obtain ⟨F,_,_,h,u,T,η,hT,hη,hinner⟩ :=
    psu_two_actual_line_transvections_with_lift A eK (by omega : 1≤r) hε hm₀ hK
  letI : CharP F 2 := h.charP
  have hF : Nat.card F=4 := by simpa using h.card
  obtain ⟨a,ha⟩ := h.exists_bar_ne
  let w := Units.mk0 a (fun he => ha (by simp [he]))
  have hw : w≠1 := fun he => ha (by simp [show a=1 from congrArg Units.val he])
  let p : Placement 4 (2*r+ε) := Fin.castLEEmb (by omega)
  let ζ := Complex.exp (2*Real.pi*Complex.I/3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hζ₀ : ζ≠1 := by
    intro he
    have hdvd := hζ.dvd_of_pow_eq_one 1 (by simp [he])
    omega
  apply (Nat.dvd_prime Nat.prime_three).mp
  exact psu_two_moment_two_outer_index_dvd_three ρ hρ hd hm A eK h hε hm₀ hK hF w hw p ζ
    hζ.pow_eq_one hζ₀ u T η (fun L => (hT L).1) (fun L => (hT L).2.1) (fun L => (hT L).2.2) hη hinner

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
