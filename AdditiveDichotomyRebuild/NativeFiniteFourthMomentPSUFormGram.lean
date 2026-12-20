import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUFormGramArithmetic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUPairTrace

/-! At the exact identity-charge degree, the entire form-fixed Gram
matrix of the original binary unitary transvections is forced. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open FiniteMomentCommutant NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module NativeResidualAlmostSimple
open Matrix CFSG.Blueprint CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped Classical Matrix BigOperators Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem traceFree_mem_formFixedTraceless [Nonempty ι] (B : MatUnit ι)
    (M : Mat ι) (hM : formAdjoint B M = M) :
    (traceFree M).val ∈ formFixedTraceless B := by
  apply (mem_formFixedTraceless B _).mpr
  refine ⟨(traceFree M).property, ?_⟩
  change formAdjoint B (M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1) =
    M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1
  rw [map_sub,map_smul,formAdjoint_one,hM]

/-- The actual symmetric or alternating source has the pair traces of
literal identity-charge Weil transvections. -/
theorem psu_two_moment_three_line_pair_trace (ρ : G→*Matrix.unitaryGroup ι ℂ)
    (hd : 3≤Fintype.card ι) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val*(B:Mat ι)*(ρ g).val.transpose=(B:Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    {F : Type} [Field F] {r ε : ℕ} (h : UnitaryFieldData 2 1 F) (hr : 2≤r) (hn : 8≤2*r+ε)
    (hsB : (B:Mat ι).transpose=((-1:ℂ)^(2*r+ε))•(B:Mat ι))
    (hdg : 3*(Fintype.card ι:ℤ)=(2:ℤ)^(2*r+ε)+2*(-1:ℤ)^(2*r+ε))
    (T : UnitaryLines h r ε→G) (η : G→*Equiv.Perm (UnitaryLines h r ε))
    (hT₂ : ∀ L, T L^2=1)
    (hTtr : ∀ L, (ρ (T L)).val.trace=(Fintype.card ι:ℂ)-2*(2:ℂ)^(2*r+ε-2))
    (hη : ∀ g L, g*T L*g⁻¹=T (η g L))
    (hinner : ∀ q : hypPSU h r ε, ∃ g : G, η g=hypProjLineAction h r ε q) :
    let a := (2:ℂ)^(2*r+ε-2)
    let s := (-1:ℂ)^(2*r+ε)
    ∀ L M : UnitaryLines h r ε, L≠M →
      ((ρ (T L)).val*(ρ (T M)).val).trace=if LineOrth h L M then (a+2*s)/3 else (a-4*s)/3 := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let X : Type := ↥(UnitaryLines h r ε)
  letI : Finite F := h.finite
  letI : Fintype X := Fintype.ofFinite _
  letI : Nonempty X := unitaryLines_nonempty h hr
  letI : MulAction (hypSU h r ε) X :=
    SubMulAction.mulAction (UnitaryLines h r ε)
  letI : MulAction G X :=
    { smul := fun g x => η g x
      one_smul := fun x => by change η 1 x=x; rw [map_one]; rfl
      mul_smul := fun g k x => by change η (g*k) x=η g (η k x); rw [map_mul]; rfl }
  let n := 2*r+ε
  let a := (2:ℂ)^(n-2)
  let s := (-1:ℂ)^n
  let x := unitaryLineParameter r ε
  let d := (Fintype.card ι:ℂ)
  let τ := d-2*a
  let N := (Fintype.card X:ℂ)
  let k := 1+4*(x^2+x-2)/6
  let U : G →* MatUnit ι := matrixUnitHom ρ
  let W : Subrepresentation (conjugationRepresentation U) := formFixedTracelessSubrep U B hB
  let σ : Representation ℂ G (formFixedTraceless B) := W.toRepresentation
  let R (L : X) : Mat ι := (ρ (T L)).val
  have hs₂ : s^2=1 := by dsimp only [s]; rw [←pow_mul,mul_comm n 2,pow_mul]; norm_num
  have hs : s=1 ∨ s= -1 := mul_self_eq_one_iff.mp (by simpa only [pow_two] using hs₂)
  have hx₀ : x≠0 := pow_ne_zero _ (by norm_num)
  have hN₀ : N≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd₀ : d≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hxs : x=s*a := by
    dsimp only [x,s,a,n,unitaryLineParameter]
    rw [show (-2:ℂ)=(-1)*2 by norm_num,mul_pow]
    conv_rhs => rw [show 2*r+ε=2+(2*r+ε-2) by omega,pow_add]
    norm_num
  have hD : 3*d=4*a+2*s := by
    have hh : 3*d=(2:ℂ)^n+2*s := by
      dsimp only [d,n,s]
      exact_mod_cast hdg
    have hp : (2:ℂ)^n=4*a := by
      conv_lhs => rw [show n=2+(n-2) by omega,pow_add]
      norm_num [a]
    rwa [hp] at hh
  have hdiag₀ : d-τ^2/d≠0 := by
    have hD₀ : d-a≠0 := by
      intro he
      have htmp : a= -2*s := by linear_combination 3*he-hD
      dsimp only [a] at htmp
      have hp : (64:ℤ)≤(2:ℤ)^(n-2) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) (by omega : 6≤n-2)
      rcases hs with hs | hs
      · rw [hs] at htmp
        have he : (2:ℤ)^(n-2)= -2 := by
          apply Int.cast_injective (α := ℂ)
          push_cast
          simpa using htmp
        omega
      · rw [hs] at htmp
        have he : (2:ℤ)^(n-2)=2 := by
          apply Int.cast_injective (α := ℂ)
          push_cast
          simpa using htmp
        omega
    have he : d-τ^2/d=4*a*(d-a)/d := by dsimp only [τ]; field_simp [hd₀]; ring
    rw [he]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) hD₀) hd₀
  letI : Representation.IsIrreducible σ := formFixedTraceless_irreducible_of_moment_three ρ hd B hs hsB hB hm
  have hDim := one_lt_finrank_formFixedTraceless B hd hs hsB
  have hFR (L : X) : formAdjoint B (R L)=R L := by
    have hi : (T L)⁻¹=T L := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hT₂ L)
    have he := formAdjoint_representation U B hB (T L)
    rw [hi] at he
    exact he
  let E (L : X) : formFixedTraceless B :=
    ⟨(traceFree (R L)).val,traceFree_mem_formFixedTraceless B (R L) (hFR L)⟩
  let f (L : X) : formFixedTraceless B→ₗ[ℂ]ℂ :=
    { toFun := fun M => ((E L).val*M.val).trace
      map_add' := fun _ _ => by simp [Matrix.mul_add,Matrix.trace_add]
      map_smul' := fun _ _ => by simp [Matrix.mul_smul,Matrix.trace_smul] }
  have hE (g : G) (L : X) : E (η g L)=σ g (E L) := by
    apply Subtype.ext
    change (traceFree (R (η g L))).val=conjugationRepresentation U g (traceFree (R L)).val
    rw [traceFree_conjugation,psu_matrix_conj ρ g (T L) _ (hη g L)]
  have hf (g : G) (L : X) (M : formFixedTraceless B) : f (η g L) (σ g M)=f L M := by
    let V := U g
    have hf_apply (A : X) (Z : formFixedTraceless B) :
        f A Z=((E A).val*Z.val).trace := rfl
    rw [hf_apply (η g L) (σ g M),hf_apply L M,hE]
    change (((V:Mat ι)*(E L).val*(↑V⁻¹:Mat ι))*((V:Mat ι)*M.val*(↑V⁻¹:Mat ι))).trace=
      ((E L).val*M.val).trace
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (↑V⁻¹:Mat ι) (V:Mat ι) (M.val*(↑V⁻¹:Mat ι)),Units.inv_mul V,Matrix.one_mul]
    simpa only [Matrix.mul_assoc] using Matrix.trace_units_conj V ((E L).val*M.val)
  have hSum : ∑ L : X,E L=0 := invariant_eq_zero_of_irreducible σ hDim _ (by
    intro g
    simp_rw [map_sum,←hE]
    exact Equiv.sum_comp (η g) E)
  let K : Matrix X X ℂ := fun L M => f L (E M)
  have hK (L M : X) : K L M=(R L*R M).trace-τ^2/d := by
    change ((traceFree (R L)).val*(traceFree (R M)).val).trace=_
    rw [trace_traceFree_mul,hTtr,hTtr,pow_two]
  have hdiag (L : X) : K L L=d-τ^2/d := by
    have he : R L*R L=1 := by
      let ψ := (Units.coeHom (Mat ι)).comp U
      change ψ (T L)*ψ (T L)=1
      rw [←map_mul,←pow_two,hT₂,map_one]
    rw [hK,he,Matrix.trace_one]
  have hTrace : K.trace=N*(d-τ^2/d) := by
    simp only [Matrix.trace,Matrix.diag,hdiag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N]
  obtain ⟨c,hc,hct,hPP,hP1,hPt,hP⟩ := orbitGram_projection σ E f hE hf hSum
    (show K.trace≠0 by rw [hTrace]; exact mul_ne_zero hN₀ hdiag₀)
  let P : Matrix X X ℂ := c⁻¹•K
  have hPinv (g : hypSU h r ε) (L M : X) : P (g • L) (g • M)=P L M := by
    obtain ⟨y,hy⟩ := hinner (hypProj h r ε g)
    have he (L : X) : η y L=g • L := by
      rw [hy,hypProjLineAction_hypProj_apply]
    have hp' := hP y L M
    change P (η y L) (η y M)=P L M at hp'
    simpa only [he] using hp'
  let t := (finrank ℂ (formFixedTraceless B):ℂ)
  have ht₀ : t≠0 := by
    dsimp only [t]
    exact_mod_cast (by omega : finrank ℂ (formFixedTraceless B)≠0)
  have ht : t=d*(d+s)/2-1 := finrank_formFixedTraceless B hs₂ hsB
  have hN : N=(16*x^2+4*x-2)/6 := by
    rw [show N=(Nat.card X:ℂ) by rw [Nat.card_eq_fintype_card]]
    exact unitaryLines_card_eq h hr
  obtain ⟨α,β,γ,hcoeff,hconst,hCases⟩ := unitaryLine_projection_trace_coefficients h hr P hPinv hPP hP1
    (show P.trace≠0 by rw [hPt]; exact ht₀)
  change α+β*k+γ*N=0 at hconst
  change (P.trace=N-1 ∧ α=1 ∧ β=0) ∨ (3*P.trace=N-1+4*x ∧ α=1/3 ∧ 3*β*x=2) ∨
    (3*P.trace=2*(N-1)-4*x ∧ α=2/3 ∧ 3*β*x= -2) at hCases
  rw [show P.trace=t from hPt,hN] at hCases
  obtain ⟨hα,hβ⟩ := psu_form_projection_coefficients hn hdg t α β ht hCases
  change β=2/(3*x) at hβ
  have hScale : c*t=N*(d-τ^2/d) := hct.symm.trans hTrace
  have hScaleP (L M : X) : K L M=c*P L M := by
    change K L M=c*(c⁻¹*K L M)
    rw [←mul_assoc,mul_inv_cancel₀ hc,one_mul]
  have hOne (L M : X) (hn : L≠M) (o : Bool)
      (ho : LineOrth h L M ↔ o=true) :
      (R L*R M).trace=if o then (a+2*s)/3 else (a-4*s)/3 := by
    let b := if o then (a+2*s)/3 else (a-4*s)/3
    let b' := if o then β else 0
    have hPmul : N*P L M=N*b'-α-β*k := by
      have hEntry : P L M=b'+γ := by
        rw [hcoeff]
        change α*(1:Matrix X X ℂ) L M+β*unitaryLineIncidence h r ε L M+γ*1=b'+γ
        rw [Matrix.one_apply_ne hn,mul_zero,zero_add,mul_one]
        cases o with
        | false =>
          have hnot : ¬ LineOrth h L M := fun hLM => by simpa using ho.mp hLM
          simp [unitaryLineIncidence,b',hnot]
        | true =>
          have horth : LineOrth h L M := ho.mpr rfl
          simp [unitaryLineIncidence,b',horth]
      rw [hEntry]
      linear_combination hconst
    have hPair : ((R L*R M).trace-τ^2/d)*t=(d-τ^2/d)*(N*b'-α-β*k) := by
      rw [←hK,hScaleP,mul_right_comm,hScale,mul_comm N (d-τ^2/d),mul_assoc,hPmul]
    have hAr := psu_form_projection_pair_arithmetic hd₀ hx₀ hxs hs hD o
    change (b-τ^2/d)*(d*(d+s)/2-1)=(d-τ^2/d)*((16*x^2+4*x-2)/6*
      (if o then 2/(3*x) else 0)-1/3-(2/(3*x))*k) at hAr
    apply mul_right_cancel₀ ht₀
    rw [←ht,←hN,←hα] at hAr
    simp only [←hβ] at hAr
    change (b-τ^2/d)*t=(d-τ^2/d)*(N*b'-α-β*k) at hAr
    linear_combination hPair-hAr
  change ∀ L M : X, L≠M →
    (R L*R M).trace=if LineOrth h L M then (a+2*s)/3 else (a-4*s)/3
  intro L M hLM
  by_cases ho : LineOrth h L M
  · simpa [ho] using hOne L M hLM true (by simp [ho])
  · simpa [ho] using hOne L M hLM false (by simp [ho])

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
