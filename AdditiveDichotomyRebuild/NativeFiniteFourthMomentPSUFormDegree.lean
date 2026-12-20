import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUFormSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSULineCharacter
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUFormCharacters
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUFormArithmetic

/-! The transvection character singles out the real or quaternionic
Weil degree among the three ranks of the unitary line representation. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open FiniteMomentCommutant NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module NativeResidualAlmostSimple
open Matrix CFSG.Blueprint CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- In the actual form-preserving moment-three source, the degree and
form sign are forced by the transvection character and negative multiplicity. -/
theorem psu_two_moment_three_exact_degree_and_sign
    (ρ : G→*Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3≤Fintype.card ι) (B : MatUnit ι) {s : ℤ}
    (hs : s=1 ∨ s= -1) (hsB : (B:Mat ι).transpose=(s:ℂ)•(B:Mat ι))
    (hB : ∀ g, (ρ g).val*(B:Mat ι)*(ρ g).val.transpose=(B:Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hn : 8≤n) (hK : LieModel K .PSU n 2 1) :
    s=(-1:ℤ)^n ∧ 3*(Fintype.card ι:ℤ)=(2:ℤ)^n+2*(-1:ℤ)^n := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsC : (s:ℂ)=1 ∨ (s:ℂ)= -1 := by rcases hs with rfl | rfl <;> norm_num
  have hs₂ : (s:ℂ)^2=1 := by rcases hsC with h | h <;> rw [h] <;> norm_num
  obtain ⟨r,ε,hr,hε,rfl⟩ : ∃ r ε : ℕ, 2≤r ∧ ε≤1 ∧ n=2*r+ε :=
    ⟨n/2,n%2,by omega,by omega,by omega⟩
  obtain ⟨F,_,_,h,u,T,η,hT,hη,hinner,hRoot⟩ :=
    psu_two_actual_line_transvections_with_inner_action A e (by omega : 1≤r) hε hn hK
  let X := UnitaryLines h r ε
  letI : Fintype X := Fintype.ofFinite _
  letI : MulAction G X :=
    { smul := fun g x => η g x
      one_smul := fun x => by change η 1 x=x; rw [map_one]; rfl
      mul_smul := fun g a x => by change η (g*a) x=η g (η a x); rw [map_mul]; rfl }
  let U := matrixUnitHom ρ
  let W := formFixedTracelessSubrep U B hB
  let σ := W.toRepresentation
  letI : Representation.IsIrreducible σ := formFixedTraceless_irreducible_of_moment_three ρ hd B hsC hsB hB hm
  let Q (L : X) := (ρ (T L).val).val
  have hT₂ (L : X) : (T L).val^2=1 := congrArg Subtype.val (hT L).1
  have hQ (L : X) : formAdjoint B (Q L)=Q L := by
    have hi : ((T L).val)⁻¹=(T L).val := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hT₂ L)
    have he := formAdjoint_representation U B hB (T L).val
    rw [hi] at he
    exact he
  let R (L : X) : formFixedTraceless B :=
    ⟨(traceFree (Q L)).val,(mem_formFixedTraceless B _).mpr ⟨(traceFree (Q L)).property,by
      change formAdjoint B (Q L-(Matrix.trace (Q L)/(Fintype.card ι:ℂ))•1)=_
      rw [map_sub,map_smul,formAdjoint_one,hQ]
      rfl⟩⟩
  have hR (g : G) (L : X) : R (g • L)=σ g (R L) := by
    apply Subtype.ext
    change (traceFree (ρ (T (η g L)).val).val).val=
      conjugationRepresentation U g (traceFree (Q L)).val
    rw [traceFree_conjugation,psu_matrix_conj ρ g (T L).val _ (hη g L)]
  obtain ⟨L⟩ := unitaryLines_nonempty (ε:=ε) h hr
  have hR₀ : R L≠0 := by
    intro he
    have he' := congrArg (fun X₀ : formFixedTraceless B => (X₀:Mat ι)) he
    exact psu_traceFree_ne_zero ρ hρ (hT L).2.1 (Subtype.ext he')
  have hdim := one_lt_finrank_formFixedTraceless B hd hsC hsB
  have hSpan := span_eq_top_of_irreducible_orbit σ hR₀ R (fun g => ⟨g • L,hR g L⟩)
  have hSum : ∑ L : X,R L=0 := invariant_eq_zero_of_irreducible σ hdim _ (by
    intro g
    simp_rw [map_sum,←hR]
    exact Equiv.sum_comp (η g) R)
  obtain ⟨P,hPP,hP1,hPt,hP,hTrace⟩ := point_orbit_projection_with_trace σ R hR hSpan hSum
  have hP' (g : hypSU h r ε) (M N : X) : P (g • M) (g • N)=P M N := by
    obtain ⟨a,ha⟩ := hinner (hypProj h r ε g)
    have he (M : X) : a • M=g • M := by
      change η a M=g • M
      rw [ha,hypProjLineAction_hypProj_apply]
    simpa only [he] using hP a M N
  have ht₀ : P.trace≠0 := by rw [hPt]; exact_mod_cast (by omega : finrank ℂ (formFixedTraceless B)≠0)
  let x := (-2:ℤ)^(2*r+ε-2)
  let d := Fintype.card ι
  let g := (T L).val
  let v := hypUnitaryLineTransvection h (by omega : 3≤2*r+ε) L
  let t := P.trace
  let c := ∑ M : X,P (v • M) M
  have hc : LinearMap.trace ℂ W.toSubmodule (σ g)=c := by
    rw [hTrace]
    apply Finset.sum_congr rfl
    intro M _
    have hi : g⁻¹=g := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hT₂ L)
    rw [hi]
    congr 1
    change η (T L).val M=v • M
    rw [hRoot,hypProjectiveLineTransvection,hypProjLineAction_hypProj_apply]
  obtain ⟨m,hm₀,hmd,hdiv,hmtr⟩ := psu_two_radical_negative_multiplicity ρ hρ A e h hn hK u L
    (T L) (hT L).1 (hT L).2.2
  have hDimW : (finrank ℂ W.toSubmodule : ℂ) =
      (d:ℂ)*((d:ℂ)+(s:ℂ))/2-1 := finrank_formFixedTraceless B hs₂ hsB
  have hChar : LinearMap.trace ℂ W.toSubmodule (σ g) =
      ((Q L).trace^2+(s:ℂ)*(d:ℂ))/2-1 :=
    trace_formFixedTraceless_involution U B hs₂ hsB hB g (hT₂ L)
  have hQTrace : (Q L).trace = (d:ℂ)-2*(m:ℂ) := hmtr
  have hΔ : t-c=2*(m:ℂ)*((d:ℂ)-(m:ℂ)) := by
    change P.trace-c=_
    rw [hPt,←hc,hChar,hDimW,hQTrace]
    ring
  have hDt : 2*(t+1)=(d:ℂ)*((d:ℂ)+(s:ℂ)) := by
    change 2*(P.trace+1)=_
    rw [hPt,hDimW]
    ring
  have hx : (x:ℂ)=unitaryLineParameter r ε := by
    dsimp only [x]
    push_cast
    rfl
  have hCases := unitaryLine_projection_transvection_trace_cases h hr (by omega) P hP' hPP hP1 ht₀ L
  change (3*t=8*(unitaryLineParameter r ε)^2+2*unitaryLineParameter r ε-4 ∧
      t-c=2*(unitaryLineParameter r ε)^2) ∨
    (9*t=8*(unitaryLineParameter r ε)^2+14*unitaryLineParameter r ε-4 ∧
      3*(t-c)=2*((unitaryLineParameter r ε)^2+2*unitaryLineParameter r ε)) ∨
    (9*t=16*(unitaryLineParameter r ε)^2-8*unitaryLineParameter r ε-8 ∧
      3*(t-c)=2*(2*(unitaryLineParameter r ε)^2-2*unitaryLineParameter r ε)) at hCases
  rw [←hx] at hCases
  apply binary_psu_form_degree_arithmetic hn hd hm₀ hmd hdiv hs
  rcases hCases with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · refine Or.inl ⟨?_,?_⟩
    · exact_mod_cast (show 3*(d:ℂ)*((d:ℂ)+(s:ℂ))=16*(x:ℂ)^2+4*(x:ℂ)-2 by
        linear_combination 2*h₁-3*hDt)
    · exact_mod_cast (show (m:ℂ)*((d:ℂ)-(m:ℂ))=(x:ℂ)^2 by
        linear_combination (h₂-hΔ)/2)
  · refine Or.inr (Or.inl ⟨?_,?_⟩)
    · exact_mod_cast (show 9*(d:ℂ)*((d:ℂ)+(s:ℂ))=16*(x:ℂ)^2+28*(x:ℂ)+10 by
        linear_combination 2*h₁-9*hDt)
    · exact_mod_cast (show 3*(m:ℂ)*((d:ℂ)-(m:ℂ))=(x:ℂ)^2+2*(x:ℂ) by
        linear_combination (h₂-3*hΔ)/2)
  · refine Or.inr (Or.inr ⟨?_,?_⟩)
    · exact_mod_cast (show 9*(d:ℂ)*((d:ℂ)+(s:ℂ))=32*(x:ℂ)^2-16*(x:ℂ)+2 by
        linear_combination 2*h₁-9*hDt)
    · exact_mod_cast (show 3*(m:ℂ)*((d:ℂ)-(m:ℂ))=2*(x:ℂ)^2-2*(x:ℂ) by
        linear_combination (h₂-3*hΔ)/2)

/-- The parity and degree on the original nonzero preserved matrix,
without a separately supplied form-sign hypothesis. -/
theorem psu_two_moment_three_exact_degree_of_actual_form
    (ρ : G→*Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3≤Fintype.card ι) (B : Mat ι) (hB₀ : B≠0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hn : 8≤n) (hK : LieModel K .PSU n 2 1) :
    B.transpose=((-1:ℂ)^n)•B ∧ 3*(Fintype.card ι:ℤ)=(2:ℤ)^n+2*(-1:ℤ)^n := by
  obtain ⟨hUnit,hSign⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB₀ hB hm
  let U := hUnit.unit
  have hU : (U:Mat ι)=B := hUnit.unit_spec
  have hpres : ∀ g, (ρ g).val*(U:Mat ι)*(ρ g).val.transpose=(U:Mat ι) := by
    simpa only [hU] using hB
  have hRun (s : ℤ) (hs : s=1 ∨ s= -1) (hT : B.transpose=(s:ℂ)•B) :
      B.transpose=((-1:ℂ)^n)•B ∧ 3*(Fintype.card ι:ℤ)=(2:ℤ)^n+2*(-1:ℤ)^n := by
    have hh : (U:Mat ι).transpose=(s:ℂ)•(U:Mat ι) := by simpa only [hU] using hT
    obtain ⟨hpar,hdegree⟩ := psu_two_moment_three_exact_degree_and_sign ρ hρ hd U hs hh hpres hm A e hn hK
    refine ⟨?_,hdegree⟩
    have hparC : (s:ℂ)=(-1:ℂ)^n := by exact_mod_cast hpar
    rwa [hparC] at hT
  rcases hSign with hSign | hSign
  · exact hRun 1 (Or.inl rfl) (by simpa using hSign)
  · exact hRun (-1) (Or.inr rfl) (by simpa using hSign)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
