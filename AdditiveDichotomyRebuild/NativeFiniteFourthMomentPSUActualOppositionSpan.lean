import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUAxisAction
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUAxisArithmetic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryAxisOperatorSpan
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryRootGramIsometry

/-! The original moment-two unitary matrices have the opposition span
required by the canonical Jordan comparison. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module NativeResidualAlmostSimple CFSG.Blueprint CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LocalAnalysis.GorensteinLyons CFSG.LocalAnalysis.GorensteinLyons.FourUnitary
open CFSG.LocalAnalysis.GorensteinLyons.FourUnitary.AxisFlag
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The actual faithful moment-two source yields a single equivariant
family of complete transvection data, with a dimension bound at each axis. -/
theorem psu_two_actual_opposition_span
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (eK : A.simpleSubgroup ≃* K) {F : Type} [Field F] {r ε : ℕ}
    (h : UnitaryFieldData 2 1 F) (hε : ε≤1) (hn : 8≤2*r+ε)
    (hK : LieModel K .PSU (2*r+ε) 2 1) [DecidableEq (UnitaryLines h r ε)]
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (T : UnitaryLines h r ε→socleLift A)
    (η : G→*Equiv.Perm (UnitaryLines h r ε))
    (hT₂ : ∀ L, T L^2=1) (hTnc : ∀ L, (T L).val ∉ Subgroup.center G)
    (hT : ∀ L, u (socleLiftProjection A (T L))=hypProjectiveLineTransvection h (by omega) L)
    (hη : ∀ g L, g*(T L).val*g⁻¹=(T (η g L)).val)
    (hinner : ∀ q : hypPSU h r ε, ∃ g : G, η g=hypProjLineAction h r ε q) :
    let R (L : UnitaryLines h r ε) := (ρ (T L).val).val
    let a := (2:ℕ)^(2*r+ε-2)
    let b := Fintype.card ι-a
    let τ := (Fintype.card ι:ℂ)-2*(a:ℂ)
    Submodule.span ℂ (Set.range R)=⊤ ∧ 0<b ∧
    (∀ L, (R L).trace=τ ∧ (axialPositiveProjector (R L)).trace=(b:ℂ)) ∧
    (fun L M => (R L*R M).trace : Matrix (UnitaryLines h r ε) (UnitaryLines h r ε) ℂ)=
      psuLineGramFormula h (Fintype.card ι) ∧
    ∀ L : UnitaryLines h r ε, Fintype.card ι^2 ≤
      finrank ℂ (Submodule.span ℂ ({1,R L} ∪
        Set.range (fun M : {M : UnitaryLines h r ε // ¬LineOrth h L M} => R M.val) : Set (Mat ι)))+(b^2-1) := by
  classical
  let X := UnitaryLines h r ε
  let V := HypIndex r ε → F
  let B := hypForm h r ε
  let a := (2:ℕ)^(2*r+ε-2)
  let b := Fintype.card ι-a
  let τ := (Fintype.card ι:ℂ)-2*(a:ℂ)
  let ψ := (Units.coeHom (Mat ι)).comp ((matrixUnitHom ρ).comp (socleLift A).subtype)
  let R (L : X) := ψ (T L)
  have hRValue (L : X) : R L=(ρ (T L).val).val := rfl
  let _ : Finite F := h.finite
  let _ : Fintype F := Fintype.ofFinite _
  have hr : 2≤r := by omega
  have hDegree := psu_two_moment_two_exact_degree ρ hρ hd hm A eK hn hK
  obtain ⟨-,hb,hτ,hdet,hproj,hxb,hDim⟩ :=
    psu_axis_degree_arithmetic (by omega : 4≤2*r+ε) hDegree
  obtain ⟨α,β,hα,hcoeff⟩ := psuLineGramFormula_axis_coefficients h hr hd hDegree
  have hcast : (a:ℂ)=(2:ℂ)^(2*r+ε-2) := by simp [a]
  have htr (L : X) : (R L).trace=τ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he⟩ :=
      psu_two_moment_two_radical_trace ρ hρ hd hm A eK h hn hK u L (T L) (hT₂ L) (hT L)
    simpa only [hRValue,τ,hcast] using he
  have hproj' (L : X) : (axialPositiveProjector (R L)).trace=(b:ℂ) := by
    rw [axialPositiveProjector,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_one,smul_eq_mul,htr]
    exact (show (1/2:ℂ)*((Fintype.card ι:ℂ)+τ)=((Fintype.card ι:ℂ)+τ)/2 by ring).trans hproj
  have hTpow (L : X) : (T L).val^2=1 := congrArg Subtype.val (hT₂ L)
  have hspan : Submodule.span ℂ (Set.range R)=⊤ := psu_two_moment_two_raw_line_span ρ hρ hd hm h hr
    (fun L => (T L).val) η τ hτ htr hTnc hη
  let E (L : X) : ∃ (e f : V), e≠0 ∧ B e e=0 ∧ B f f=0 ∧ B e f=1 ∧ (L:Submodule F V)=F∙e := by
    obtain ⟨e,he₀,he,hL⟩ := exists_eq_span_of_mem_hypIsotropicLines h L.property
    obtain ⟨f,hef,hf⟩ := (hermitian_hyperbolic_splitting h (hypForm_isSymm h)
      (hypForm_separatingLeft h) he₀ he).1
    exact ⟨e,f,he₀,he,hf,hef,hL⟩
  have hGram : (fun L M => (R L*R M).trace : Matrix X X ℂ)=psuLineGramFormula h (Fintype.card ι) := by
    obtain ⟨L₀⟩ := unitaryLines_nonempty (ε:=ε) h hr
    obtain ⟨e,f,he₀,he,hf,hef,hL⟩ := E L₀
    let M₀ := unitaryAxisChart h L₀ hL he hf hef 1
    exact (psu_two_moment_two_line_gram_and_pair_trace ρ hd hm h hr hDegree
      (fun L => (T L).val) η hTpow (fun L => by simpa only [hRValue,τ,hcast] using htr L)
      hη hinner L₀ M₀.val M₀.property).1
  refine ⟨hspan,hb,fun L => ⟨htr L,hproj' L⟩,hGram,?_⟩
  intro L
  obtain ⟨e,f,he₀,he,hf,hef,hL⟩ := E L
  let P := axisKernel B e
  let Q := {M : X // ¬LineOrth h L M}
  let Z : P≃Q := unitaryAxisChart h L hL he hf hef
  let _ : Finite P := Finite.of_injective Z Z.injective
  let _ : Fintype P := Fintype.ofFinite _
  let z : P := ⟨hermTransvectionGL B he 1,transvectionGL_mem_axisKernel (hypForm_isSymm h) he⟩
  let D (g : P) : Mat ι := R (Z g).val
  have hPow : R L*R L=1 := by change ψ (T L)*ψ (T L)=1; rw [←map_mul,←pow_two,hT₂,map_one]
  have hZ (g : P) : R L*D g*R L=D (z*g) := by
    change ψ (T L)*ψ (T (Z g).val)*ψ (T L)=ψ (T (Z (z*g)).val)
    rw [←map_mul,←map_mul,psu_two_lifted_axis_chart_shift h A eK (by omega) hε hn hK
      u T hT₂ hT he₀ L hL he hf hef g]
  have hpair (M N : X) : (R M*R N).trace=
      α*(unitaryLineParameter r ε*(if M=N then 1 else 0)-unitaryLineIncidence h r ε M N)+β :=
    (congrArg (fun K : Matrix X X ℂ => K M N) hGram).trans (hcoeff M N)
  have hZorth (g k : P) : unitaryLineIncidence h r ε (Z g).val (Z k).val=axisOppositionIncidence h f g k := by
    have hiff := hypNormalizedOppositeLines_orth_iff h L hL
      ((axisNormalizedOrbitEquiv (hypForm_isSymm h) he hf hef) g)
      ((axisNormalizedOrbitEquiv (hypForm_isSymm h) he hf hef) k)
    change LineOrth h (Z g).val (Z k).val ↔ B (axisApply g f) (axisApply k f)=0 at hiff
    change (if LineOrth h (Z g).val (Z k).val then (1:ℂ) else 0) =
      (if B (axisApply g f) (axisApply k f)=0 then (1:ℂ) else 0)
    simp only [hiff]
  have hDZ (g k : P) : (D g*D k).trace=α*(unitaryLineParameter r ε*(if g=k then 1 else 0)-
      axisOppositionIncidence h f g k)+β := by
    rw [show (D g*D k).trace=(R (Z g).val*R (Z k).val).trace from rfl,hpair,hZorth]
    have heq : (Z g).val=(Z k).val ↔ g=k := ⟨fun h => Z.injective (Subtype.ext h),fun h => by rw [h]⟩
    simp only [heq]
  have hKτ (g : P) : (R L*D g).trace=β := by
    have h₀ := (Z g).property
    have hne : L≠(Z g).val := fun he => h₀ (he ▸ lineOrth_self h L)
    simpa [D,unitaryLineIncidence,h₀,hne] using hpair L (Z g).val
  have hlower := unitaryAxis_operator_span_lower_bound h hr he₀ L hL he hf hef D (R L) hPow hZ
    τ β α β (htr L) (fun g => htr (Z g).val) hKτ hdet hα hDZ b (by simpa [a] using hxb)
  have hRange : Set.range D=Set.range (fun M : Q => R M.val) := by
    ext X₀
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨Z g,rfl⟩
    · rintro ⟨M,rfl⟩
      obtain ⟨g,rfl⟩ := Z.surjective M
      exact ⟨g,rfl⟩
  rw [hRange] at hlower
  exact hDim.trans (Nat.add_le_add_right hlower _)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
