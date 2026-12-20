import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUActualOppositionSpan
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryFamilyComparison
import AdditiveDichotomyRebuild.NativeCanonicalWeilChargeRootFamily

/-! The original moment-two binary unitary source and the canonical
nonreal charge block have an actual unital Jordan equivalence. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module GateSemantics ProjectiveTower NativeResidualAlmostSimple
open CFSG.Blueprint CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.Universal.Unitary
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeClassTwoOperatorSystemRepresentatives NativeCanonicalPauliFrame
open NativeCanonicalWeilCenter NativeCyclicChargeNormalizer
open NativeCanonicalWeilTypes NativePauliNormalizerTrace CFSG.LieType.BorelTits
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Exact Jordan comparison with a specified nonreal canonical charge
block, on the literal original matrices and literal Pauli lifts. -/
theorem psu_two_moment_two_canonical_jordan
    (ρ : G→*Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2≤Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (eK : A.simpleSubgroup ≃* K) {F : Type} [Field F] [Finite F] [CharP F 2] {r ε : ℕ}
    (h : UnitaryFieldData 2 1 F) (hε : ε≤1) (hn : 8≤2*r+ε)
    (hK : LieModel K .PSU (2*r+ε) 2 1) (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1)
    (p : Placement 4 (2*r+ε)) (ζ : ℂ) (hζ : ζ^3=1) (hζ₀ : ζ≠1)
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (T : UnitaryLines h r ε→socleLift A)
    (η : G→*Equiv.Perm (UnitaryLines h r ε))
    (hT₂ : ∀ L, T L^2=1) (hTnc : ∀ L, (T L).val∉Subgroup.center G)
    (hT : ∀ L, u (socleLiftProjection A (T L))=hypProjectiveLineTransvection h (by omega) L)
    (hη : ∀ g L, g*(T L).val*g⁻¹=(T (η g L)).val)
    (hinner : ∀ q : hypPSU h r ε, ∃ g : G, η g=hypProjLineAction h r ε q) :
    let n := 2*r+ε
    let D := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
    let E := (collectiveOperator canonicalCubicUnary n).eigenspace ζ
    let d := finrank ℂ E
    ∃ (J : hypSU h r ε→*SUid (unitaryInvolution F 2 1) n)
      («Π» : hypSU h r ε→*ProjectiveMatrixGroup (Bits n))
      (U : hypSU h r ε→MatUnit (Bits n)) (V : UnitaryLines h r ε→MatUnit (Bits n))
      (hVC : ∀ L, Commute D (V L)) (Φ : Mat ι ≃ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ),
      Function.Surjective J ∧
      (∀ z ∈ hypScalars h r ε, ∃ c : Fˣ, (J z).val.val=(c:F)•1) ∧
      (∀ g, project (U g)=«Π» g ∧ Commute D (U g) ∧
        RealizesAction (standardSystem n) (U g) (generalLinearWeilBinaryAction hF w hw n (J g).val)) ∧
      (∀ L, project (V L)=«Π» (hypUnitaryLineTransvection h (by omega) L)) ∧
      (∀ L, Φ (ρ (T L).val).val=LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ E)
        (commutingEigenspaceRestriction (collectiveOperator canonicalCubicUnary n)
          (Matrix.toLinAlgEquiv' ((V L):QubitMatrix n)) ζ
          ((hVC L).map
            ((Matrix.toLinAlgEquiv' (R := ℂ) («n» := Bits n)).toMonoidHom.comp
              (Units.coeHom (QubitMatrix n)))))) ∧
      Φ 1=1 ∧ (∀ M N, (Φ M*Φ N).trace=(M*N).trace) ∧
      ∀ M N, Φ (M*N+N*M)=Φ M*Φ N+Φ N*Φ M := by
  classical
  let n := 2*r+ε
  let a := (2:ℂ)^(n-2)
  let s := (-1:ℂ)^n
  let b := Fintype.card ι-(2:ℕ)^(n-2)
  let E := (collectiveOperator canonicalCubicUnary n).eigenspace ζ
  let d := finrank ℂ E
  let X := UnitaryLines h r ε
  let _ : Fintype X := Fintype.ofFinite _
  let R (L : X) : Mat ι := (ρ (T L).val).val
  let ψ := (Units.coeHom (Mat ι)).comp ((matrixUnitHom ρ).comp (socleLift A).subtype)
  let opp (L M : X) := ¬LineOrth h L M
  let third (L M : X) := hypUnitaryLineTransvection h (by omega : 3≤n) L • M
  obtain ⟨hSpan,hb,hRtr,hGram,hDim⟩ :=
    psu_two_actual_opposition_span ρ hρ hd hm A eK h hε hn hK u T η hT₂ hTnc hT hη hinner
  obtain ⟨J,«Π»,U,V,hVC,S,hJsurj,hJs,hUd,hVproj,hVL,hS,hSGram,hSJ⟩ :=
    canonical_nonreal_charge_root_family h hn hF w hw p ζ hζ hζ₀
  have hDegree := psu_two_moment_two_exact_degree ρ hρ hd hm A eK hn hK
  have hCanDegree := nonreal_cubic_sector_degree n ζ hζ hζ₀
  have hCard : Fintype.card ι=Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    have hSource : 3*(Fintype.card ι:ℤ)=(2:ℤ)^n-(-1)^n := hDegree
    have hTarget : 3*(d:ℤ)=(2:ℤ)^n-(-1)^n := hCanDegree
    have hcast : (Fintype.card ι:ℤ)=(d:ℤ) :=
      mul_left_cancel₀ (by norm_num : (3:ℤ)≠0) (hSource.trans hTarget.symm)
    exact_mod_cast hcast
  have hDc : 3*(Fintype.card ι:ℂ)=4*a-s := by
    have h : 3*(Fintype.card ι:ℂ)=(2:ℂ)^n-(-1)^n := by exact_mod_cast hDegree
    have ha : (2:ℂ)^n=4*a := by
      conv_lhs => rw [show n=2+(n-2) by omega,pow_add]
      norm_num [a]
    rw [←ha]
    exact h
  have htr (L : X) : (R L).trace=(S L).trace := by
    rw [(hRtr L).1,(hS L).2]
    push_cast
    linear_combination hDc/3
  have hGram' (L M : X) : (R L*R M).trace=(S L*S M).trace := by
    have he := (congrArg (fun M₀ : Matrix X X ℂ => M₀ L M) hGram).trans
      (psuLineGramFormula_exact_entries h (by omega) hd hDegree L M)
    by_cases hLM : L=M
    · subst M
      rw [(hS L).1,Matrix.trace_one,←hCard]
      simpa using he
    · rw [hSGram L M hLM]
      simpa only [ite_eq_right hLM] using he
  have hR₂ (L : X) : R L*R L=1 := by
    change ψ (T L)*ψ (T L)=1
    rw [←map_mul,←pow_two,hT₂,map_one]
  have hRherm (L : X) : (R L).IsHermitian := by
    have hU : R L*(R L)ᴴ=1 := (ρ (T L).val).property.2
    change (R L)ᴴ=R L
    calc
      _ = (R L*R L)*(R L)ᴴ := by rw [hR₂,Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc,hU,Matrix.mul_one]
  have hRthird (L M : X) : R L*R M*R L=R (third L M) := by
    change ψ (T L)*ψ (T M)*ψ (T L)=ψ (T (third L M))
    rw [←map_mul,←map_mul,psu_two_lifted_line_inner h A eK hn hK u T hT₂ hT]
  have hRJ (L M : X) (ho : opp L M) :
      R L*R M+R M*R L=-(1:Mat ι)-R L-R M-R L*R M*R L := by
    have hc := psu_two_lifted_linePair_cube A eK h hn hK u ho (hT₂ L) (hT₂ M) (hT L) (hT M)
    have hC : (R L*R M)^3=1 := by
      change (ψ (T L)*ψ (T M))^3=1
      rw [←map_mul,←map_pow,hc,map_one]
    have ht₁ : (R L).trace=(Fintype.card ι:ℂ)-2*a := by simpa [a] using (hRtr L).1
    have ht₂ : (R M).trace=(Fintype.card ι:ℂ)-2*a := by simpa [a] using (hRtr M).1
    have ht₃ : (R L*R M).trace=3*a-2*(Fintype.card ι:ℂ) := by
      have hne : L≠M := fun e => ho (e ▸ lineOrth_self h L)
      rw [hGram',hSGram L M hne,if_neg ho]
      linear_combination (2/3:ℂ)*hDc
    exact unitary_pair_jordan_of_traces (R L) (R M) (hR₂ L) (hR₂ M) hC a ht₁ ht₂ ht₃
  obtain ⟨Φ,hΦ₁,hΦR,hΦtr,hΦJ⟩ := unitary_root_families_jordan_equiv R S opp third hCard hSpan htr hGram'
    hR₂ (fun L => (hS L).1) hRherm (fun L M _ => hRthird L M) (fun L M ho => (hSJ L M ho).1)
    hRJ (fun L M ho => (hSJ L M ho).2) b hb (fun L => (hRtr L).2) hDim
  exact ⟨J,«Π»,U,V,hVC,Φ,hJsurj,hJs,hUd,hVproj,fun L => (hΦR L).trans (hVL L),hΦ₁,hΦtr,hΦJ⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
