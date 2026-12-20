import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUEvenHigherAverage
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigher

/-! Higher-rank unitary socles in even characteristic at arbitrary actual degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUEvenHigher

open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives PSUOddHigher
open CFSG.Blueprint CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.BorelTits CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open Representation Module Matrix
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem unitary_four_form_dimension_contradiction {m N d : ℕ}
    (hm : 2 ≤ m) (hd : 3*4^m≤d)
    (hN : (N:ℤ)*((4:ℤ)^2-1) =
      ((4:ℤ)^(m+2)-(-1)^(m+2))*((4:ℤ)^(m+1)-(-1)^(m+1)))
    (hD : (d:ℤ)*((d:ℤ)-1)≤2*((N:ℤ)+1)) : False := by
  let a := (4:ℤ)^m
  let e := (-1:ℤ)^(m+1)
  have he₂ : e^2=1 := by dsimp [e]; rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have he : e=1 ∨ e= -1 := mul_self_eq_one_iff.mp (by simpa only [pow_two] using he₂)
  have ha : 16≤a := by
    dsimp only [a]
    exact_mod_cast ((by decide : (16:ℕ)≤4^2).trans (Nat.pow_le_pow_right (by decide) hm))
  have hd₁ : 3*a≤(d:ℤ) := by
    dsimp only [a]
    exact_mod_cast hd
  have hd₂ : 3*a-1≤(d:ℤ)-1 := by omega
  have hprod := mul_le_mul hd₁ hd₂ (show 0≤3*a-1 by omega) (show 0≤(d:ℤ) by positivity)
  have hCount : 15*(N:ℤ)=(16*a+e)*(4*a-e) := by
    rw [pow_add (4:ℤ) m 2,pow_succ (4:ℤ) m,show m+2=m+1+1 by omega,pow_succ (-1:ℤ) (m+1)] at hN
    change (N:ℤ)*((4:ℤ)^2-1)=(a*4^2-e*(-1))*(a*4-e) at hN
    linear_combination hN
  have hC : 15*(N:ℤ)≤64*a^2+12*a-1 := by
    rcases he with eq | eq <;> rw [eq] at hCount <;> nlinarith
  have hGap : 2*((N:ℤ)+1)<(3*a)*(3*a-1) := by
    nlinarith [mul_nonneg (show 0≤a-16 by omega) (show 0≤a by omega)]
  exact (not_lt_of_ge (hprod.trans hD)) hGap

private theorem actual_even_unitary_component_data [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m f : ℕ} (hm : 2 ≤ m) (hq : 4≤2^f)
    (hK : LieModel A.simpleSubgroup .PSU (m+2) 2 f)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation]
    (hW : ∀ (Z : Type) [Group Z] [Fintype Z] (β : Z →* G),
      (traceFree (representedRootAverage ρ β)).val ∈ W.toSubmodule) :
    let q := 2^f
    (q-1)*q^m ≤ Fintype.card ι ∧
      ∃ N : ℕ, finrank ℂ W.toSubmodule ≤ N ∧
        (N : ℤ)*((q : ℤ)^2-1) =
          ((q : ℤ)^(m+2)-(-1)^(m+2))*((q : ℤ)^(m+1)-(-1)^(m+1)) := by
  classical
  obtain ⟨⟨hp,hf,-,-⟩,F,hField,hFin,hF,⟨e⟩⟩ :=
    hK.statedClassicalModel_of_ne_zero (by omega)
  let : Field F := hField
  let : Finite F := hFin
  let : Fintype F := Fintype.ofFinite F
  let : Fact (Nat.Prime 2) := ⟨hp⟩
  let : CharP F 2 := charP_of_card_eq_prime_pow (f := f*2)
    (by rw [← Nat.card_eq_fintype_card,hF,← pow_mul])
  let h : UnitaryFieldData 2 f F := ⟨hp,hf,by rw [hF,←pow_mul,mul_comm f 2]⟩
  let r := (m+2)/2
  let ε := (m+2)%2
  have hdim : m+2=2*r+ε := by dsimp [r,ε]; omega
  have hr : 2≤r := by dsimp [r]; omega
  have hε : ε≤1 := by dsimp [ε]; omega
  obtain ⟨u,L,ℓ,hL,hℓ⟩ := exists_projective_unitary_center_line_with_lift hF h hdim (by omega)
  obtain ⟨b,hbs,hb⟩ := exists_actual_unitary_cover_of_field_ge_three hF A e hf
    (by omega) (by omega) (fun he => by have := congrArg Prod.snd he; omega)
  let Z := center0 (unitaryInvolution F 2 f) (unitaryInvolution_involutive hF) (m:=m)
  have hBase : Set.range (fun z : Z => (e.trans u) (socleLiftProjection A (b z.val))) =
      lineRootElements h L := by
    change Set.range (fun z : Z => u ((e.toMonoidHom.comp ((socleLiftProjection A).comp b)) z.val)) = _
    rw [hb]
    exact hL
  have hc := actual_unitary_cover_kernel_coprime hF A e hf b hbs hb
  have hD := actual_unitary_radical_degree hF ρ hρ A e b hb hf hm
  have hAvg := matrix_root_average_nonscalar hF ρ A b
    (actual_even_unitary_root_average_not_scalar hF h ρ hρ A e b hb hc u ℓ hℓ L hL hr)
  have hC := actual_unitary_component_bound_of_average hF h ρ A e (e.trans u) L b hbs hb
    hBase hf (by omega) hε (by omega) (by omega) hAvg W (by
      letI : Fintype Z := Fintype.ofFinite _
      exact hW Z ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z))))
  refine ⟨hD,Nat.card (hypIsotropicLines h r ε),hC,?_⟩
  simpa only [← hdim,show m+2-1=m+1 by omega] using
    card_hypLines (r:=r) (ε:=ε) h (by omega : 1≤r)

/-- No higher even-field unitary simple socle of field order at least four
supports either of the actual represented low fourth moments. -/
theorem no_even_psu_higher_socle_of_both_moments
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3≤Fintype.card ι) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n f : ℕ} (hn : 4≤n) (hq : 4≤2^f)
    (hK : LieModel A.simpleSubgroup .PSU n 2 f)
    (hMoment : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ B : Mat ι, B≠0 ∧ (∀ g, (ρ g).val*B*(ρ g).val.transpose=B) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) : False := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
  have hm : 2 ≤ m := by omega
  rcases hMoment with hM | ⟨B,hB₀,hB,hM⟩
  · let W := traceZeroSubrepresentation (matrixUnitHom ρ)
    letI : IsIrreducible W.toRepresentation := traceZero_irreducible ρ (by omega) hM
    obtain ⟨hD,N,hC,hN⟩ := actual_even_unitary_component_data ρ hρ A hm hq hK W
      (fun _ _ _ β => (traceFree (representedRootAverage ρ β)).property)
    change finrank ℂ (TraceZero ι)≤N at hC
    rw [finrank_traceZero] at hC
    exact odd_unitary_moment_two_dimension_contradiction (by omega) hm hD hN (by omega)
  obtain ⟨⟨B',rfl⟩,hsgn⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB₀ hB hM
  obtain ⟨s,hs,hsB⟩ : ∃ s : ℤ, (s=1 ∨ s = -1) ∧ (B' : Mat ι).transpose=(s:ℂ) • (B' : Mat ι) := by
    rcases hsgn with hh | hh
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one,one_smul] using hh⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using hh⟩
  have hsC : (s : ℂ)=1 ∨ (s:ℂ)= -1 := by rcases hs with rfl | rfl <;> norm_num
  have hsC₂ : (s:ℂ)^2=1 := by rcases hs with rfl | rfl <;> norm_num
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) B' hB
  letI : IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ hd B' hsC hsB hB hM
  have hW : ∀ (Z : Type) [Group Z] [Fintype Z] (β : Z →* G),
      (traceFree (representedRootAverage ρ β)).val ∈ W.toSubmodule := by
    intro Z _ _ β
    let M := representedRootAverage ρ β
    apply (mem_formFixedTraceless B' _).mpr
    refine ⟨(traceFree M).property,?_⟩
    change formAdjoint B' (M-(Matrix.trace M/(Fintype.card ι:ℂ)) • 1)=
      M-(Matrix.trace M/(Fintype.card ι:ℂ)) • 1
    rw [map_sub,map_smul,formAdjoint_one,
      show formAdjoint B' M=M from representedRootAverage_formAdjoint ρ β B' hB]
  obtain ⟨hD,N,hC,hN⟩ := actual_even_unitary_component_data ρ hρ A hm hq hK W hW
  have hWdim : (finrank ℂ W.toSubmodule : ℚ) =
      (Fintype.card ι:ℚ)*((Fintype.card ι:ℚ)+(s:ℚ))/2-1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact finrank_formFixedTraceless B' hsC₂ hsB
  have hUpperQ : (Fintype.card ι:ℚ)*((Fintype.card ι:ℚ)-1)≤2*((N:ℚ)+1) := by
    have hU : (finrank ℂ W.toSubmodule : ℚ)≤N := by exact_mod_cast hC
    rcases hs with rfl | rfl <;> norm_num at hWdim <;>
      nlinarith [show (0:ℚ)≤Fintype.card ι by positivity]
  have hUpper : (Fintype.card ι:ℤ)*((Fintype.card ι:ℤ)-1)≤2*((N:ℤ)+1) := by
    exact_mod_cast hUpperQ
  by_cases h₄ : 2^f=4
  · rw [h₄] at hD hN
    exact unitary_four_form_dimension_contradiction hm (by norm_num at hD ⊢; exact hD) hN hUpper
  exact odd_unitary_moment_three_dimension_contradiction (by omega) hm hD hN hUpper

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUEvenHigher
