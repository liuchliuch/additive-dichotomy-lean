import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUQuadraticRootLift
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUQuadraticRootFourier
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigher
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormAntiFixed

/-! The quadratic weighted root removes the degree restriction in odd
characteristic. Its scalar-stable orbit is indexed by the actual isotropic lines. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeResidualAlmostSimple NativeCoprimeCentralRootLift
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives
open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open Representation Module Matrix
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

private theorem weighted_orbit_finrank_le {G I W : Type*} [Group G] [Fintype I]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) [IsIrreducible σ] (T : I → W) (i₀ : I) (hn : T i₀ ≠ 0)
    (he : ∀ g i, ∃ (c : ℂ) (j : I), σ g (T i)=c • T j) :
    finrank ℂ W ≤ Fintype.card I := by
  classical
  let U : Subrepresentation σ := ⟨Submodule.span ℂ (Set.range T),by
    intro g x hx
    refine Submodule.span_induction (p := fun w _ => σ g w∈Submodule.span ℂ (Set.range T)) ?_
      (by simp) (fun _ _ _ _ ha hb => by simpa only [map_add] using add_mem ha hb)
      (fun a _ _ ha => by simpa only [map_smul] using Submodule.smul_mem _ a ha) hx
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,j,h⟩ := he g i
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)⟩
  have hU : U≠⊥ := by
    intro hh
    have hi : T i₀∈U := Submodule.subset_span ⟨i₀,rfl⟩
    rw [hh] at hi
    change T i₀ ∈ (⊥ : Submodule ℂ W) at hi
    exact hn ((Submodule.mem_bot ℂ).mp hi)
  have htop : Submodule.span ℂ (Set.range T)=⊤ :=
    congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top U).resolve_left hU)
  have hsurj : Function.Surjective (Fintype.linearCombination ℂ T) := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination,htop]
  simpa only [finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_surjective hsurj

variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- No bound on divisibility of the degree is needed. The literal
ordinary moment or the form moment over a field of order at least five
contradicts the radical degree and the quadratic weighted line orbit. -/
theorem no_odd_psu_higher_socle_of_fourth_moment_arbitrary_degree_cases
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3≤Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 2 ≤ m) (hp₂ : p≠2) (hexc : (m+2,p^f)≠(4,3))
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f)
    (hMoment : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      (5≤p^f ∧ ∃ B : Mat ι, B≠0 ∧ (∀ g, (ρ g).val*B*(ρ g).val.transpose=B) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)) : False := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨hp,hf,-,-⟩,F,hField,hFin,hF,⟨e⟩⟩ :=
    hK.statedClassicalModel_of_ne_zero (by omega : m+2 ≠ 0)
  let : Field F := hField
  letI : Finite F := hFin
  letI : Fintype F := Fintype.ofFinite _
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP F p := charP_of_card_eq_prime_pow (f := f*2)
    (by rw [← Nat.card_eq_fintype_card,hF,← pow_mul])
  let h : UnitaryFieldData p f F := ⟨hp,hf,by rw [hF,← pow_mul,Nat.mul_comm f 2]⟩
  let r := (m+2)/2
  let ε := (m+2)%2
  have hdim : m+2=2*r+ε := by dsimp [r,ε]; omega
  have hr : 2≤r := by dsimp [r]; omega
  have hε : ε≤1 := by dsimp [ε]; omega
  obtain ⟨u,L,hL⟩ := exists_projective_unitary_center_line hF h hdim (by omega)
  obtain ⟨b,hbs,hb⟩ := exists_actual_unitary_cover hF A e hf hp₂ (by omega) hexc
  have hc := actual_unitary_cover_kernel_coprime hF A e hf b hbs hb
  have hdeg := (actual_unitary_root_degree_and_average_if hF ρ hρ A e b hb hf hp₂ hm).1
  let uA := e.trans u
  let I := hypIsotropicLines h r ε
  let K := h.fixedField
  letI : Fintype I := Fintype.ofFinite _
  letI : Fintype K := Fintype.ofFinite _
  choose v hv₀ hv hvL using fun T : I => exists_eq_span_of_mem_hypIsotropicLines h T.property
  obtain ⟨ζ,hζ⟩ := exists_nonzero_traceZero h
  obtain ⟨η,β,hβinj,hβ,hMove⟩ := exists_actual_unitary_semilinear_root_family h A uA hc hp₂
    (by omega) hε (by omega) v hv₀ hv hvL ζ hζ
  let Z := center0 (unitaryInvolution F p f) (unitaryInvolution_involutive hF) (m := m)
  let π := socleLiftProjection A
  have hbase : Set.range (fun z : Z => uA (π (b z.val)))=lineRootElements h L := by
    change Set.range (fun z : Z => u ((e.toMonoidHom.comp ((socleLiftProjection A).comp b)) z.val))=_
    rw [hb]
    exact hL
  have hbaseLift (x : K) : ∃ z : Z, b z.val=β L (Multiplicative.ofAdd x) := by
    have hx : uA (π (β L (Multiplicative.ofAdd x))) ∈ lineRootElements h L := by
      rw [(hβ L _).2,← range_unitaryProjectiveRoot h (hv₀ L) (hv L) (hvL L) ζ hζ]
      exact ⟨Multiplicative.ofAdd x,rfl⟩
    obtain ⟨z,hz⟩ := hbase.symm ▸ hx
    have hpz : (b z.val)^p=1 := by rw [← map_pow,root_pow_defining_prime hF z,map_one]
    exact ⟨z,unique_pow_lift (socleLiftProjection_ker_central A) hc (uA.injective hz)
      hpz (hβ L _).1⟩
  let β₀ (T : I) := (socleLift A).subtype.comp (β T)
  let R (T : I) := (matrixUnitHom ρ).comp (β₀ T)
  have hβn (x : K) (hx : x≠0) : β L (Multiplicative.ofAdd x)≠1 := by
    intro hh
    apply hx
    change Multiplicative.ofAdd x=(1 : Multiplicative K)
    exact hβinj L (hh.trans (map_one _).symm)
  obtain ⟨z₀,hz₀⟩ := hbaseLift 1
  have hz₁ : z₀≠1 := fun hh => hβn 1 one_ne_zero (by rw [← hz₀,hh]; exact map_one b)
  let C := Matrix.trace (R L (Multiplicative.ofAdd 1)).val
  have hTrace (x : K) (hx : x≠0) : Matrix.trace (R L (Multiplicative.ofAdd x)).val=C := by
    obtain ⟨z,hz⟩ := hbaseLift x
    have hzn : z≠1 := fun hh => hβn x hx (by rw [← hz,hh]; exact map_one b)
    obtain ⟨g,hg⟩ := standard_unitary_root_nonidentity_conjugate h hF hm z₀ z hz₁ hzn
    have hθ := congrArg (fun y => (matrixUnitHom ρ) ((b y).val)) hg
    change ((matrixUnitHom ρ).comp ((socleLift A).subtype.comp b)) (g*z₀.val*g⁻¹) =
      ((matrixUnitHom ρ).comp ((socleLift A).subtype.comp b)) z.val at hθ
    rw [map_mul,map_mul,map_inv] at hθ
    let g' := ((matrixUnitHom ρ).comp ((socleLift A).subtype.comp b)) g
    have he : (R L (Multiplicative.ofAdd x)) =
        g'*(R L (Multiplicative.ofAdd 1))*g'⁻¹ := by
      rw [show R L (Multiplicative.ofAdd x) = (matrixUnitHom ρ) (b z.val).val from by
          change _ = _; rw [hz]; rfl,
        show R L (Multiplicative.ofAdd 1) = (matrixUnitHom ρ) (b z₀.val).val from by
          change _ = _; rw [hz₀]; rfl]
      exact hθ.symm
    rw [he]
    exact Matrix.trace_units_conj g' (R L (Multiplicative.ofAdd 1)).val
  letI : CharP K p := ⟨fun n => by
    rw [← (Subfield.subtype K).injective.eq_iff,map_natCast,map_zero]
    exact CharP.cast_eq_zero_iff F p n⟩
  let χ := quadraticRootWeight K
  have hχ : χ≠1 := quadraticRootWeight_ne_one (by rw [ringChar.eq K p]; exact hp₂)
  let M (T : I) := weightedParameter χ (R T)
  have hM₀ : M L≠0 := weightedParameter_ne_zero_of_unitary_nontrivial χ hχ ρ (β₀ L) (by
    refine ⟨1,fun hh => ?_⟩
    have hx : β₀ L (Multiplicative.ofAdd 1)=1 := hρ (Subtype.ext (by simpa using hh))
    exact hβn 1 one_ne_zero (Subtype.ext hx))
  have hMtr : Matrix.trace (M L)=0 := weightedParameter_trace_eq_zero χ hχ (R L) C hTrace
  let U := matrixUnitHom ρ
  have hM (g : G) (T : I) :
      ∃ c : ℂ, conjugationRepresentation U g (M T)=c • M (η g T) := by
    obtain ⟨a,φ,he⟩ := hMove g T
    refine ⟨(χ (a:K))⁻¹,?_⟩
    exact weightedParameter_conjugation_semilinear χ U (β₀ T) (β₀ (η g T)) g a φ
      (quadraticRootWeight_apply_equiv φ) he
  have hMfree (c : ℂ) (T : Mat ι) : (traceFree (c • T)).val=c • (traceFree T).val := by
    change c • T-(Matrix.trace (c • T)/(Fintype.card ι:ℂ)) • 1=
      c • (T-(Matrix.trace T/(Fintype.card ι:ℂ)) • 1)
    rw [Matrix.trace_smul,smul_eq_mul,smul_sub,smul_smul,mul_div_assoc]
  have hBound (W : Subrepresentation (conjugationRepresentation U))
      [IsIrreducible W.toRepresentation]
      (hmem : ∀ T : I, (traceFree (M T)).val∈W.toSubmodule) :
      finrank ℂ W.toSubmodule≤Nat.card I := by
    let V (T : I) : W.toSubmodule := ⟨(traceFree (M T)).val,hmem T⟩
    have hn : V L≠0 := by
      intro he
      have hz : (traceFree (M L)).val=0 := congrArg Subtype.val he
      apply hM₀
      simpa [traceFree,hMtr] using hz
    rw [Nat.card_eq_fintype_card]
    exact weighted_orbit_finrank_le W.toRepresentation V L hn (by
      intro g T
      obtain ⟨c,hc⟩ := hM g T
      exact ⟨c,η g T,Subtype.ext (by
        change conjugationRepresentation U g (traceFree (M T)).val=_
        rw [traceFree_conjugation,hc,hMfree]; rfl)⟩)
  let N := Nat.card I
  have hN : (N : ℤ)*((p^f:ℤ)^2-1) =
      ((p^f:ℤ)^(m+2)-(-1)^(m+2))*((p^f:ℤ)^(m+1)-(-1)^(m+1)) := by
    simpa only [N,I,← hdim,show m+2-1=m+1 by omega,Nat.cast_pow] using
      card_hypLines (r := r) (ε := ε) h (by omega : 1≤r)
  rcases hMoment with h₂ | ⟨hq,B,hB0,hB,h₃⟩
  · let W := traceZeroSubrepresentation U
    letI : IsIrreducible W.toRepresentation := traceZero_irreducible ρ (by omega) h₂
    have hUpper := hBound W (fun T => (traceFree (M T)).property)
    change finrank ℂ (TraceZero ι)≤N at hUpper
    rw [finrank_traceZero] at hUpper
    have hq₀ : 3≤p^f := (show 3≤p by have := hp.two_le; omega).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hf)
    exact odd_unitary_moment_two_dimension_contradiction hq₀ hm hdeg (by push_cast; exact hN)
      (by omega)
  obtain ⟨⟨bform,rfl⟩,hsgn⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB h₃
  obtain ⟨s,hs,hsB⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ (bform : Mat ι).transpose=(s:ℂ) • (bform : Mat ι) := by
    rcases hsgn with hh | hh
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one,one_smul] using hh⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using hh⟩
  have hsC : (s:ℂ)=1 ∨ (s:ℂ)= -1 := by rcases hs with rfl | rfl <;> norm_num
  have hs₂ : (s:ℂ)^2=1 := by rcases hs with rfl | rfl <;> norm_num
  have hAdj (T : I) : formAdjoint bform (M T)=χ (-1) • M T :=
    weightedParameter_formAdjoint χ (R T) bform (fun x => hB (β₀ T x))
  have hgQ : ((Fintype.card ι : ℚ)*((Fintype.card ι:ℚ)-1))≤2*((N:ℚ)+1) := by
    rcases quadraticRootWeight_neg_one K with hplus | hminus
    · let W := formFixedTracelessSubrep U bform hB
      letI : IsIrreducible W.toRepresentation :=
        formFixedTraceless_irreducible_of_moment_three ρ hd bform hsC hsB hB h₃
      have hUp := hBound W (fun T => (mem_formFixedTraceless bform _).mpr
        ⟨(traceFree (M T)).property,by
          have ht := hAdj T
          rw [show χ (-1)=1 from hplus,one_smul] at ht
          change formAdjoint bform (M T-(Matrix.trace (M T)/(Fintype.card ι:ℂ)) • 1)=_
          rw [map_sub,map_smul,formAdjoint_one,ht]; rfl⟩)
      have hD : (finrank ℂ W.toSubmodule : ℚ) =
          (Fintype.card ι : ℚ)*((Fintype.card ι : ℚ)+(s : ℚ))/2-1 := by
        apply Rat.cast_injective (α := ℂ)
        push_cast
        exact finrank_formFixedTraceless bform hs₂ hsB
      have hUp' : (finrank ℂ W.toSubmodule : ℚ)≤N := by exact_mod_cast hUp
      rcases hs with rfl | rfl <;> norm_num at hD <;>
        nlinarith [show (0:ℚ)≤Fintype.card ι by positivity]
    · let W := formAntiFixedSubrep U bform hB
      letI : IsIrreducible W.toRepresentation :=
        formAntiFixed_irreducible_of_moment_three ρ hd bform hsC hsB hB h₃
      have hUp := hBound W (fun T => (mem_formAntiFixed _ _).mpr (by
        have ht := hAdj T
        rw [show χ (-1)= -1 from hminus,neg_one_smul] at ht
        have htr := formAdjoint_trace bform (M T)
        rw [ht,Matrix.trace_neg] at htr
        have hz : Matrix.trace (M T)=0 := by linear_combination -htr/2
        have he : (traceFree (M T)).val=M T := by simp [traceFree,hz]
        rw [he,ht]))
      have hD : (finrank ℂ W.toSubmodule : ℚ) =
          (Fintype.card ι : ℚ)*((Fintype.card ι : ℚ)-(s : ℚ))/2 := by
        apply Rat.cast_injective (α := ℂ)
        push_cast
        exact finrank_formAntiFixed bform hs₂ hsB
      have hUp' : (finrank ℂ W.toSubmodule : ℚ)≤N := by exact_mod_cast hUp
      rcases hs with rfl | rfl <;> norm_num at hD <;>
        nlinarith [show (0:ℚ)≤Fintype.card ι by positivity]
  exact odd_unitary_moment_three_dimension_contradiction hq hm hdeg
    (by push_cast; exact hN) (by exact_mod_cast hgQ)

/-- At field order at least five the ordinary and both form moments
exclude the higher odd unitary socle in arbitrary represented degree. -/
theorem no_odd_psu_higher_socle_of_fourth_moment_arbitrary_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3≤Fintype.card ι) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 2 ≤ m) (hp₂ : p≠2) (hq : 5≤p^f)
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f)
    (hMoment : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ B : Mat ι, B≠0 ∧ (∀ g, (ρ g).val*B*(ρ g).val.transpose=B) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) : False := by
  apply no_odd_psu_higher_socle_of_fourth_moment_arbitrary_degree_cases ρ hρ hd A hm hp₂ _ hK
    (hMoment.imp id (fun h => ⟨hq,h⟩))
  intro hh
  have hbad := congrArg Prod.snd hh
  change p^f=3 at hbad
  omega

/-- The ordinary moment excludes the remaining order-three unitary
socles in arbitrary represented degree at the projective-order cutoff. -/
theorem no_odd_psu_higher_socle_of_moment_two_of_degree_ge_102
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 102≤Fintype.card ι)
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n p f : ℕ} (hn : 4≤n) (hp₂ : p≠2) (hK : LieModel A.simpleSubgroup .PSU n p f) : False := by
  by_cases hexc : (n,p^f)=(4,3)
  · have hn4 : n=4 := congrArg Prod.fst hexc
    have hq3 : p^f=3 := congrArg Prod.snd hexc
    have hMlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by
      rw [hM]
      norm_num
    exact no_psu_four_three_of_degree_ge_102 ρ hd hMlt A hq3
      (by simpa only [hn4] using hK)
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
    exact no_odd_psu_higher_socle_of_fourth_moment_arbitrary_degree_cases ρ hρ (by omega) A
      (by omega) hp₂ hexc hK (Or.inl hM)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
