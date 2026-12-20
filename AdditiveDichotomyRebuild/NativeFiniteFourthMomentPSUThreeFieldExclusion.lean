import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeFieldActualRootAverage
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeFieldInvolution
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeFieldProjectionCoefficients
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeFieldInvolutionObstruction
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUFormInvolutionDifference
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUQuadraticRootMoment

/-! The two geometric traces at an actual involution rule out the remaining
field-three higher-rank unitary case at arbitrary degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeResidualAlmostSimple NativeCoprimeCentralRootLift
open NativeClassTwoOperatorSystemRepresentatives NativePauliMomentOrbits
open NativeExtraspecialOperatorBasis CFSG.Blueprint
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits
open CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open Representation Matrix Module
open scoped Classical Matrix Pointwise BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

theorem no_psu_field_three_of_actual_moment_three_arbitrary_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3≤Fintype.card ι) (B : Mat ι) (hB₀ : B≠0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 3 ≤ m) (hp₂ : p≠2) (hq : p^f=3)
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f) : False := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hp := hK.admissible.1
  have hf := hK.admissible.2.1
  have hp₃ : p=3 := by
    have hpp : p≤p^f := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hf
    have := hp.two_le
    omega
  subst p
  have hf₁ : f=1 := by
    by_contra he
    have hpow : 3^2≤3^f := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  subst f
  obtain ⟨⟨B',rfl⟩,-⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB₀ hB hM
  obtain ⟨hsB,hDegree⟩ := actual_psu_field_three_moment_three_arbitrary_degree
    ρ hρ hd B' B'.ne_zero hB hM A hm (by decide) (by decide) hK
  let n := m+2
  let a : ℂ := 3^m
  let e : ℂ := (-1)^n
  let z := e*a
  let d := (Fintype.card ι : ℂ)
  let aℤ : ℤ := 3^m
  let eℤ : ℤ := (-1)^n
  have haℤ : 27≤aℤ := by
    change (27:ℤ) ≤ (3:ℤ)^m
    exact_mod_cast ((by decide : (27:ℕ)≤3^3).trans (Nat.pow_le_pow_right (by decide) hm))
  have heℤ₂ : eℤ^2=1 := by dsimp [eℤ]; rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have heℤ : eℤ=1 ∨ eℤ= -1 := mul_self_eq_one_iff.mp (by simpa only [pow_two] using heℤ₂)
  have hDegreeℤ : 4*(Fintype.card ι:ℤ)=9*aℤ-eℤ := by
    simpa [n,aℤ,eℤ,pow_add,mul_comm] using hDegree
  have hdEq : 4*d=9*a-e := by
    dsimp only [d,a,e]
    dsimp only [aℤ,eℤ] at hDegreeℤ
    exact_mod_cast hDegreeℤ
  have he₂ : e^2=1 := by
    dsimp only [e]
    dsimp only [eℤ] at heℤ₂
    exact_mod_cast heℤ₂
  have he : e=1 ∨ e= -1 := mul_self_eq_one_iff.mp (by simpa only [pow_two] using he₂)
  have hz : z≠0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hz₂ : z^2=a^2 := by dsimp only [z]; rw [mul_pow,he₂,one_mul]
  have hs : -e=1 ∨ -e= -1 := by rcases he with he | he <;> simp [he]
  have hs₂ : (-e)^2=1 := by simpa using he₂
  have hnd : ¬ (3^1)^m ∣ Fintype.card ι := by
    intro hh
    have hh' : aℤ∣(Fintype.card ι:ℤ) := by
      change (3:ℤ)^m ∣ (Fintype.card ι:ℤ)
      exact_mod_cast (by simpa only [pow_one] using hh : 3^m∣Fintype.card ι)
    have he' : aℤ∣eℤ := by
      have ht := dvd_sub (dvd_mul_left aℤ 9) (hh'.mul_left 4)
      simpa only [show 9*aℤ-4*(Fintype.card ι:ℤ)=eℤ by linarith] using ht
    have hn : aℤ∣1 := by rcases heℤ with ht | ht <;> simpa [ht] using he'
    have hbad := Int.emod_eq_zero_of_dvd hn
    rw [Int.emod_eq_of_lt (by norm_num) (by omega : (1:ℤ)<aℤ)] at hbad
    omega
  let r := n/2
  let ε := n%2
  have hdim : m+2=2*r+ε := by dsimp [r,ε,n]; omega
  have hr : 2≤r := by dsimp [r,n]; omega
  have hε : ε≤1 := by dsimp [ε,n]; omega
  have hn : 5≤2*r+ε := by omega
  obtain ⟨-,F,hField,hFin,hF,⟨j⟩⟩ := hK.statedClassicalModel_of_ne_zero (by omega)
  let : Field F := hField
  letI : Finite F := hFin
  letI : Fintype F := Fintype.ofFinite _
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : CharP F 3 := charP_of_card_eq_prime_pow (f := 2)
    (by rw [← Nat.card_eq_fintype_card,hF]; norm_num)
  let h : UnitaryFieldData 3 1 F := ⟨Nat.prime_three,by decide,by rw [hF]; norm_num⟩
  obtain ⟨u,L,ℓ,hbase,hℓ⟩ := exists_projective_unitary_center_line_with_lift hF h hdim (by omega)
  obtain ⟨b,hbs,hb⟩ := exists_actual_unitary_cover hF A j (by decide) (by decide)
    (by omega) (fun hEq => by have := congrArg Prod.fst hEq; omega)
  have hc := actual_unitary_cover_kernel_coprime hF A j (by decide) b hbs hb
  let I := hypIsotropicLines h r ε
  letI : Fintype I := Fintype.ofFinite _
  letI : Nonempty I := ⟨L⟩
  obtain ⟨M,v,hv₀,hv,hvS,ζ,α,t,PNeg,hζ,hpair,ht,hconj,hinner,horbit,hTransport,hPNegPNeg,hPNegt,hPNeg,hTraceNeg⟩ :=
    actual_psu_field_three_negative_projection h ρ hρ hd B' hB hs hsB hM A (j.trans u) hc hr hε hn L
  let η := (linePerm h (by omega : 1≤r) hε).comp α
  let t₀ (x : I) := (t x).val
  change (∀ g x, g*t₀ x*g⁻¹=t₀ (η g x) ∨ g*t₀ x*g⁻¹=(t₀ (η g x))⁻¹) at hconj
  have ht₀ : t L≠1 := by
    intro he
    apply hypProjectiveUnitaryRoot_ne_one h (hv₀ L) (hv L) ζ hζ
    rw [← (ht L).2,he,map_one,map_one]
  have htL : (j.trans u) (socleLiftProjection A (t L))∈lineRootElements h L := by
    rw [(ht L).2,← range_hypProjectiveUnitaryRoot h (hv₀ L) (hv L) (hvS L)]
    exact ⟨ζ,rfl⟩
  have havg := field_three_original_root_average_not_scalar hF h ρ hρ A j u b hb hc L hbase
    (t L) (ht L).1 ht₀ htL (by omega) hnd
  obtain ⟨PPos,hPPosPPos,hPPosJ,hPPost,hPPos,hTracePos⟩ :=
    actual_order_three_positive_projection_with_trace ρ hd B' hs hsB hB hM η t₀ hconj L havg
  let O : Matrix I I ℂ := polarIncidence h
  let J := rankThreeAllOnes I
  let N := (Fintype.card I : ℂ)
  let k := N-3*a^2
  let S : Matrix I I ℂ := signedPolarIncidence h v
  let nG := 2*r+ε
  have hndim : nG=n := hdim.symm
  have hAexp : nG-2=m := by dsimp [nG]; omega
  have heexp : (-1:ℂ)^(nG-2)=e := by
    dsimp only [e]
    rw [hAexp,show n=m+2 from rfl,pow_add]
    norm_num
  obtain ⟨hN,hOJ,hJO,hOO,hO,hNO⟩ :=
    polarIncidence_field_three (r := r) (ε := ε) h hr (by decide)
  change 8*N=27*((3:ℂ)^(nG-2))^2+6*(-1)^nG*3^(nG-2)-1 at hN
  change O*J=(N-3*((3:ℂ)^(nG-2))^2) • J at hOJ
  change J*O=(N-3*((3:ℂ)^(nG-2))^2) • J at hJO
  change O*O=(((3:ℂ)^(nG-2))^2/3) • 1+(2*(-1)^nG*3^(nG-2)/3) • O+
    ((3^(nG-2)-(-1)^nG)*(3^(nG-2)/3+(-1)^nG)/8) • J at hOO
  have hN' : (8:ℂ)*N=27*a^2+6*z-1 := by
    rw [hAexp,hndim] at hN
    rw [show 6*z=6*e*a by simp [z,mul_assoc]]
    exact hN
  have hOJ' : O*J=k • J := by rw [hAexp] at hOJ; exact hOJ
  have hJO' : J*O=k • J := by rw [hAexp] at hJO; exact hJO
  have hOO' : O*O=(z^2/3) • 1+(2*z/3) • O+((a-e)*(a/3+e)/8) • J := by
    rw [hAexp,hndim] at hOO
    rw [hz₂,show 2*z=2*e*a by simp [z,mul_assoc]]
    exact hOO
  have hCov (g : hypSU h r ε) (x y : I) : PPos (g • x) (g • y)=PPos x y := by
    obtain ⟨w,hw⟩ := horbit g
    change (∀ T : I, η w T=g • T) at hw
    calc
      PPos (g • x) (g • y) = PPos (η w x) (η w y) :=
        congrArg₂ PPos (hw x).symm (hw y).symm
      _ = PPos x y := hPPos w x y
  obtain ⟨c₁,c₂,c₃,hCoeffPos⟩ := field_three_polar_invariant_matrix h hr PPos hCov hO hNO
  have hN₀ : N≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdPos : 4*(d-e)=9*a-5*e := by linear_combination hdEq
  have hdNeg : 4*(d+e)=9*a+3*e := by linear_combination hdEq
  have hdprodPos : 16*(d*(d-e))=(9*a-e)*(9*a-5*e) := by
    rw [show (16:ℂ)*(d*(d-e))=(4*d)*(4*(d-e)) by ring,hdEq,hdPos]
  have hdprodNeg : 16*(d*(d+e))=(9*a-e)*(9*a+3*e) := by
    rw [show (16:ℂ)*(d*(d+e))=(4*d)*(4*(d+e)) by ring,hdEq,hdNeg]
  have hPtPos : PPos.trace=d*(d-e)/2-1 := by simpa only [d, sub_eq_add_neg] using hPPost
  have hPtNeg : PNeg.trace=d*(d+e)/2 := by simpa only [d, sub_neg_eq_add] using hPNegt
  have hTrPos : 4*PPos.trace=3*(N-1)-9*z := by
    dsimp only [z] at hN' ⊢
    linear_combination (32*hPtPos+hdprodPos-3*hN'+5*he₂)/8
  have hTrNeg : 4*PNeg.trace=3*N := by
    dsimp only [z] at hN'
    linear_combination (32*hPtNeg+hdprodNeg-3*hN'-3*he₂)/8
  have hTrNeg₀ : PNeg.trace≠0 := by
    intro ht
    have hzero : (3:ℂ)*N=0 := by rw [← hTrNeg,ht,mul_zero]
    exact (mul_ne_zero (show (3:ℂ)≠0 by norm_num) hN₀) hzero
  obtain ⟨hSS,⟨uNeg,vNeg,hCoeffNeg⟩,-⟩ := unitary_signed_polar_projection_data
    h v hv₀ hvS hr hε hn L M hpair PNeg hPNegPNeg hTrNeg₀ hPNeg
  have hSS' : S*S=(3*z^2) • 1+(2*z) • S := by
    change S*S=(3*((-1:ℂ)^(nG-2)*(3:ℂ)^(nG-2))^2) • 1+
      (2*((-1:ℂ)^(nG-2)*(3:ℂ)^(nG-2))) • S at hSS
    rw [heexp,hAexp] at hSS
    exact hSS
  have hDiagO (x : I) : O x x=1 := by simp [O,polarIncidence,lineOrth_self]
  have hDiagS (x : I) : S x x=0 := by simp [S,signedPolarIncidence,hv x]
  have hOffS : ∃ x y, S x y≠0 := ⟨L,M,by
    simp [S,signedPolarIncidence,hpair,fieldThreeNormSign,UnitaryFieldData.norm]⟩
  let Nℤ := (Fintype.card I : ℤ)
  have hNℤ : (8:ℤ)*Nℤ=27*aℤ^2+6*eℤ*aℤ-1 := by
    dsimp only [Nℤ,aℤ,eℤ]
    dsimp only [N,z,a,e] at hN'
    rw [← mul_assoc] at hN'
    exact_mod_cast hN'
  have hNbig : 9*aℤ<Nℤ-1 := by
    have hh := mul_nonneg (show 0≤aℤ by omega) (show 0≤aℤ-27 by omega)
    rcases heℤ with heq | heq <;> rw [heq] at hNℤ <;> nlinarith
  have hNz₁ : N-1≠9*z := by
    intro heq
    have ht : Nℤ-1=9*(eℤ*aℤ) := by
      dsimp only [Nℤ,aℤ,eℤ]
      dsimp only [N,z,a,e] at heq
      exact_mod_cast heq
    rcases heℤ with heq | heq <;> rw [heq] at ht <;> nlinarith
  have hNz₂ : N-1≠ -9*z := by
    intro heq
    have ht : Nℤ-1=-9*(eℤ*aℤ) := by
      dsimp only [Nℤ,aℤ,eℤ]
      dsimp only [N,z,a,e] at heq
      exact_mod_cast heq
    rcases heℤ with heq | heq <;> rw [heq] at ht <;> nlinarith
  have hNz₃ : 3*(N-1)≠9*z := by
    intro heq
    have ht : 3*(Nℤ-1)=9*(eℤ*aℤ) := by
      dsimp only [Nℤ,aℤ,eℤ]
      dsimp only [N,z,a,e] at heq
      exact_mod_cast heq
    rcases heℤ with heq | heq <;> rw [heq] at ht <;> nlinarith
  have hEPos := field_three_unsigned_projection_coefficients O PPos hz
    (show k=N-3*z^2 by rw [hz₂]) hDiagO hO hNO hOJ' hJO' hOO'
    hCoeffPos hPPosPPos hPPosJ hTrPos hNz₁ hNz₂ hNz₃
  have hENeg := field_three_signed_projection_coefficients S PNeg hz hDiagS hOffS hSS'
    hCoeffNeg hPNegPNeg hTrNeg
  obtain ⟨K,x,hK₂,hmove⟩ := exists_fieldThree_involution_moving_nonorthogonal_line h hr
  let y := ℓ.symm K
  let g := (b y).val
  have hg₂ : g^2=1 := by
    have hy : y^2=1 := by dsimp only [y]; rw [← map_pow,hK₂,map_one]
    have hb₂ : (b y)^2=1 := by rw [← map_pow,hy,map_one]
    exact congrArg (fun w : socleLift A => (w : G)) hb₂
  have hgI : g⁻¹=g := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hg₂)
  have hgA : α g=MulAut.conj (hypProj h r ε K) := by
    rw [hinner (b y)]
    change MulAut.conj (u (j (socleLiftProjection A (b y))))=_
    rw [show j (socleLiftProjection A (b y))=standardProjective hF y from
      DFunLike.congr_fun hb y, hℓ,show ℓ y=K from ℓ.apply_symm_apply K]
  let τ : I ≃ I := MulAction.toPerm K
  let c (x : I) := signedUnitaryPointScale h v hv₀ hvS K (τ x)
  have hη (x : I) : η g⁻¹ x=τ x := by rw [hgI]; exact (hTransport g K hgA x).1
  have hTracePos' : LinearMap.trace ℂ _ ((formFixedTracelessSubrep
      (matrixUnitHom ρ) B' hB).toRepresentation g)=∑ x, PPos (τ x) x := by
    simpa only [hη] using hTracePos g
  let orient (x : I) : ℂ := if g*t₀ x*g⁻¹=t₀ (η g x) then 1 else -1
  have hOrient (x : I) : orient x=signedUnitaryPointScale h v hv₀ hvS K x :=
    (hTransport g K hgA x).2
  have hTraceNeg' : LinearMap.trace ℂ _ ((formAntiFixedSubrep
      (matrixUnitHom ρ) B' hB).toRepresentation g)=∑ x, c x*PNeg (τ x) x := by
    change LinearMap.trace ℂ (formAntiFixed B')
      ((formAntiFixedSubrep (matrixUnitHom ρ) B' hB).toRepresentation g) = _
    have hTraceAtG := hTraceNeg g
    change _ = ∑ x : I, orient (η g⁻¹ x)*PNeg (η g⁻¹ x) x at hTraceAtG
    rw [hTraceAtG]
    apply Finset.sum_congr rfl
    intro x _
    simp only [hη x,hOrient,c]
  have hTrace := form_trace_difference_at_involution (matrixUnitHom ρ) B' hs₂ hsB hB g hg₂
  rw [hTracePos',hTraceNeg'] at hTrace
  have htrace : (∑ x, PPos (τ x) x)-(∑ x, c x*PNeg (τ x) x)+1=(-9*z+1)/4 := by
    dsimp only [z] at ⊢
    linear_combination hTrace-e*hdEq/4+he₂/4
  have hMove₀ : O (τ x) x=0 := by
    change polarIncidence h (K • x) x=0
    rw [polarIncidence_swap h (K • x) x]
    simp [polarIncidence,hmove]
  have hO01 (x : I) : O (τ x) x=0 ∨ O (τ x) x=1 := by
    by_cases hO : LineOrth h (τ x) x <;> simp [O,polarIncidence,hO]
  have hfix (x : I) (hx : τ x=x) : c x=1 := by
    rw [show c x=signedUnitaryPointScale h v hv₀ hvS K (τ x) from rfl,hx]
    exact signedUnitaryPointScale_eq_one_of_involution_fixed h v hv₀ hvS K hK₂ x hx
  have hInv (x : I) : K • (K • x)=x := by
    letI : MulAction (hypSU h r ε) I := SubMulAction.mulAction I
    rw [← mul_smul K K x,← pow_two,hK₂,one_smul]
  have hcS (x : I) : c x*S (τ x) x=1-O (τ x) x := by
    have he := signedUnitaryPointScale_mul_incidence_eq_one_sub_polar_of_involution h v hv₀ hvS K hK₂ (K • x)
    rw [hInv,signedPolarIncidence_swap h v x (K • x),polarIncidence_swap h x (K • x)] at he
    exact he
  let w := 3*(k-z)/N
  apply field_three_involution_trace_obstruction τ O S PPos PNeg c hO01 ⟨x,hMove₀⟩ hfix hcS
    (show k=N-3*z^2 by rw [hz₂]) (div_mul_cancel₀ _ hN₀) _ _ htrace
  · intro x
    rw [hEPos]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,rankThreeAllOnes,w]
    field_simp [hz,hN₀]
    <;> ring
  · intro x
    rw [hENeg]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    field_simp [hz]
    <;> ring

/-- All higher-rank odd unitary socles are excluded above the absolute
projective-order bound for the exceptional rank-four field-three group. -/
theorem no_odd_psu_higher_socle_of_both_moments_of_degree_ge_102
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 102≤Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n p f : ℕ} (hn : 4≤n) (hp₂ : p≠2)
    (hK : LieModel A.simpleSubgroup .PSU n p f)
    (hMoment : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ B : Mat ι, B≠0 ∧ (∀ g, (ρ g).val*B*(ρ g).val.transpose=B) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) : False := by
  rcases hMoment with hM | ⟨B,hB₀,hB,hM⟩
  · exact no_odd_psu_higher_socle_of_moment_two_of_degree_ge_102 ρ hρ hd hM A hn hp₂ hK
  have hp := hK.admissible.1
  have hf := hK.admissible.2.1
  have hpq : p≤p^f := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hf
  by_cases hq : 5≤p^f
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
    exact no_odd_psu_higher_socle_of_fourth_moment_arbitrary_degree ρ hρ (by omega)
      A (by omega) hp₂ hq hK (Or.inr ⟨B,hB₀,hB,hM⟩)
  have hp₃ : p=3 := by
    have hp₀ := hp.two_le
    have h4 : ¬ Nat.Prime 4 := by decide
    by_contra hh
    exact h4 (by simpa only [show p=4 by omega] using hp)
  subst p
  have hq₃ : 3^f=3 := by
    by_contra hh
    have hpow : 3^2≤3^f := Nat.pow_le_pow_right (by decide) (by
      have hbad : f≠1 := fun h => hh (by simp [h])
      omega)
    omega
  by_cases hn₄ : n=4
  · exact no_psu_four_three_of_degree_ge_102 ρ hd (by rw [hM]; norm_num) A hq₃
      (by simpa only [hn₄] using hK)
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
  exact no_psu_field_three_of_actual_moment_three_arbitrary_degree ρ hρ (by omega)
    B hB₀ hB hM A (by omega) (by decide) hq₃ hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
