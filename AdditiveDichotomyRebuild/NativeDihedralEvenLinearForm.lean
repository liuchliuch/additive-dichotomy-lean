import AdditiveDichotomyRebuild.NativeDihedralBinaryLinearForm
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSLEvenLowDyadic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSLOddHigherOrbit
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryDyadicOrder

/-! Exact primitive periods in both normalized original dihedral
degrees. For the minus degree only the four-element field can survive
the numerical constraints. Its line average excludes this last case. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open CFSG.Blueprint CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open CFSG.LocalAnalysis.ComponentInitial NativePauliTransitiveCore
open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open NativePhysicalV4Sector NativePauliMomentOrbits
open NativeMultiplicityMoments Representation Module
open SourceFormNormalization (SourceData Image image_fourthMoment)
open FiniteMomentCommutant
open scoped BigOperators MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

private theorem primitive_even_linear_socle_period_index {Q : Type} [Group Q] [Finite Q]
    (B : AlmostSimpleData Q) {m f j r : ℕ} (hm : 3 ≤ m) (hf : 1 ≤ f) (hj : 0 < j)
    (hjf : f ≤ j) (hjm : m ≤ j)
    (h : LieModel B.simpleSubgroup .PSL m 2 f)
    (hr : IsPrimitivePrimeDivisor r j) (hrQ : r ∣ Nat.card Q) : ∃ i ∈ Finset.Icc 2 m, j ∣ f*i := by
  let S := B.simpleSubgroup
  let q := (2:ℕ)^f
  let D := Nat.gcd m (q-1)
  let T := ∏ i ∈ Finset.Icc 2 m, (q^i-1)
  obtain ⟨hcard,_,_,_,hout⟩ := linear_model_outer_two_part_bound S m 2 f
    (h.statedClassicalModel_of_ne_zero (by omega))
  have hOut := (index_dvd_card_outer B).trans (hout hm)
  have htwo := hr.ne_two hj
  have hrLarge := primitive_prime_gt_period hj hr
  rw [← S.card_mul_index] at hrQ
  rcases hr.prime.dvd_mul.mp hrQ with hrS | hrI
  · have hDT : D ∣ T := by
      have hDq : D ∣ q-1 := Nat.gcd_dvd_right _ _
      have ho : q-1 ∣ q^2-1 := by
        simpa only [pow_one] using Nat.pow_sub_one_dvd_pow_sub_one q (show 1 ∣ (2:ℕ) by decide)
      exact (hDq.trans ho).trans (Finset.dvd_prod_of_mem (fun i => q^i-1)
        (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩))
    have hcardD : Nat.card S * D = q^(m*(m-1)/2)*T := by
      change Nat.card S = q^(m*(m-1)/2)*T/D at hcard
      rw [hcard,Nat.div_mul_cancel (dvd_mul_of_dvd_right hDT _)]
    have hrA : r ∣ q^(m*(m-1)/2)*T := hcardD ▸ dvd_mul_of_dvd_left hrS D
    have hrT := (hr.prime.dvd_mul.mp hrA).resolve_left fun hb =>
      htwo ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp
        (hr.prime.dvd_of_dvd_pow (hr.prime.dvd_of_dvd_pow hb)))
    obtain ⟨i,hi,hri⟩ := (hr.prime.prime.dvd_finsetProd_iff _).mp hrT
    have he := (hr.dvd_sub_one_iff hj (f*i)).mp (by simpa only [q,pow_mul] using hri)
    exact ⟨i,hi,he⟩
  · have hrO : r ∣ 2*f*D := hrI.trans hOut
    rcases hr.prime.dvd_mul.mp hrO with hrf | hrd
    · have hf' := (hr.prime.dvd_mul.mp hrf).resolve_left fun h2 =>
        htwo ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp h2)
      have hle := Nat.le_of_dvd (by omega : 0 < f) hf'
      omega
    · have hle := Nat.le_of_dvd (by omega : 0 < m) (hrd.trans (Nat.gcd_dvd_left m (q-1)))
      omega

private theorem multiple_eq_of_lt_twice {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hlt : n < 2*m) (hd : m ∣ n) : n = m := by
  obtain ⟨a,ha⟩ := hd
  have ha₁ : a = 1 := by
    by_contra h
    have ha₂ : 2 ≤ a := by
      by_contra! hsmall
      have hz : a = 0 := by omega
      rw [hz,mul_zero] at ha
      omega
    have hh := Nat.mul_le_mul_left m ha₂
    omega
  simp [ha,ha₁]

/-- At the only surviving normalized minus degree, the actual line
radical has a nonscalar average and too small a projective orbit. -/
private theorem no_psl_four_field_of_normalized_minus_degree
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (T : MatUnit ι) (hSym : (T : Mat ι).transpose = T)
    (hPres : ∀ g, (ρ g).val*(T : Mat ι)*(ρ g).val.transpose = (T : Mat ι))
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {k : ℕ} (hk : 3 ≤ k) (hd : 26 ≤ Fintype.card ι)
    (hD : 3*Fintype.card ι = 2^(2*(k+2))-1)
    (hModel : LieModel A.simpleSubgroup .PSL (k+2) 2 2) : False := by
  let d := Fintype.card ι
  obtain ⟨F,_,_,hF,u,b,hb,hn⟩ := psl_even_actual_row_cover ρ hρ A (by omega)
    (by decide : 2 ≤ (2:ℕ)) (by omega) hModel
  let β := (socleLift A).subtype.comp b
  let σ := (MultiplicityBellForms.representation ρ).comp β
  have hNc : Fintype.card F = 4 := Fintype.card_eq_nat_card.trans hF
  have hAvg : slRowAverage σ ≠ 0 := by
    intro h0
    obtain ⟨u,a,hu,hua,ha⟩ := slRow_degree_data (by omega : 1 ≤ k) σ hn
    rw [ha h0,add_zero,hNc,Module.finrank_fintype_fun_eq_card] at hua
    have ht : (4:ℕ)^(k+1)-1 ∣ d := by
      change (4:ℕ)^(k+1)-1 ∣ Fintype.card ι
      rw [← hua]
      exact dvd_mul_right _ _
    have hdc : 3*d = (4:ℕ)^(k+2)-1 := by
      change 3*Fintype.card ι = _
      rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
      exact hD
    rw [show k+2=k+1+1 by omega,pow_succ] at hdc
    have hp : 16 ≤ (4:ℕ)^(k+1) := by
      exact (by decide : 16 ≤ (4:ℕ)^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have he : 3*d-4*((4:ℕ)^(k+1)-1) = 3 := by omega
    have hthree : (4:ℕ)^(k+1)-1 ∣ 3*d-4*((4:ℕ)^(k+1)-1) :=
      Nat.dvd_sub (dvd_mul_of_dvd_right ht 3) (dvd_mul_left _ 4)
    rw [he] at hthree
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < (3:ℕ)) (by omega)) hthree
  have hNonscalar := slRowAverage_not_scalar σ hn hAvg
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) T hPres
  have hSign : (T : Mat ι).transpose = (1:ℂ) • (T : Mat ι) := by simpa using hSym
  let : IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ (by omega) T (Or.inl rfl) hSign hPres hM
  have hmem : (traceFree (slRowAverageMat ρ β)).val ∈ W.toSubmodule := by
    apply (mem_formFixedTraceless T _).mpr
    refine ⟨(traceFree _).property,?_⟩
    let M := slRowAverageMat ρ β
    change formAdjoint T (M-(Matrix.trace M/(d:ℂ)) • 1) =
      M-(Matrix.trace M/(d:ℂ)) • 1
    rw [map_sub,map_smul,formAdjoint_one,show formAdjoint T M = M from
      slRowAverageMat_formAdjoint_fixed ρ β T hPres]
  obtain ⟨N,hN,hUpper⟩ := psl_original_component_bound_of_row_average ρ W A (by omega)
    hModel hF u b hb hNonscalar hmem
  have hN' : (N:ℚ) = d := by
    norm_num at hN
    rw [show (4:ℚ)=2^2 by decide,← pow_mul] at hN
    have hPos : 1 ≤ (2:ℕ)^(2*(k+2)) := Nat.one_le_two_pow
    have hD' : (3:ℚ)*(d:ℚ) = (2:ℚ)^(2*(k+2))-1 := by
      exact_mod_cast hD
    linarith
  have hNnat : N = d := by exact_mod_cast hN'
  have hgcd : Nat.gcd (k+2) (2^2-1) ≤ 3 :=
    Nat.le_of_dvd (by decide : 0 < (2:ℕ)^2-1) (Nat.gcd_dvd_right _ _)
  have hDUpper : finrank ℂ W.toSubmodule ≤ 12*d := by
    rw [hNnat] at hUpper
    exact hUpper.trans (Nat.mul_le_mul_right d (by omega))
  have hDim : (finrank ℂ W.toSubmodule : ℚ) = (d:ℚ)*((d:ℚ)+1)/2-1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact finrank_formFixedTraceless T (by norm_num : (1:ℂ)^2 = 1) hSign
  have hUpperQ : (finrank ℂ W.toSubmodule : ℚ) ≤ 12*(d:ℚ) := by exact_mod_cast hDUpper
  have hdQ : (26:ℚ) ≤ (d:ℚ) := by exact_mod_cast hd
  rw [hDim] at hUpperQ
  have hpos := mul_nonneg (show (0:ℚ) ≤ (d:ℚ)-26 by linarith)
    (show (0:ℚ) ≤ (d:ℚ) by positivity)
  nlinarith

/-- Both normalized symmetric dihedral degrees exclude the remaining
even linear socles at the original widths. -/
theorem no_even_linear_higher_in_normalized_dihedral_sector
    {Γ : Type} [Group Γ] [Fintype Γ] {d w m f : ℕ}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hw : 10 ≤ w) (hd : 26 ≤ d) (hOdd : Odd d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s))) (hm₃ : 3 ≤ m)
    (h : LieModel B.simpleSubgroup .PSL m 2 f) : False := by
  by_cases hf₁ : f = 1
  · subst f
    exact no_binary_linear_in_normalized_dihedral_sector A (by omega) (by omega) hOdd hm
      s hs hSym hD B h
  have hf : 2 ≤ f := by have := h.admissible.2.1; omega
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let ρ := normalizedFormUnitary s
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM']; norm_num
  obtain ⟨T,hTS,hT⟩ := normalized_symmetric_inverse_tensor s hSym hlt
  have hQ : d*(d-1) ∣ 2*Nat.card (Image s ⧸ Subgroup.center (Image s)) := by
    simpa only [Fintype.card_fin] using symmetric_antiFixed_doubled_degree_dvd_twice_projective_order
      ρ (by simpa only [Fintype.card_fin] using (show 3 ≤ d by omega)) T hTS hT hM'
  have hPeriod {e r : ℕ} (he : 2 < e) (hr : IsPrimitivePrimeDivisor r e)
      (hD : r ∣ 3*d ∨ r ∣ 3*(d-1)) : r ∣ Nat.card (Image s ⧸ Subgroup.center (Image s)) := by
    have hr3 : ¬ r ∣ 3 := fun h => hr.2.2 2 (by omega) he (by simpa using h)
    have hmul : r ∣ d*(d-1) := hD.elim
      (fun h => dvd_mul_of_dvd_left ((hr.prime.dvd_mul.mp h).resolve_left hr3) _)
      (fun h => dvd_mul_of_dvd_right ((hr.prime.dvd_mul.mp h).resolve_left hr3) _)
    exact (hr.prime.dvd_mul.mp (hmul.trans hQ)).resolve_left fun he' =>
      hr.ne_two (by omega) ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp he')
  have hMajor : ∃ e, w ≤ e ∧ ∃ r, IsPrimitivePrimeDivisor r e ∧
      r ∣ Nat.card (Image s ⧸ Subgroup.center (Image s)) := by
    rcases hD with hD | hD
    · obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := w) (by omega) (by omega)
      have hPos : 1 ≤ (2:ℕ)^w := Nat.one_le_two_pow
      have he : 3*d = (2:ℕ)^w-1 := by exact_mod_cast hD
      exact ⟨w,le_rfl,r,hr,hPeriod (by omega) hr (Or.inl (by rw [he]; exact hr.dvd))⟩
    · obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*(w-1)) (by omega) (by omega)
      have hP : r ∣ 2^(w-1)+1 := (hr.dvd_add_one_iff (by omega) _).mpr
        ⟨dvd_refl _,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
      have he : 3*d = (2:ℕ)^(w-1)+1 := by exact_mod_cast hD
      exact ⟨2*(w-1),by omega,r,hr,hPeriod (by omega) hr (Or.inl (by rw [he]; exact hP))⟩
  obtain ⟨e,he,r,hr,hrQ⟩ := hMajor
  have hRank := primitive_even_linear_socle_rank B hm₃ (by omega) (by omega) h hr hrQ
  have hExc : ¬ (m=3 ∧ f=2) := by rintro ⟨rfl,rfl⟩; omega
  have hLow := degree_lower_even_linear_row ρ (normalizedFormUnitary_injective s) B hm₃ hf hExc h
  rw [Fintype.card_fin] at hLow
  have hdSmall : d < (2:ℕ)^(w-1)-1 := by
    have hp : 4 ≤ (2:ℕ)^(w-1) := (by decide : 4 ≤ (2:ℕ)^2).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    rcases hD with hD | hD
    · rw [show w = w-1+1 by omega,pow_succ] at hD
      have he' : 3*d+1 = (2:ℕ)^(w-1)*2 := by
        exact_mod_cast (show 3*(d:ℤ)+1 = (2:ℤ)^(w-1)*2 by linarith)
      omega
    · have he' : 3*d = (2:ℕ)^(w-1)+1 := by exact_mod_cast hD
      omega
  have hExp : f*(m-1) ≤ w-2 := by
    by_contra! hn
    have hpow : (2:ℕ)^(w-1) ≤ 2^(f*(m-1)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hfm : f*(m-1)+f = f*m := by
    calc
      f*(m-1)+f = f*((m-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = f*m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hfBound : f ≤ f*(m-1) := by
    simpa only [mul_one] using Nat.mul_le_mul_left f (show 1 ≤ m-1 by omega)
  have hmBound : m ≤ w-2 := by
    have hmul := Nat.mul_le_mul_right (m-1) hf
    omega
  rcases hD with hD | hD
  · have hPos : 1 ≤ (2:ℕ)^w := Nat.one_le_two_pow
    have heq : 3*d = (2:ℕ)^w-1 := by exact_mod_cast hD
    obtain ⟨p,hp⟩ := exists_isPrimitivePrimeDivisor (k := w) (by omega) (by omega)
    have hpQ := hPeriod (by omega) hp (Or.inl (by rw [heq]; exact hp.dvd))
    obtain ⟨i,hi,hwfi⟩ := primitive_even_linear_socle_period_index B hm₃ (by omega)
      (by omega : 0 < w) (by omega) (by omega) h hp hpQ
    have hiEq : i = m := by
      have hiM := (Finset.mem_Icc.mp hi).2
      by_contra hn
      have hlo := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < f)
        (by have := (Finset.mem_Icc.mp hi).1; omega)) hwfi
      have hhi := Nat.mul_le_mul_left f (show i ≤ m-1 by omega)
      omega
    rw [hiEq] at hwfi
    have hEq : f*m = w := multiple_eq_of_lt_twice (by omega) (Nat.mul_pos (by omega) (by omega))
      (by omega) hwfi
    obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := w-2) (by omega) (by omega)
    have hPred : 3*(d-1) = 4*(2^(w-2)-1) := by
      rw [show w=w-2+1+1 by omega,pow_succ,pow_succ] at heq
      have hpw := Nat.one_le_two_pow (n := w-2)
      omega
    have hqQ := hPeriod (by omega) hq (Or.inr (by rw [hPred]; exact dvd_mul_of_dvd_right hq.dvd _))
    obtain ⟨j,hj,hwfj⟩ := primitive_even_linear_socle_period_index B hm₃ (by omega)
      (by omega : 0 < w-2) (by omega) (by omega) h hq hqQ
    have hfJ : f*j = w-2 := multiple_eq_of_lt_twice (by omega)
      (Nat.mul_pos (by omega) (by have := (Finset.mem_Icc.mp hj).1; omega))
      (by have := Nat.mul_le_mul_left f (Finset.mem_Icc.mp hj).2; omega) hwfj
    have hTwo := Nat.dvd_sub (hEq ▸ dvd_mul_right f m) (hfJ ▸ dvd_mul_right f j)
    rw [show w-(w-2)=2 by omega] at hTwo
    have hfEq : f = 2 := ((Nat.dvd_prime Nat.prime_two).mp hTwo).resolve_left (by omega)
    subst f
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = k+2 := ⟨m-2,by omega⟩
    apply no_psl_four_field_of_normalized_minus_degree ρ (normalizedFormUnitary_injective s)
      T hTS hT hM' B (k := k) (by omega) (by simpa only [Fintype.card_fin] using hd) _ h
    rw [Fintype.card_fin,hEq]
    have hPos : 1 ≤ (2:ℕ)^w := Nat.one_le_two_pow
    exact_mod_cast hD
  · obtain ⟨p,hp⟩ := exists_isPrimitivePrimeDivisor (k := 2*(w-1)) (by omega) (by omega)
    have hp' : p ∣ 2^(w-1)+1 := (hp.dvd_add_one_iff (by omega) _).mpr
      ⟨dvd_refl _,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    have heq : 3*d = (2:ℕ)^(w-1)+1 := by exact_mod_cast hD
    have hBig := primitive_even_linear_socle_rank B hm₃ (by omega) (by omega) h hp
      (hPeriod (by omega) hp (Or.inl (by rw [heq]; exact hp')))
    omega

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
