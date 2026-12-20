import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalExclusion
import AdditiveDichotomyRebuild.NativeDihedralBinaryLinearForm

/-! Both literal ordinary D3 degrees produce a primitive binary prime
that contradicts the actual even orthogonal point-radical degree. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open NativeResidualAlmostSimple NativeFiniteFourthMomentAlmostSimple
open NativeExtraspecialOperatorBasis NativeMultiplicityMoments
open SourceFormNormalization (SourceData Image image_fourthMoment)
open CFSG.Blueprint CFSG.Timmesfeld CFSG.Timmesfeld.Bang

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A D3-sized faithful complex action with a primitive period at least
twice its width minus six cannot have an even orthogonal socle. -/
theorem no_even_orthogonal_socle_of_dihedral_width_period
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (B : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f w k r : ℕ} {split : Bool}
    (hw : 12 ≤ w) (hd : 3*Fintype.card ι ≤ 2^w) (hk : 2*(w-3) ≤ k)
    (hr : IsPrimitivePrimeDivisor r k) (hrP : r ∣ Nat.card (G ⧸ Subgroup.center G))
    (hModel : LieModel B.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    False := by
  have ⟨hf,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact hModel.admissible.2
  have hcap := primitive_period_le_even_orthogonal_capacity B (by omega) hModel hr hrP
  have hcap' : evenOrthogonalPeriodCapacity split a f ≤ f*a := by
    cases split
    · exact le_rfl
    · exact Nat.mul_le_mul_left f (Nat.sub_le _ _)
  have hwcap : w ≤ f*a+3 := by omega
  have hOff : split = true → a = 4 → f ≠ 1 := by
    intro _ hae hfe
    rw [hae,hfe] at hwcap
    omega
  have hlo := degree_lower_even_orthogonal_of_actual_socle ρ hρ B hOff hModel
  rw [← pow_mul] at hlo
  have hPowW : (2 : ℕ)^w ≤ 2^(f*a+3) := Nat.pow_le_pow_right (by decide) hwcap
  by_cases hF : f = 1
  · subst f
    norm_num at hlo hPowW hwcap
    have hLt : a+3 < 2*a-4 := by omega
    have hUpper : Fintype.card ι ≤ (2:ℕ)^(a+3) := (by omega : Fintype.card ι ≤ 2^w).trans hPowW
    have hBad : (2:ℕ)^(a+3) < 2^(2*a-4) :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mpr hLt
    exact (not_lt_of_ge (hlo.trans hUpper)) hBad
  · have hCoef : 3 ≤ (2:ℕ)^f-1 := by
      have h : (2:ℕ)^2 ≤ 2^f := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hExp : f*a ≤ f*(2*a-4) := Nat.mul_le_mul_left f (by omega)
    have hLow : 3*2^(f*a) ≤ Fintype.card ι :=
      (Nat.mul_le_mul hCoef (Nat.pow_le_pow_right (by decide) hExp)).trans hlo
    have hHigh : 3*Fintype.card ι ≤ 8*2^(f*a) := (hd.trans hPowW).trans_eq (by
      norm_num [pow_add,Nat.mul_comm])
    have hPos : 0 < (2:ℕ)^(f*a) := by positivity
    omega

/-- Both literal original ordinary D3 sectors exclude all even-field
split and nonsplit orthogonal models. -/
theorem no_even_orthogonal_in_ordinary_dihedral_sector
    {Γ : Type} [Group Γ] [Fintype Γ] {d w a f : ℕ} {split : Bool}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hw : 12 ≤ w) (hd : 2 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    (hModel : LieModel B.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    False := by
  letI : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  have hdQ : d^2-1 ∣ Nat.card (A.range ⧸ Subgroup.center A.range) := by
    simpa only [Fintype.card_fin] using degree_sq_sub_one_dvd_projective_order ρ
      (by simpa only [Fintype.card_fin] using hd) hM
  have hEq : d^2-1 = (d-1)*(d+1) := by
    have h1 : 1 ≤ d := by omega
    have h2 : 1 ≤ d^2 := Nat.one_le_pow _ _ h1
    zify [h1,h2]
    ring
  have hDvd₀ : d+1 ∣ d^2-1 := by rw [hEq]; exact dvd_mul_left _ _
  have hDvd := hDvd₀.trans hdQ
  have hBound : 3*d ≤ (2:ℕ)^w := by
    rcases hD with hD | hD
    · exact_mod_cast (show 3*(d:ℤ) ≤ (2:ℤ)^w by omega)
    · have hws : w = (w-1)+1 := by omega
      have hp : 1 ≤ (2:ℤ)^(w-1) := one_le_pow₀ (by decide : 1 ≤ (2:ℤ))
      rw [hws,pow_succ]
      exact_mod_cast (show 3*(d:ℤ) ≤ (2:ℤ)^(w-1)*2 by omega)
  have hChoices : ∃ s, w-3 ≤ s ∧ 2^s+1 ∣ 3*(d+1) := by
    rcases hD with hD | hD
    · let s := w-1
      have hws : w = s+1 := by omega
      rw [hws,pow_succ] at hD
      have he : 3*((d:ℤ)+1) = 2*(2^s+1) := by omega
      have hN : 3*(d+1) = 2*(2^s+1) := by exact_mod_cast he
      exact ⟨s,by omega,hN ▸ dvd_mul_left _ _⟩
    · let s := w-3
      have hws : w-1 = s+2 := by omega
      rw [hws,pow_succ,pow_succ] at hD
      have he : 3*((d:ℤ)+1) = 4*(2^s+1) := by omega
      have hN : 3*(d+1) = 4*(2^s+1) := by exact_mod_cast he
      exact ⟨s,le_rfl,hN ▸ dvd_mul_left _ _⟩
  obtain ⟨s,hs,hPlus⟩ := hChoices
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*s) (by omega) (by omega)
  have hR : r ∣ (2:ℕ)^s+1 := (hr.dvd_add_one_iff (by omega) s).mpr
    ⟨dvd_refl _,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  have h3 : ¬ r ∣ 3 := fun hv => hr.2.2 2 (by omega) (by omega) (by simpa using hv)
  have hrP := ((hr.prime.dvd_mul.mp (hR.trans hPlus)).resolve_left h3).trans hDvd
  exact no_even_orthogonal_socle_of_dihedral_width_period ρ Subtype.val_injective B hw
    (by simpa only [Fintype.card_fin] using hBound) (by omega) hr hrP hModel

/-- For the literal D3 degree coming from the plus sign, the symmetric
form branch supplies the same long primitive period through its exterior
square constituent. -/
theorem no_even_orthogonal_in_normalized_dihedral_plus_degree
    {Γ : Type} [Group Γ] [Fintype Γ] {d w a f : ℕ} {split : Bool}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hw : 12 ≤ w) (hd : 3 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (hD : 3*d = (2:ℕ)^(w-1)+1)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s)))
    (hModel : LieModel B.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    False := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let ρ := normalizedFormUnitary s
  have hm₀ := image_fourthMoment s
  rw [hs] at hm₀
  have hm₃ : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hm₀.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hm₃]; norm_num
  obtain ⟨T,hTS,hT⟩ := normalized_symmetric_inverse_tensor s hSym hlt
  have hDQ : d*(d-1) ∣ 2*Nat.card (Image s ⧸ Subgroup.center (Image s)) := by
    simpa only [Fintype.card_fin] using symmetric_antiFixed_doubled_degree_dvd_twice_projective_order ρ
      (by simpa only [Fintype.card_fin] using hd) T hTS hT hm₃
  let k := w-1
  have hk : 10 ≤ k := by dsimp [k]; omega
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*k) (by omega) (by omega)
  have hR : r ∣ (2:ℕ)^k+1 := (hr.dvd_add_one_iff (by omega) k).mpr
    ⟨dvd_refl _,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  have hr₃ : ¬ r ∣ 3 := fun hv => hr.2.2 2 (by omega) (by omega) (by simpa using hv)
  have hr₂ : ¬ r ∣ 2 := fun hv => hr.ne_two (by omega)
    ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_two).mp hv)
  have hRD : r ∣ d := (hr.prime.dvd_mul.mp (hD.symm ▸ hR)).resolve_left hr₃
  have hrQ := (hr.prime.dvd_mul.mp ((dvd_mul_of_dvd_left hRD _).trans hDQ)).resolve_left hr₂
  have hwk : w = k+1 := by dsimp [k]; omega
  have hBound : 3*d ≤ 2^w := by
    rw [hD,hwk,pow_succ]
    have hp : 1 ≤ (2:ℕ)^k := Nat.one_le_two_pow
    change 2^k+1 ≤ 2^k*2
    omega
  exact no_even_orthogonal_socle_of_dihedral_width_period ρ (normalizedFormUnitary_injective s)
    B hw (by simpa only [Fintype.card_fin] using hBound) (by dsimp [k]; omega) hr hrQ hModel

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
