import AdditiveDichotomyRebuild.NativeDihedralPSUForm
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSp4
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFiveMomentTwo
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpThreeMomentThree

/-! Symplectic simple socle restrictions for the actual odd dihedral
sector degrees. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple
open NativeMultiplicityMoments CFSG.Blueprint SourceFormNormalization

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem no_symmetric_five_weil_dihedral_degree {w a d : ℕ}
    (hw : 6 ≤ w) (hEven : Even w) (ha : 1 ≤ a)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (hP : 2*(d:ℤ) = (5:ℤ)^a+1) : False := by
  rcases hD with hD | hD
  · have hz : (2:ℤ)^(w+1) = 3*5^a+5 := by
      rw [pow_succ]
      linear_combination 3*hP-2*hD
    have hn : (2:ℕ)^(w+1) = 3*5^a+5 := by exact_mod_cast hz
    have h5 : 5 ∣ (2:ℕ)^(w+1) := hn ▸ Nat.dvd_add
      (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega : a ≠ 0)) 3) (dvd_refl 5)
    exact (by decide : ¬ 5 ∣ 2) ((by decide : (5:ℕ).Prime).dvd_of_dvd_pow h5)
  · have hz : (2:ℤ)^w = 3*5^a+1 := by
      conv_lhs => rw [show w = (w-1)+1 by omega, pow_succ]
      linear_combination 3*hP-2*hD
    have hn : (2:ℕ)^w = 3*5^a+1 := by exact_mod_cast hz
    obtain ⟨k,hk⟩ := hEven
    have hwk : w = 2*k := by omega
    let t := (2:ℕ)^k
    have ht : 8 ≤ t := by
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k by omega)
    have hsq : t^2 = 3*5^a+1 := by
      change ((2:ℕ)^k)^2 = _
      rw [← pow_mul,mul_comm k 2,← hwk,hn]
    have hfac : (t-1)*(t+1) = 3*5^a := by
      have hstep : (t-1)*(t+1) = t^2-1 := by
        have h1 : 1 ≤ t := by omega
        have h2 : 1 ≤ t^2 := Nat.one_le_pow _ _ h1
        zify [h1,h2]
        ring
      rw [hstep,hsq,Nat.add_sub_cancel]
    have hone : ¬ 5 ∣ t-1 ∨ ¬ 5 ∣ t+1 := by
      by_contra! h
      have hd := Nat.dvd_sub h.2 h.1
      rw [show t+1-(t-1) = 2 by omega] at hd
      exact (by decide : ¬ 5 ∣ 2) hd
    have htdiv {z : ℕ} (hz5 : ¬ 5 ∣ z) (hz : z ∣ 3*5^a) : z ∣ 3 := by
      have hc := ((by decide : (5:ℕ).Prime).coprime_iff_not_dvd.mpr hz5).symm.pow_right a
      exact hc.dvd_of_dvd_mul_right hz
    rcases hone with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 3)
        (htdiv h (hfac ▸ dvd_mul_right (t-1) (t+1)))
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3)
        (htdiv h (hfac ▸ dvd_mul_left (t+1) (t-1)))
      omega

theorem no_psp_four_of_large_degree {G ι : Type}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4) (hd : 2^14 ≤ Fintype.card ι)
    (B : AlmostSimpleData (G ⧸ Subgroup.center G)) {p : ℕ}
    (hp : p = 3 ∨ p = 5) (h : LieModel B.simpleSubgroup .PSp 2 p 1) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let Q := G ⧸ Subgroup.center G
  have hcard : Nat.card Q ≤ 18720000 := by
    rcases psp_four_small_projective_order_divisor B (MulEquiv.refl _) hp h with h | h
    · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    · exact Nat.le_of_dvd (by decide) h
  have hb := degree_pow_four_le_moment_mul_projective_order ρ hm
  have hc : (Nat.card Q : ℝ) ≤ 18720000 := by exact_mod_cast hcard
  have hpow : (16384:ℝ)^4 ≤ (Fintype.card ι : ℝ)^4 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) _
  have hup : FiniteMoment.fourthMoment (fun g => (ρ g).val) * (Nat.card Q : ℝ) ≤
      4 * 18720000 :=
    (mul_le_mul_of_nonneg_right hm.le (by positivity)).trans
      (mul_le_mul_of_nonneg_left hc (by positivity))
  have hz := hpow.trans (hb.trans hup)
  norm_num at hz

variable {Γ : Type*} [Group Γ] [Fintype Γ] {d : ℕ}

/-- The only surviving small-field symplectic ordinary dihedral socle
has the prime-three exact degree. -/
theorem ordinary_dihedral_psp_small_field_degree
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 2^14 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    {a p : ℕ} (hp : p = 3 ∨ p = 5) (h : LieModel B.simpleSubgroup .PSp a p 1) :
    p = 3 ∧ 3 ≤ a ∧
      (2*(d:ℤ) = (3:ℤ)^a+1 ∨ 2*(d:ℤ) = (3:ℤ)^a-1) := by
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  have ha2 : 2 ≤ a := h.admissible.2.2.1
  by_cases ha : 3 ≤ a
  · have hd2 : 2 ≤ Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
    rcases hp with rfl | rfl
    · have he := psp_three_moment_two_exact_degree ρ Subtype.val_injective hd2 hM B
        (MulEquiv.refl _) ha h
      exact ⟨rfl,ha,by simpa only [Fintype.card_fin] using he⟩
    · exact (no_psp_five_socle_of_moment_two ρ Subtype.val_injective hd2 hM B
        (MulEquiv.refl _) ha h).elim
  · have ha' : a = 2 := by omega
    subst a
    exact (no_psp_four_of_large_degree ρ (by rw [hM]; norm_num)
      (by simpa only [Fintype.card_fin] using hd) B hp h).elim

/-- At the actual symmetric dihedral degrees, neither of the two
small-field symplectic socles occurs in the normalized image. -/
theorem no_psp_small_fields_in_dihedral_normalized_form
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hSym : FiniteMoment.IsSymmetricForm s.form)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (hd : 2^14 ≤ d) {w : ℕ} (hw : 6 ≤ w) (hEven : Even w)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (B : AlmostSimpleData (Image s ⧸ Subgroup.center (Image s)))
    {a p : ℕ} (hp : p = 3 ∨ p = 5) (h : LieModel B.simpleSubgroup .PSp a p 1) : False := by
  let : Nonempty (Fin d) := index_nonempty s
  let ρ := normalizedFormUnitary s
  have he := image_fourthMoment s
  rw [hs] at he
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := he.trans hm
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hM]; norm_num
  have ha2 : 2 ≤ a := h.admissible.2.2.1
  by_cases ha : 3 ≤ a
  · obtain ⟨T,hTS,hpres⟩ := normalized_symmetric_inverse_tensor s hSym hlt
    have hd3 : 3 ≤ Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
    rcases hp with rfl | rfl
    · exact no_psp_three_socle_of_moment_three ρ (normalizedFormUnitary_injective s) hd3
        T T.ne_zero hpres hM B (MulEquiv.refl _) ha h
    · have hdeg := psp_five_moment_three_degree_of_form ρ (normalizedFormUnitary_injective s)
        hd3 T T.ne_zero hpres (s := 1) (Or.inl rfl)
        (by simpa only [Int.cast_one,one_smul] using hTS) hM B (MulEquiv.refl _) ha h
      exact no_symmetric_five_weil_dihedral_degree (a := a) (d := d) hw hEven (by omega) hD
        (by simpa only [Fintype.card_fin] using hdeg)
  · have ha' : a = 2 := by omega
    subst a
    exact no_psp_four_of_large_degree ρ hlt (by simpa only [Fintype.card_fin] using hd) B hp h

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
