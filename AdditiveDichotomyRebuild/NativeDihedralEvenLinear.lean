import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSLEvenLowDyadic
import AdditiveDichotomyRebuild.NativeDihedralBinaryLinear

/-! The actual ordinary dihedral sector degrees force a primitive
period large enough to contradict the full even-field PSL row bound. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open NativeResidualAlmostSimple

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

/-- The row bound excludes arbitrary nonbinary even-field linear degree
at least three when the original moment-two degree plus one supplies a
primitive period at least fourteen. -/
theorem no_even_linear_higher_of_moment_two_degree_add_one
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {m f s : ℕ}
    (hm₃ : 3 ≤ m) (hf : 2 ≤ f) (hs : 7 ≤ s) (hd₂ : 2 ≤ Fintype.card ι)
    (hd : Fintype.card ι ≤ 2^(s+2))
    (hp : 2^s+1 ∣ 3*(Fintype.card ι+1)) (hM : LieModel A.simpleSubgroup .PSL m 2 f) : False := by
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*s) (by omega) (by omega)
  have hplus : r ∣ 2^s+1 := (hr.dvd_add_one_iff (by omega) s).mpr
    ⟨dvd_refl _,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  have hr3 : ¬ r ∣ 3 := fun h =>
    hr.2.2 2 (by omega) (by omega) (by simpa using h)
  have hrd := (hr.prime.dvd_mul.mp (hplus.trans hp)).resolve_left hr3
  let d := Fintype.card ι
  have heq : d^2-1 = (d-1)*(d+1) := by
    have h₁ : 1 ≤ d := by omega
    have h₂ : 1 ≤ d^2 := Nat.one_le_pow _ _ h₁
    zify [h₁,h₂]
    ring
  have hX : r ∣ d^2-1 := by rw [heq]; exact dvd_mul_of_dvd_right hrd _
  have hRank := primitive_even_linear_socle_rank A hm₃ (by omega) (by omega : 0 < 2*s)
    hM hr (hX.trans (degree_sq_sub_one_dvd_projective_order ρ hd₂ hm))
  have hExc : ¬ (m = 3 ∧ f = 2) := by
    rintro ⟨rfl,rfl⟩
    omega
  have hlo := degree_lower_even_linear_row ρ hρ A hm₃ hf hExc hM
  have hExp : f*(m-1) ≤ s+2 := by
    by_contra! hn
    have hD : 2^(s+2+1) ≤ (2:ℕ)^(f*(m-1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hD
    have hP := Nat.one_lt_two_pow (by omega : s+2 ≠ 0)
    omega
  have h₁ : f*(m-1)+f = f*m := by
    simpa only [Nat.mul_add,Nat.mul_one] using
      congrArg (f*·) (show m-1+1=m by omega)
  have h₂ : f*(m-2)+f = f*(m-1) := by
    simpa only [Nat.mul_add,Nat.mul_one] using
      congrArg (f*·) (show m-2+1=m-1 by omega)
  have h₃ : f ≤ f*(m-2) := by
    simpa only [mul_one] using Nat.mul_le_mul_left f (show 1 ≤ m-2 by omega)
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple CFSG.Blueprint

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- All remaining even-characteristic linear groups are excluded on
either full ordinary dihedral sector. -/
theorem no_even_linear_higher_in_ordinary_dihedral_sector
    {Γ : Type} [Group Γ] [Fintype Γ] {d w m f : ℕ}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hw : 10 ≤ w) (hd : 2 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    (hm₃ : 3 ≤ m) (h : LieModel B.simpleSubgroup .PSL m 2 f) : False := by
  by_cases hf : f = 1
  · subst f
    exact no_binary_linear_in_ordinary_dihedral_sector A (by omega) hd hm hD B h
  have hF := h.admissible.2.1
  let : Fintype A.range := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let ρ := A.range.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : A.range => g.val.val)).symm.trans hm
  have hExclude {s : ℕ} (hs : 7 ≤ s) (hBound : d ≤ 2^(s+2)) (hPlus : 2^s+1 ∣ 3*(d+1)) :
      False := by
    apply no_even_linear_higher_of_moment_two_degree_add_one
      (m:=m) (f:=f) (s:=s) ρ Subtype.val_injective hM B
      hm₃ (by omega) hs
    · simpa only [Fintype.card_fin] using hd
    · simpa only [Fintype.card_fin] using hBound
    · simpa only [Fintype.card_fin] using hPlus
    · exact h
  rcases hD with hD | hD
  · let s := w-1
    have hs : 7 ≤ s := by omega
    have hws : w = s+1 := by omega
    rw [hws,pow_succ] at hD
    have hEq : 3*((d:ℤ)+1) = 2*(2^s+1) := by linarith
    have hEqN : 3*(d+1) = 2*(2^s+1) := by exact_mod_cast hEq
    have hD₀ : 3*d+1 = 2^s*2 := by
      have he : 3*(d:ℤ)+1 = 2^s*2 := by linarith
      exact_mod_cast he
    have hsmall : d ≤ 2^s+2^s := by omega
    have hb : 2^s+2^s ≤ (2:ℕ)^(s+2) := by rw [pow_succ,pow_succ]; omega
    exact hExclude hs (hsmall.trans hb) (hEqN ▸ dvd_mul_left _ _)
  · let s := w-3
    have hs : 7 ≤ s := by omega
    have hws : w-1 = s+2 := by omega
    rw [hws,pow_succ,pow_succ] at hD
    have hEq : 3*((d:ℤ)+1) = 4*(2^s+1) := by linarith
    have hEqN : 3*(d+1) = 4*(2^s+1) := by exact_mod_cast hEq
    have hD₀ : 3*d = 2^s*2*2+1 := by exact_mod_cast hD
    have hb : d ≤ (2:ℕ)^(s+2) := by rw [pow_succ,pow_succ]; omega
    exact hExclude hs hb (hEqN ▸ dvd_mul_left _ _)

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
