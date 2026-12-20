import Mathlib

/-!
# Uniform precision for bounded coordinate products

Radial clipping keeps approximate coordinates in the closed unit disk.
The resulting finite-product error bounds control both the numerator
and the denominator of the mixture ratio. These estimates concern
precision requirements independently of algebraic arithmetic costs.
-/

namespace AdditiveDichotomyRebuild.FiniteProductPrecision

open scoped BigOperators

noncomputable section

def radialClamp (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then z else (‖z‖)⁻¹ • z

theorem radialClamp_norm_le_one (z : ℂ) : ‖radialClamp z‖ ≤ 1 := by
  by_cases hz : ‖z‖ ≤ 1
  · simp [radialClamp, hz]
  · have hp : 0 < ‖z‖ := lt_trans zero_lt_one (lt_of_not_ge hz)
    simp [radialClamp, hz, inv_mul_cancel₀ hp.ne']

theorem radialClamp_error (z w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖radialClamp z - w‖ ≤ 2 * ‖z - w‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · simp only [radialClamp, ite_eq_left hz]
    linarith [norm_nonneg (z - w)]
  · have hp : 0 < ‖z‖ := lt_trans zero_lt_one (lt_of_not_ge hz)
    have hi : (‖z‖)⁻¹ ≤ 1 := by
      simpa using one_div_le_one_div_of_le zero_lt_one (le_of_not_ge hz)
    have hstep : ‖radialClamp z - z‖ = ‖z‖ - 1 := by
      change ‖(if ‖z‖ ≤ 1 then z else (‖z‖)⁻¹ • z) - z‖ = _
      rw [ite_eq_right hz]
      calc
        ‖(‖z‖)⁻¹ • z - z‖ = ‖((‖z‖)⁻¹ - 1) • z‖ := by rw [sub_smul, one_smul]
        _ = |(‖z‖)⁻¹ - 1| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖z‖ - 1 := by
          rw [abs_of_nonpos (sub_nonpos.mpr hi)]
          field_simp
          ring
    have hn : ‖z‖ - 1 ≤ ‖z - w‖ := by
      have h := norm_sub_norm_le z w
      linarith
    calc
      ‖radialClamp z - w‖ = ‖(radialClamp z - z) + (z - w)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖radialClamp z - z‖ + ‖z - w‖ := norm_add_le _ _
      _ ≤ 2 * ‖z - w‖ := by rw [hstep]; linarith

theorem norm_product_le_one {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  calc
    _ ≤ ∏ i ∈ s, ‖f i‖ := Finset.norm_prod_le _ _
    _ ≤ 1 := Finset.prod_le_one₀ (fun i _ => norm_nonneg _) hf

theorem bounded_mul_error (a b c d : ℂ) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  calc
    _ = ‖(a - c) * b + c * (b - d)‖ := by congr 1; ring
    _ ≤ ‖(a - c) * b‖ + ‖c * (b - d)‖ := norm_add_le _ _
    _ = ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖a - c‖ * 1 + 1 * ‖b - d‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    _ = _ := by ring

theorem bounded_product_error {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact (bounded_mul_error _ _ _ _
      (norm_product_le_one s f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (hg a (Finset.mem_insert_self _ _))).trans
      (add_le_add le_rfl (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi))))

theorem clamped_product_error {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) {τ : ℝ}
    (hfg : ∀ i ∈ s, ‖g i - f i‖ ≤ τ) :
    ‖(∏ i ∈ s, radialClamp (g i)) - ∏ i ∈ s, f i‖ ≤ 2 * s.card * τ := by
  calc
    _ ≤ ∑ i ∈ s, ‖radialClamp (g i) - f i‖ :=
      bounded_product_error s _ f (fun i _ => radialClamp_norm_le_one _) hf
    _ ≤ ∑ _i ∈ s, 2 * τ := Finset.sum_le_sum (fun i hi =>
      (radialClamp_error (g i) (f i) (hf i hi)).trans
        (mul_le_mul_of_nonneg_left (hfg i hi) (by norm_num)))
    _ = _ := by simp; ring

theorem squared_norm_error (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ 2 * ‖z - w‖ := by
  calc
    _ = |‖z‖ - ‖w‖| * (‖z‖ + ‖w‖) := by
      rw [← abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w)), ← abs_mul]
      congr 1
      ring
    _ ≤ ‖z - w‖ * 2 := mul_le_mul (abs_norm_sub_norm_le z w)
      (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

def productNumerator (a b phase : ℂ) : ℂ := star b * phase * a

def productMixtureMass (a b : ℂ) : ℝ := (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2

theorem product_numerator_error (a b phase a' b' phase' : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hp : ‖phase‖ ≤ 1)
    (ha' : ‖a'‖ ≤ 1) (hp' : ‖phase'‖ ≤ 1) :
    ‖productNumerator a' b' phase' - productNumerator a b phase‖ ≤
      ‖a' - a‖ + ‖b' - b‖ + ‖phase' - phase‖ := by
  have hbp : ‖star b * phase‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg b, norm_nonneg phase]
  have h := bounded_mul_error (star b') phase' (star b) phase hp' (by simpa using hb)
  rw [← star_sub, norm_star] at h
  exact (bounded_mul_error (star b' * phase') a' (star b * phase) a ha' hbp).trans
    (by linarith)

theorem product_mixture_mass_error (a b a' b' : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) :
    |productMixtureMass a' b' - productMixtureMass a b| ≤ ‖a' - a‖ + ‖b' - b‖ := by
  unfold productMixtureMass
  calc
    _ = |(‖a'‖ ^ 2 - ‖a‖ ^ 2) + (‖b'‖ ^ 2 - ‖b‖ ^ 2)| / 2 := by
      rw [show (‖a'‖ ^ 2 + ‖b'‖ ^ 2) / 2 - (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 =
        ((‖a'‖ ^ 2 - ‖a‖ ^ 2) + (‖b'‖ ^ 2 - ‖b‖ ^ 2)) / 2 by ring, abs_div]
      norm_num
    _ ≤ (|‖a'‖ ^ 2 - ‖a‖ ^ 2| + |‖b'‖ ^ 2 - ‖b‖ ^ 2|) / 2 :=
      div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ ≤ (2 * ‖a' - a‖ + 2 * ‖b' - b‖) / 2 :=
      div_le_div_of_nonneg_right
        (add_le_add (squared_norm_error a' a ha' ha) (squared_norm_error b' b hb' hb))
        (by norm_num)
    _ = _ := by ring

end
end AdditiveDichotomyRebuild.FiniteProductPrecision
