import AdditiveDichotomyRebuild.CommutatorRefinementSchedule
import AdditiveDichotomyRebuild.NativeWordCoordinateComputationPrecision

/-! Accuracy bounds for the numerical recursion. The parent precision
pays for the square root and the guard bits of the factor exponential. -/
namespace AdditiveDichotomyRebuild.NativeCompilerAccuracy
open FixedMatrixLogPrecision (δ)
open NativeWordCoordinateComputation (delta_mono delta_nonneg)
open CommutatorRefinementSchedule
noncomputable section

theorem delta_pos (s : ℕ) : 0 < δ s := by unfold δ; positivity

theorem delta_add (s j : ℕ) : δ (s+j) = δ s * δ j := by
  unfold δ
  rw [pow_add, one_div_mul_one_div]

theorem delta_succ (s : ℕ) : δ (s+1) = δ s / 2 := by
  rw [delta_add]
  norm_num [δ, div_eq_mul_inv]

theorem exists_delta_le (e : ℝ) (he : 0 < e) : ∃ s : ℕ, δ s ≤ e := by
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (1/e) (by norm_num : (1 : ℝ) < 2)
  refine ⟨s, ?_⟩
  unfold δ
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^s)).2
  have h := (div_lt_iff₀ he).1 hs
  nlinarith

/-- The starting radius is chosen once from the actual analytic correction
constant and local chart. Its dyadic value controls every level. -/
structure Schedule (D radius : ℝ) where
  start : ℕ
  twice_start_le_radius : 2 * δ start ≤ radius
  gain : (2 * D) * Real.sqrt (2 * δ start) ≤ 1/2

theorem exists_schedule (D radius : ℝ) (hD : 0 ≤ D) (hr : 0 < radius) :
    Nonempty (Schedule D radius) := by
  obtain ⟨ρ,hρ,_,hsmall⟩ := exists_initial_radius (2*D) (by positivity)
  obtain ⟨s,hs⟩ := exists_delta_le (min (radius/2) (ρ/2))
    (lt_min (half_pos hr) (half_pos hρ))
  have hs1 := hs.trans (min_le_left _ _)
  have hs2 := hs.trans (min_le_right _ _)
  exact ⟨⟨s, by linarith,
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show 2*δ s ≤ ρ by linarith))
      (by positivity)).trans hsmall⟩⟩

def schedule (D radius : ℝ) (hD : 0 ≤ D) (hr : 0 < radius) : Schedule D radius :=
  Classical.choice (exists_schedule D radius hD hr)

theorem twice_error_le_radius {D r : ℝ} (s : Schedule D r) (j : ℕ) :
    2*δ (s.start+j) ≤ r :=
  (mul_le_mul_of_nonneg_left (delta_mono _ _ (by omega)) (by norm_num : (0:ℝ)≤2)).trans
    s.twice_start_le_radius

theorem refinement_error {D r : ℝ} (s : Schedule D r) (hD : 0 ≤ D) (j : ℕ) :
    D * (2 * δ (s.start+j)) * Real.sqrt (2 * δ (s.start+j)) ≤ δ (s.start+(j+1)) := by
  have hp : 0 ≤ (2:ℝ)*δ (s.start+j) := mul_nonneg (by norm_num) (delta_pos _).le
  have hm : (2:ℝ)*δ (s.start+j) ≤ 2*δ s.start :=
    mul_le_mul_of_nonneg_left (delta_mono _ _ (by omega)) (by norm_num)
  have he := correction_gain (C := 2*D) (by positivity) hp hm s.gain
  rw [← Nat.add_assoc, delta_succ]
  nlinarith

theorem error_at_depth (start k : ℕ) : δ (start+refinementDepth k) ≤ 1/(k+1:ℝ) := by
  apply (delta_mono _ _ (show refinementDepth k ≤ start+refinementDepth k by omega)).trans
  simpa only [δ,dyadicError] using
    dyadicError_at_depth (ρ := 1) (by norm_num) (by norm_num) k

theorem refinementDepth_le (k : ℕ) : refinementDepth k ≤ k := by
  unfold refinementDepth
  apply Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ)) |>.2
  exact Nat.succ_le_of_lt Nat.lt_two_pow_self

theorem scale_delta {K : ℝ} {c b a : ℕ} (hK : K ≤ (2:ℝ)^c) (hab : b+c ≤ a) :
    K * δ a ≤ δ b := by
  have hpa : (2:ℝ)^(b+c) ≤ 2^a := pow_le_pow_right₀ (by norm_num) hab
  unfold δ
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<2^a) (by positivity : (0:ℝ)<2^b)).2
  have hm := mul_le_mul_of_nonneg_right hK (show (0:ℝ)≤2^b by positivity)
  rw [pow_add] at hpa
  nlinarith

/-- Parent precision gives the child coefficient accuracy after applying
the residual log and the fixed coordinate norm bound. -/
theorem parent_coefficient_error {K : ℝ} {c g q : ℕ} (hK : K ≤ (2:ℝ)^c)
    (hq : 2*g+4+c ≤ q) : K * δ (16*q) ≤ δ (2*(4*q+g)+4) := by
  exact scale_delta hK (by omega)

end
end AdditiveDichotomyRebuild.NativeCompilerAccuracy
