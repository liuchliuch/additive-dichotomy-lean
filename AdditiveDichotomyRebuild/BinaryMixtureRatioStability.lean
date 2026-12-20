import AdditiveDichotomyRebuild.FiniteProductPrecision
import AdditiveDichotomyRebuild.MixtureEstimator

/-! Weighted stability of the bounded complex mixture ratio. No lower
bound on either the exact or approximate mixture mass is required. -/
namespace AdditiveDichotomyRebuild.BinaryMixtureRatio
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1000000

def mass (a b : ℂ) : ℝ := (‖a‖^2+‖b‖^2)/2
def numerator (a b ω : ℂ) : ℂ := star b*ω*a
def ratio (a b ω : ℂ) : ℂ := numerator a b ω / (mass a b : ℂ)

theorem mass_nonneg (a b : ℂ) : 0 ≤ mass a b := by unfold mass; positivity

theorem mass_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : mass a b ≤ 1 := by
  unfold mass
  nlinarith [norm_nonneg a,norm_nonneg b]

theorem coordinates_zero {a b : ℂ} (h : mass a b = 0) : a = 0 ∧ b = 0 := by
  unfold mass at h
  constructor <;> apply norm_eq_zero.mp <;>
    nlinarith [sq_nonneg ‖a‖,sq_nonneg ‖b‖,norm_nonneg a,norm_nonneg b]

theorem mass_mul_ratio (a b ω : ℂ) : (mass a b : ℂ)*ratio a b ω = numerator a b ω := by
  by_cases h : mass a b = 0
  · obtain ⟨rfl,rfl⟩ := coordinates_zero h
    simp [mass,numerator,ratio]
  · have hc : (mass a b : ℂ) ≠ 0 := by exact_mod_cast h
    simp only [ratio,mul_div_cancel₀ _ hc]

theorem numerator_norm_le_mass (a b ω : ℂ) (hω : ‖ω‖ ≤ 1) :
    ‖numerator a b ω‖ ≤ mass a b := by
  have hh : ‖b‖*‖ω‖*‖a‖ ≤ ‖b‖*‖a‖ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hω (norm_nonneg b)) (norm_nonneg a)
  simp only [numerator,norm_mul,norm_star]
  unfold mass
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem ratio_norm_le_one (a b ω : ℂ) (hω : ‖ω‖ ≤ 1) : ‖ratio a b ω‖ ≤ 1 := by
  by_cases h : mass a b = 0
  · simp [ratio,h]
  · have hp : 0 < mass a b := lt_of_le_of_ne (mass_nonneg a b) (Ne.symm h)
    rw [ratio,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact (div_le_one hp).mpr (numerator_norm_le_mass a b ω hω)

theorem squared_norm_stability {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |‖x‖^2-‖y‖^2| ≤ 2*‖x-y‖ := by
  rw [show ‖x‖^2-‖y‖^2 = (‖x‖-‖y‖)*(‖x‖+‖y‖) by ring,
    abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
  have hh := mul_le_mul (abs_norm_sub_norm_le x y) (show ‖x‖+‖y‖ ≤ 2 by linarith)
    (add_nonneg (norm_nonneg x) (norm_nonneg y)) (norm_nonneg (x-y))
  linarith

theorem mass_stability {a b a' b' : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (ha' : ‖a'‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) :
    |mass a b-mass a' b'| ≤ ‖a-a'‖+‖b-b'‖ := by
  have hx := squared_norm_stability ha ha'
  have hy := squared_norm_stability hb hb'
  have hs := abs_add_le (‖a‖^2-‖a'‖^2) (‖b‖^2-‖b'‖^2)
  have he : mass a b-mass a' b' = ((‖a‖^2-‖a'‖^2)+(‖b‖^2-‖b'‖^2))/2 := by
    unfold mass
    ring
  rw [he,abs_div]
  norm_num
  linarith

theorem numerator_stability {a b ω a' b' ω' : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hω : ‖ω‖ ≤ 1)
    (ha' : ‖a'‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) (hω' : ‖ω'‖ ≤ 1) :
    ‖numerator a b ω-numerator a' b' ω'‖ ≤ ‖a-a'‖+‖b-b'‖+‖ω-ω'‖ := by
  let x : Fin 3 → ℂ := ![star b,ω,a]
  let y : Fin 3 → ℂ := ![star b',ω',a']
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ‖x i‖ ≤ 1 := by
    intro i hi
    fin_cases i
    · simpa [x] using hb
    · simpa [x] using hω
    · simpa [x] using ha
  have hy : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ‖y i‖ ≤ 1 := by
    intro i hi
    fin_cases i
    · simpa [y] using hb'
    · simpa [y] using hω'
    · simpa [y] using ha'
  have hp := FiniteProductPrecision.bounded_product_error Finset.univ x y hx hy
  simpa only [x,y,Fin.prod_univ_succ,Fin.sum_univ_succ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Fin.prod_univ_zero,Fin.sum_univ_zero,mul_one,add_zero,
    ← star_sub,norm_star,numerator,mul_assoc,add_comm,add_left_comm,add_assoc] using hp

/-- Multiplication by the true sampling mass cancels the dangerous small
denominator. The estimate remains valid when either mass is exactly zero. -/
theorem weighted_stability {a b ω a' b' ω' : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hω : ‖ω‖ ≤ 1)
    (ha' : ‖a'‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) (hω' : ‖ω'‖ ≤ 1) :
    mass a b*‖ratio a' b' ω'-ratio a b ω‖ ≤
      2*‖a'-a‖+2*‖b'-b‖+‖ω'-ω‖ := by
  have hid : (mass a b : ℂ)*(ratio a' b' ω'-ratio a b ω) =
      ((mass a b-mass a' b' : ℝ) : ℂ)*ratio a' b' ω' +
        (numerator a' b' ω'-numerator a b ω) := by
    calc
      _ = ((mass a b-mass a' b' : ℝ) : ℂ)*ratio a' b' ω' +
          ((mass a' b' : ℂ)*ratio a' b' ω'-(mass a b : ℂ)*ratio a b ω) := by
        push_cast
        ring
      _ = _ := by rw [mass_mul_ratio,mass_mul_ratio]
  have hm := mass_stability ha hb ha' hb'
  have hn := numerator_stability ha' hb' hω' ha hb hω
  have hr := ratio_norm_le_one a' b' ω' hω'
  calc
    _ = ‖(mass a b : ℂ)*(ratio a' b' ω'-ratio a b ω)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg a b)]
    _ ≤ |mass a b-mass a' b'| * ‖ratio a' b' ω'‖ + ‖numerator a' b' ω'-numerator a b ω‖ := by
      rw [hid]
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs] using norm_add_le
        (((mass a b-mass a' b' : ℝ):ℂ)*ratio a' b' ω') (numerator a' b' ω'-numerator a b ω)
    _ ≤ |mass a b-mass a' b'| + ‖numerator a' b' ω'-numerator a b ω‖ := by
      nlinarith [abs_nonneg (mass a b-mass a' b')]
    _ ≤ _ := by rw [norm_sub_rev a a',norm_sub_rev b b'] at hm; linarith

end
end AdditiveDichotomyRebuild.BinaryMixtureRatio
