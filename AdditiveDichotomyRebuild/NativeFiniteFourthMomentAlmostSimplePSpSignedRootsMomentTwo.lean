import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSignedRoots

/-! A trace-free quartic root operator in the actual conjugation space. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.RankThree.PartOne.KCSpFull
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives
open scoped Matrix
noncomputable section
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- An order-five matrix with scalar difference from its inverse is scalar. -/
private theorem scalar_of_fifth_power_eq_one_of_diff_scalar
    (U : MatUnit ι) (hU : U ^ 5 = 1) {z : ℂ}
    (hz : (U : Mat ι) - (↑U⁻¹ : Mat ι) = z • 1) :
    ∃ w : ℂ, (U : Mat ι) = w • 1 := by
  let R := (U : Mat ι)
  have hR : R ^ 5 = 1 := by
    have h := congrArg (fun X : MatUnit ι => (X : Mat ι)) hU
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h
  have hr2 : R ^ 2 = z • R + (1 : Mat ι) := by
    have h := congrArg (fun M : Mat ι => M * R) hz
    change (R - (↑U⁻¹ : Mat ι)) * R = (z • (1 : Mat ι)) * R at h
    rw [sub_mul, ← pow_two, show (↑U⁻¹ : Mat ι) * R = 1 from U.inv_val,
      Matrix.smul_mul, Matrix.one_mul] at h
    exact sub_eq_iff_eq_add.mp h
  have hstep (a b : ℂ) :
      (a • R + b • (1 : Mat ι)) * R = (a * z + b) • R + a • 1 := by
    rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_two, hr2,
      smul_add, smul_smul]
    module
  have hr2' : R ^ 2 = z • R + (1 : ℂ) • (1 : Mat ι) := by
    simpa only [one_smul] using hr2
  have hr3 : R ^ 3 = (z*z + 1) • R + z • 1 := by
    rw [show R ^ 3 = R ^ 2 * R from pow_succ R 2, hr2', hstep]
  have hr4 : R ^ 4 = ((z*z + 1)*z + z) • R + (z*z+1) • 1 := by
    rw [show R ^ 4 = R ^ 3 * R from pow_succ R 3, hr3, hstep]
  have hr5 : (z^4+3*z^2+1) • R + (z^3+2*z) • (1 : Mat ι) = 1 := by
    have hA : ((z*z+1)*z+z)*z+(z*z+1)=z^4+3*z^2+1 := by ring
    have hB : (z*z+1)*z+z=z^3+2*z := by ring
    rwa [show R ^ 5 = R ^ 4 * R from pow_succ R 4, hr4, hstep, hA, hB] at hR
  have hA : z^4+3*z^2+1 ≠ 0 := by
    intro h
    rw [h, zero_smul, zero_add] at hr5
    have h1 : (z^3+2*z-1) • (1 : Mat ι) = 0 := by
      rw [sub_smul, one_smul, hr5, sub_self]
    have hB : z^3+2*z = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right one_ne_zero)
    have hC : (z^3+2*z)^2+1=(z^2+1)*(z^4+3*z^2+1) := by ring
    rw [hB,h,mul_zero] at hC
    norm_num at hC
  have he : (z^4+3*z^2+1) • R = (1 - (z^3+2*z)) • (1 : Mat ι) := by
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq hr5
  refine ⟨(z^4+3*z^2+1)⁻¹ * (1-(z^3+2*z)), ?_⟩
  have hh := congrArg ((z^4+3*z^2+1)⁻¹ • ·) he
  simpa only [smul_smul, inv_mul_cancel₀ hA, one_smul] using hh

variable {F : Type} [Field F] [Fintype F] [CharP F 5] {a : ℕ}
variable {G : Type*} [Group G]

/-- The quartic combination has nonzero traceless part whenever the
represented root is nontrivial in the actual projective group. -/
theorem signedRoot_not_scalar
    (e : ZMod 5 ≃+* F) (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (β : StatedSp a F →* G) (v : LongRootSpace a F)
    (hv : β (spTransvection v 1) ∉ Subgroup.center G) :
    ∀ z : ℂ, signedRoot e ρ β v ≠ z • 1 := by
  intro z hz
  let b := β (spTransvection v 1)
  let u := matrixUnitHom ρ
  let U := u b
  have hU : U ^ 5 = 1 := by
    change u (β (spTransvection v 1)) ^ 5 = _
    rw [← map_pow, ← map_pow, longRoot_pow_prime, map_one, map_one]
  have hr := signedRoot_difference_of_scalar e ρ β v hz
  rw [← spTransvection_inv, map_inv β, map_inv ρ] at hr
  change (U : Mat ι) - (↑U⁻¹ : Mat ι) = _ at hr
  obtain ⟨w,hw⟩ := scalar_of_fifth_power_eq_one_of_diff_scalar U hU hr
  apply hv
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply hρ
  apply Subtype.ext
  rw [map_mul, map_mul]
  change (ρ g).val * (U : Mat ι) = (U : Mat ι) * (ρ g).val
  rw [hw, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
