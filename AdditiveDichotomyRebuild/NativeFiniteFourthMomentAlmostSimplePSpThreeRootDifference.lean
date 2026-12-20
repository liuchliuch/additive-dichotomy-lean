import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRootBound

/-! The non-scalar prime-three long-root difference works independently
of divisibility of the represented degree by three. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {a : ℕ}
variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- Difference of the actual actions of an order-three root and its inverse. -/
def threeRootDifference (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G)
    (v : LongRootSpace a F) : Mat ι :=
  (ρ (β (spTransvection v 1))).val - (ρ (β (spTransvection v (-1)))).val

private theorem square_eq_one_of_card_three [Fintype F] (hF : Fintype.card F = 3)
    {t : F} (ht : t ≠ 0) : t ^ 2 = 1 := by
  simpa only [hF, show 3 - 1 = 2 by decide] using FiniteField.pow_card_sub_one_eq_one t ht

theorem threeRootDifference_smul [Fintype F] (hF : Fintype.card F = 3)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G) (v : LongRootSpace a F)
    {t : F} (ht : t ≠ 0) :
    threeRootDifference ρ β (t • v) = threeRootDifference ρ β v := by
  have he := square_eq_one_of_card_three hF ht
  unfold threeRootDifference
  simp only [CFSG.RankThree.PartOne.CTP.spTransvection_smul, ← pow_two, he, one_mul, one_pow]

theorem threeRootDifference_conjugates_parameter
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G) (g : G)
    (v w : LongRootSpace a F) (c : F)
    (h : ∀ t : F, g * β (spTransvection v t) * g⁻¹ = β (spTransvection w (c*t))) :
    conjugationRepresentation (matrixUnitHom ρ) g (threeRootDifference ρ β v) =
      (ρ (β (spTransvection w (c*1)))).val -
        (ρ (β (spTransvection w (c*(-1))))).val := by
  let u := matrixUnitHom ρ
  have hterm (t : F) : conjugationRepresentation u g (ρ (β (spTransvection v t))).val =
      (ρ (β (spTransvection w (c*t)))).val := by
    change (u g : Mat ι) * (u (β (spTransvection v t)) : Mat ι) * (↑(u g)⁻¹ : Mat ι) = _
    rw [← Units.val_mul, ← Units.val_mul, ← map_inv, ← map_mul, ← map_mul, h]
    rfl
  unfold threeRootDifference
  change conjugationRepresentation u g _ = _
  simp only [map_sub, hterm]

/-- If the actual represented root is projectively nontrivial, its
order-three difference has nonzero trace-free part. -/
theorem threeRootDifference_not_scalar [Nonempty ι] [CharP F 3]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (β : StatedSp a F →* G) (v : LongRootSpace a F)
    (hv : β (spTransvection v 1) ∉ Subgroup.center G) :
    ∀ z : ℂ, threeRootDifference ρ β v ≠ z • 1 := by
  intro z hz
  let b := β (spTransvection v 1)
  let u := matrixUnitHom ρ
  let U := u b
  let R : Mat ι := U
  have hu3 : U^3 = 1 := by
    change u (β (spTransvection v 1))^3 = _
    rw [← map_pow, ← map_pow, longRoot_pow_prime, map_one, map_one]
  have hUinv : U⁻¹ = U^2 := by
    calc
      U⁻¹ = U⁻¹ * U^3 := by rw [hu3, mul_one]
      _ = U^2 := by
        rw [show U^3 = U*U^2 from pow_succ' _ _, ← mul_assoc, inv_mul_cancel, one_mul]
  have hr3 : R^3 = 1 := by
    have h := congrArg (fun X : MatUnit ι => (X : Mat ι)) hu3
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h
  have hdiff : R-R^2 = z • (1 : Mat ι) := by
    unfold threeRootDifference at hz
    rw [← spTransvection_inv, map_inv β, map_inv ρ] at hz
    change R - (↑U⁻¹ : Mat ι) = _ at hz
    rwa [hUinv, Units.val_pow_eq_pow_val] at hz
  have hmul : R^2 - 1 = z • R := by
    have he := congrArg (fun M : Mat ι => R*M) hdiff
    rw [mul_sub, ← pow_two, ← pow_succ', hr3, Matrix.mul_smul, Matrix.mul_one] at he
    exact he
  have he : (1-z) • R = (1+z) • (1 : Mat ι) := by
    rw [sub_smul, add_smul, one_smul, one_smul, ← hmul]
    calc
      R - (R^2-1) = 1 + (R-R^2) := by abel
      _ = _ := by rw [hdiff]
  have h0 : (1-z) ≠ 0 := by
    intro h
    rw [h, zero_smul] at he
    have he' := (smul_eq_zero.mp he.symm).resolve_right (one_ne_zero : (1 : Mat ι) ≠ 0)
    have hn : (2 : ℂ) = 0 := by linear_combination he' + h
    norm_num at hn
  have hs : R = ((1-z)⁻¹*(1+z)) • (1 : Mat ι) := by
    have hh := congrArg ((1-z)⁻¹ • ·) he
    simpa only [smul_smul, inv_mul_cancel₀ h0, one_smul] using hh
  apply hv
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply hρ
  apply Subtype.ext
  rw [map_mul, map_mul]
  change (ρ g).val*R = R*(ρ g).val
  rw [hs, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
