import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRoot
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormAntiFixed
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSignedIncidence

/-! A quartic-weighted long-root operator belongs to the actual negative
form-adjoint constituent. Its change of representative is quadratic. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation
open scoped Matrix BigOperators
noncomputable section
local instance pspSignedRootsPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

private def quarticTable (t : ZMod 5) : ℂ :=
  if t = 0 then 0 else if t = 1 then 1 else if t = 2 then Complex.I
  else if t = 3 then -Complex.I else -1

private theorem quarticTable_zero : quarticTable 0 = 0 := rfl
private theorem quarticTable_one : quarticTable 1 = 1 := rfl
private theorem quarticTable_two : quarticTable 2 = Complex.I := rfl
private theorem quarticTable_three : quarticTable 3 = -Complex.I := rfl
private theorem quarticTable_four : quarticTable 4 = -1 := rfl
private theorem quarticTable_neg_one : quarticTable (-1) = -1 := rfl

private theorem quarticTable_mul (x y : ZMod 5) :
    quarticTable (x*y) = quarticTable x * quarticTable y := by
  fin_cases x <;> fin_cases y <;>
    simp (disch := decide) only [quarticTable, ite_eq_left, ite_eq_right] <;>
    simp [Complex.I_mul_I] <;> first | rfl | exact (neg_neg _).symm

private theorem ringChar_zmod_five_ne_two : ringChar (ZMod 5) ≠ 2 := by
  rw [ringChar.eq (ZMod 5) 5]
  decide

private theorem quarticTable_sq (x : ZMod 5) :
    quarticTable (x*x) = (quadraticChar (ZMod 5) x : ℂ) := by
  by_cases hx : x = 0
  · subst x
    simp only [mul_zero, quarticTable_zero, quadraticChar_zero, Int.cast_zero]
  · rw [quadraticChar_eq_pow_of_char_ne_two ringChar_zmod_five_ne_two hx]
    fin_cases x
    · exact (hx rfl).elim
    all_goals
      simp (disch := decide) only [quarticTable, ite_eq_left, ite_eq_right, Int.cast_one,
        Int.cast_neg]

variable {F : Type} [Field F]
variable {a : ℕ} {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

def quarticRootChar (e : ZMod 5 ≃+* F) (t : F) : ℂ := quarticTable (e.symm t)

private theorem quarticRootChar_mul (e : ZMod 5 ≃+* F) (t s : F) :
    quarticRootChar e (t*s) = quarticRootChar e t * quarticRootChar e s := by
  simp only [quarticRootChar, map_mul, quarticTable_mul]

theorem quarticRootChar_ne_zero (e : ZMod 5 ≃+* F) {t : F} (ht : t ≠ 0) :
    quarticRootChar e t ≠ 0 := by
  have he : e.symm t ≠ 0 := fun h => ht (e.symm.injective (h.trans (map_zero e.symm).symm))
  dsimp [quarticRootChar, quarticTable]
  rw [ite_eq_right he]
  split_ifs <;> simp [Complex.I_ne_zero]

@[simp] theorem quarticRootChar_one (e : ZMod 5 ≃+* F) : quarticRootChar e 1 = 1 := by
  simpa only [quarticRootChar, map_one] using quarticTable_one

private theorem quarticRootChar_neg (e : ZMod 5 ≃+* F) (t : F) :
    quarticRootChar e (-t) = -quarticRootChar e t := by
  rw [← neg_one_mul, quarticRootChar_mul]
  have h : quarticRootChar e (-1) = -1 := by
    simpa only [quarticRootChar, map_neg, map_one] using quarticTable_neg_one
  rw [h, neg_one_mul]

variable [Fintype F] [DecidableEq F]

private theorem quarticRootChar_square (e : ZMod 5 ≃+* F) (hF : Fintype.card F = 5)
    (hc : ringChar F ≠ 2) (t : F) :
    quarticRootChar e (t*t) = (quadraticChar F t : ℂ) := by
  rw [quarticRootChar, map_mul, quarticTable_sq]
  congr 1
  by_cases h : t = 0
  · simp [h]
  · have he : e.symm t ≠ 0 := fun h0 => h (e.symm.injective (h0.trans (map_zero e.symm).symm))
    have hcard : Fintype.card (ZMod 5) / 2 = 2 := by decide
    rw [quadraticChar_eq_pow_of_char_ne_two ringChar_zmod_five_ne_two he,
      quadraticChar_eq_pow_of_char_ne_two hc h, hcard, hF]
    simp only [show 5 / 2 = 2 by decide, ← map_pow]
    have heq : e.symm (t^2) = 1 ↔ t^2 = 1 := by
      constructor
      · intro hz
        exact e.symm.injective (hz.trans (map_one e.symm).symm)
      · intro hz
        rw [hz, map_one]
    simp only [heq]

/-- Quartic Fourier combination of the represented long-root group. -/
def signedRoot (e : ZMod 5 ≃+* F) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : StatedSp a F →* G) (v : LongRootSpace a F) : Mat ι :=
  ∑ t : F, quarticRootChar e t • (ρ (β (spTransvection v t))).val

omit [DecidableEq F] in
private theorem signedRoot_reindex (e : ZMod 5 ≃+* F) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : StatedSp a F →* G) (v : LongRootSpace a F) {c : F} (hc : c ≠ 0) :
    ∑ t : F, quarticRootChar e t • (ρ (β (spTransvection v (c*t)))).val =
      (quarticRootChar e c)⁻¹ • signedRoot e ρ β v := by
  have h := (Equiv.mulLeft₀ c hc).bijective.sum_comp
    (fun t : F => quarticRootChar e t • (ρ (β (spTransvection v t))).val)
  change ∑ t : F, quarticRootChar e (c*t) • (ρ (β (spTransvection v (c*t)))).val =
    signedRoot e ρ β v at h
  simp_rw [quarticRootChar_mul, ← smul_smul, ← Finset.smul_sum] at h
  rw [← h, smul_smul, inv_mul_cancel₀ (quarticRootChar_ne_zero e hc), one_smul]

theorem signedRoot_smul (e : ZMod 5 ≃+* F) (hF : Fintype.card F = 5) (hc : ringChar F ≠ 2)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G) (v : LongRootSpace a F)
    {k : F} (hk : k ≠ 0) :
    signedRoot e ρ β (k • v) = (quadraticChar F k : ℂ) • signedRoot e ρ β v := by
  conv_lhs => unfold signedRoot
  simp_rw [CFSG.RankThree.PartOne.CTP.spTransvection_smul]
  rw [signedRoot_reindex e ρ β v (mul_ne_zero hk hk), quarticRootChar_square e hF hc]
  rcases quadraticChar_dichotomy hk with h | h <;> simp [h]

omit [DecidableEq F] in
theorem signedRoot_conjugates (e : ZMod 5 ≃+* F) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : StatedSp a F →* G) (g : G) (v w : LongRootSpace a F) {c : F} (hc : c ≠ 0)
    (h : ∀ t : F, g * β (spTransvection v t) * g⁻¹ = β (spTransvection w (c*t))) :
    conjugationRepresentation (matrixUnitHom ρ) g (signedRoot e ρ β v) =
      (quarticRootChar e c)⁻¹ • signedRoot e ρ β w := by
  let u := matrixUnitHom ρ
  have hterm (t : F) : conjugationRepresentation u g (ρ (β (spTransvection v t))).val =
      (ρ (β (spTransvection w (c*t)))).val := by
    change (u g : Mat ι) * (u (β (spTransvection v t)) : Mat ι) * (↑(u g)⁻¹ : Mat ι) = _
    rw [← Units.val_mul, ← Units.val_mul, ← map_inv, ← map_mul, ← map_mul, h]
    rfl
  conv_lhs => unfold signedRoot
  change conjugationRepresentation u g _ = _
  simp only [map_sum, map_smul, hterm]
  exact signedRoot_reindex e ρ β w hc

omit [DecidableEq F] in
theorem signedRoot_formAdjoint_neg (e : ZMod 5 ≃+* F) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : StatedSp a F →* G) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (v : LongRootSpace a F) : formAdjoint B (signedRoot e ρ β v) = -signedRoot e ρ β v := by
  let u := matrixUnitHom ρ
  have hterm (t : F) : formAdjoint B (ρ (β (spTransvection v t))).val =
      (ρ (β (spTransvection v (-t)))).val := by
    change formAdjoint B (u (β (spTransvection v t)) : Mat ι) =
      (u (β (spTransvection v (-t))) : Mat ι)
    rw [formAdjoint_representation u B hB, ← map_inv β, spTransvection_inv]
  have h := (Equiv.neg F).bijective.sum_comp
    (fun t : F => quarticRootChar e t • (ρ (β (spTransvection v t))).val)
  change ∑ t : F, quarticRootChar e (-t) • (ρ (β (spTransvection v (-t)))).val =
    signedRoot e ρ β v at h
  simp only [quarticRootChar_neg, neg_smul, Finset.sum_neg_distrib] at h
  unfold signedRoot
  simp only [map_sum, map_smul, hterm]
  simpa only [neg_neg, signedRoot] using congrArg Neg.neg h

private theorem sum_zmod_five {M : Type*} [AddCommMonoid M] (f : ZMod 5 → M) :
    (∑ x, f x) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  change (∑ x : Fin 5, f x) = _
  simp [Fin.sum_univ_succ, add_assoc]

omit [DecidableEq F] in
theorem signedRoot_as_differences (e : ZMod 5 ≃+* F) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : StatedSp a F →* G) (v : LongRootSpace a F) :
    signedRoot e ρ β v =
      ((ρ (β (spTransvection v 1))).val - (ρ (β (spTransvection v (-1)))).val) +
        Complex.I • ((ρ (β (spTransvection v 2))).val -
          (ρ (β (spTransvection v (-2)))).val) := by
  let R (t : F) := (ρ (β (spTransvection v t))).val
  change signedRoot e ρ β v = R 1 - R (-1) + Complex.I • (R 2 - R (-2))
  unfold signedRoot
  rw [← e.bijective.sum_comp (fun t : F => quarticRootChar e t • R t), sum_zmod_five]
  simp only [quarticRootChar, e.symm_apply_apply]
  have ht3 : e (3 : ZMod 5) = (-2 : F) := by
    rw [← map_ofNat e 2, ← map_neg, show (3 : ZMod 5) = -2 by decide]
  have ht4 : e (4 : ZMod 5) = (-1 : F) := by
    rw [← map_one e, ← map_neg, show (4 : ZMod 5) = -1 by decide]
  simp only [quarticTable_zero, quarticTable_one, quarticTable_two, quarticTable_three,
    quarticTable_four, ht3, ht4, map_one, map_ofNat, zero_smul, zero_add, one_smul,
    neg_smul, sub_eq_add_neg, smul_add, smul_neg]
  abel

omit [DecidableEq F] in
/-- A scalar quartic combination forces the order-five root difference
to be scalar too, by its skew-Hermitian part. -/
theorem signedRoot_difference_of_scalar (e : ZMod 5 ≃+* F)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G)
    (v : LongRootSpace a F) {z : ℂ} (hz : signedRoot e ρ β v = z • 1) :
    (ρ (β (spTransvection v 1))).val - (ρ (β (spTransvection v (-1)))).val =
      ((z - star z)/2) • (1 : Mat ι) := by
  let R (t : F) := (ρ (β (spTransvection v t))).val
  have hR (t : F) : (R t).conjTranspose = R (-t) := by
    change ((ρ (β (spTransvection v t)))⁻¹).val = _
    rw [← map_inv ρ, ← map_inv β, spTransvection_inv]
  change R 1 - R (-1) = _
  have hl := signedRoot_as_differences e ρ β v
  change signedRoot e ρ β v = (R 1 - R (-1)) + Complex.I • (R 2 - R (-2)) at hl
  rw [hl] at hz
  have ht := congrArg Matrix.conjTranspose hz
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_sub, hR, hR, hR, hR, neg_neg, neg_neg, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_I,
    neg_smul, ← smul_neg, neg_sub] at ht
  have hD : (2 : ℂ) • (R 1 - R (-1)) = (z - star z) • (1 : Mat ι) := by
    rw [← Complex.star_def] at ht
    linear_combination (norm := module) hz - ht
  have he := congrArg ((2 : ℂ)⁻¹ • ·) hD
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul,
    ← div_eq_inv_mul] using he

omit [DecidableEq F] in
theorem signedRoot_ne_zero (e : ZMod 5 ≃+* F) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : StatedSp a F →* G) (v : LongRootSpace a F)
    (hne : β (spTransvection v 1) ≠ β (spTransvection v (-1)))
    (hρ : Function.Injective ρ) : signedRoot e ρ β v ≠ 0 := by
  intro h
  have hs : signedRoot e ρ β v = (0 : ℂ) • (1 : Mat ι) := by simpa using h
  have he := signedRoot_difference_of_scalar e ρ β v hs
  simp only [star_zero, sub_zero, zero_div, zero_smul] at he
  exact hne (hρ (Subtype.ext (sub_eq_zero.mp he)))

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
