import AdditiveDichotomyRebuild.NativeTetrahedralOddNaturalSupport
import CFSG.LieType.BorelTits.UnitaryForm

/-! An explicit unitary change of natural coordinates from one coordinate
line to the all-ones line. In odd dimension the other coordinates then
identify with the literal sum-zero Hermitian space. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open scoped BigOperators
noncomputable section

variable {F I : Type*} [Field F] [Fintype I]

def hermitianDot (σ : F ≃+* F) (x y : I → F) : F := ∑ i, σ (x i) * y i

private theorem dot_add_right (σ : F ≃+* F) (x y z : I → F) :
    hermitianDot σ x (y + z) = hermitianDot σ x y + hermitianDot σ x z := by
  simp [hermitianDot, mul_add, Finset.sum_add_distrib]

private theorem dot_add_left (σ : F ≃+* F) (x y z : I → F) :
    hermitianDot σ (x + y) z = hermitianDot σ x z + hermitianDot σ y z := by
  simp [hermitianDot, add_mul, Finset.sum_add_distrib]

private theorem dot_smul_right (σ : F ≃+* F) (x y : I → F) (c : F) :
    hermitianDot σ x (c • y) = c * hermitianDot σ x y := by
  simp only [hermitianDot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem dot_smul_left (σ : F ≃+* F) (x y : I → F) (c : F) :
    hermitianDot σ (c • x) y = σ c * hermitianDot σ x y := by
  simp [hermitianDot, Finset.mul_sum, mul_assoc, smul_eq_mul]

private theorem dot_swap (σ : F ≃+* F) (hσ : Function.Involutive σ) (x y : I → F) :
    hermitianDot σ y x = σ (hermitianDot σ x y) := by
  simp only [hermitianDot, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hσ]
  exact mul_comm (σ (y i)) (x i)

private def hermitianRightLinear (σ : F ≃+* F) (v : I → F) : (I → F) →ₗ[F] F where
  toFun := hermitianDot σ v
  map_add' := dot_add_right σ v
  map_smul' c x := dot_smul_right σ v x c

private def reflector (σ : F ≃+* F) (v : I → F) (c : F) : (I → F) →ₗ[F] (I → F) :=
  LinearMap.id + c • (hermitianRightLinear σ v).smulRight v

private theorem reflector_apply (σ : F ≃+* F) (v : I → F) (c : F) (x : I → F) :
    reflector σ v c x = x + (c * hermitianDot σ v x) • v := by
  change x + c • hermitianDot σ v x • v = _
  rw [smul_smul]

private theorem reflector_comp (σ : F ≃+* F) (v : I → F)
    (hv : hermitianDot σ v v = 1) (c d : F) (hcd : c + d + c*d = 0) (x : I → F) :
    reflector σ v c (reflector σ v d x) = x := by
  simp only [reflector_apply, dot_add_right, dot_smul_right, hv, mul_one, add_assoc, ← add_smul]
  have h : d * hermitianDot σ v x + c * (hermitianDot σ v x + d * hermitianDot σ v x) = 0 := by
    linear_combination hermitianDot σ v x * hcd
  rw [h, zero_smul, add_zero]

private def reflectorEquiv (σ : F ≃+* F) (v : I → F) (hv : hermitianDot σ v v = 1)
    (c : F) (hc : c + σ c + c * σ c = 0) : (I → F) ≃ₗ[F] (I → F) where
  toFun := reflector σ v c
  invFun := reflector σ v (σ c)
  left_inv x := reflector_comp σ v hv (σ c) c (by linear_combination hc) x
  right_inv x := reflector_comp σ v hv c (σ c) hc x
  map_add' := (reflector σ v c).map_add
  map_smul' := (reflector σ v c).map_smul

private theorem reflector_isometry (σ : F ≃+* F) (hσ : Function.Involutive σ)
    (v : I → F) (hv : hermitianDot σ v v = 1) (c : F) (hc : c + σ c + c * σ c = 0)
    (x y : I → F) : hermitianDot σ (reflector σ v c x) (reflector σ v c y) = hermitianDot σ x y := by
  simp only [reflector_apply, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right,
    hv, mul_one, map_mul]
  rw [dot_swap σ hσ v x]
  linear_combination (σ (hermitianDot σ v x) * hermitianDot σ v y) * hc

variable [DecidableEq I] [CharP F 2]

theorem oddHermitianFrame_exists (σ : F ≃+* F) (hσ : Function.Involutive σ)
    (hI : Odd (Fintype.card I)) (i : I) (ω : F)
    (hωtrace : ω + σ ω = 1) (hωnorm : ω * σ ω = 1) :
    ∃ Q : (I → F) ≃ₗ[F] (I → F),
      (∀ x y, hermitianDot σ (Q x) (Q y) = hermitianDot σ x y) ∧
      Q (Pi.single i 1) = (fun _ : I => 1) := by
  let u : I → F := fun _ => 1
  let e : I → F := Pi.single i 1
  let v := ω • u + e
  have huu : hermitianDot σ u u = 1 := by
    simpa [hermitianDot, u, wireSum] using
      (wireSum_ones_of_odd (F := F) (I := I) hI)
  have hue : hermitianDot σ u e = 1 := by
    simp [hermitianDot, u, e, Pi.single_apply, Finset.sum_ite_eq']
  have heu : hermitianDot σ e u = 1 := by rw [dot_swap σ hσ u e, hue, map_one]
  have hee : hermitianDot σ e e = 1 := by
    simp [hermitianDot, e, Pi.single_apply, apply_ite, Finset.sum_ite_eq']
  have hv : hermitianDot σ v v = 1 := by
    simp only [v, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right,
      huu, hue, heu, hee, mul_one]
    linear_combination hωnorm + hωtrace + (CharTwo.two_eq_zero : (2 : F) = 0)
  have hc : σ ω + σ (σ ω) + σ ω * σ (σ ω) = 0 := by
    rw [hσ]
    linear_combination hωnorm + hωtrace + (CharTwo.two_eq_zero : (2 : F) = 0)
  have hc0 : σ ω ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hωnorm
    exact zero_ne_one hωnorm
  let c : Fˣ := Units.mk0 (σ ω) hc0
  let Q := (reflectorEquiv σ v hv (σ ω) hc).trans (LinearEquiv.smulOfUnit c)
  refine ⟨Q, ?_, ?_⟩
  · intro x y
    change hermitianDot σ ((σ ω) • reflector σ v (σ ω) x)
      ((σ ω) • reflector σ v (σ ω) y) = _
    rw [dot_smul_left, dot_smul_right, hσ, ← mul_assoc, hωnorm, one_mul]
    exact reflector_isometry σ hσ v hv _ hc x y
  · change (σ ω) • reflector σ v (σ ω) e = u
    have hve : hermitianDot σ v e = ω := by
      change hermitianDot σ (ω • u + e) e = ω
      rw [dot_add_left, dot_smul_left, hue, hee, mul_one]
      linear_combination hωtrace + (1 - ω) * (CharTwo.two_eq_zero : (2 : F) = 0)
    have hn : σ ω * ω = 1 := by rwa [mul_comm]
    have h2e : e + e = 0 := by funext j; exact CharTwo.add_self_eq_zero (e j)
    rw [reflector_apply, hve, hn, one_smul]
    change (σ ω) • (e + (ω • u + e)) = u
    rw [add_left_comm e (ω • u) e, h2e, add_zero, smul_smul, hn, one_smul]

omit [CharP F 2] in
/-- The complementary coordinate hyperplane goes to the actual sum-zero
space under the above change of frame. -/
theorem wireSum_hermitianFrame_image (σ : F ≃+* F) (i : I) (Q : (I → F) ≃ₗ[F] (I → F))
    (hQ : ∀ x y, hermitianDot σ (Q x) (Q y) = hermitianDot σ x y)
    (hi : Q (Pi.single i 1) = (fun _ : I => 1)) (x : I → F) : wireSum (Q x) = x i := by
  have hx := hQ (Pi.single i 1) x
  rw [hi] at hx
  simpa [hermitianDot, wireSum, Pi.single_apply, apply_ite, Finset.sum_ite_eq'] using hx

open CFSG.LieType.BorelTits in
/-- The required odd-width frame over the actual field of four elements. -/
theorem oddHermitianFrame_exists_four {K : Type} [Field K] [Finite K] [CharP K 2]
    (hK : Nat.card K = 4)
    (hI : Odd (Fintype.card I)) (i : I) :
    ∃ Q : (I → K) ≃ₗ[K] (I → K),
      (∀ x y, hermitianDot (unitaryInvolution K 2 1) (Q x) (Q y) =
        hermitianDot (unitaryInvolution K 2 1) x y) ∧
      Q (Pi.single i 1) = (fun _ : I => 1) ∧ ∀ x, wireSum (Q x) = x i := by
  classical
  let := Fintype.ofFinite K
  let σ := unitaryInvolution K 2 1
  have hc : Fintype.card K = 4 := (Nat.card_eq_fintype_card (α := K)).symm.trans hK
  have hlt : ({0,1} : Finset K).card < (Finset.univ : Finset K).card := by
    simp [Finset.card_insert_of_notMem, hc, zero_ne_one]
  obtain ⟨ω,_,hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hω₀ : ω ≠ 0 := fun he => hω (by simp [he])
  have hω₁ : ω ≠ 1 := fun he => hω (by simp [he])
  have hωcube : ω^3 = 1 := by
    simpa only [hc] using FiniteField.pow_card_sub_one_eq_one ω hω₀
  have hσ : Function.Involutive σ := unitaryInvolution_involutive hK
  have hσ_apply : σ ω = ω^2 := by
    simpa only [pow_one] using unitaryInvolution_apply K 2 1 ω
  have hnorm : ω * σ ω = 1 := by rw [hσ_apply, ← pow_succ']; exact hωcube
  have hfactor : (ω - 1) * (ω^2 + ω + 1) = 0 := by linear_combination hωcube
  have hquad := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hω₁)
  have htrace : ω + σ ω = 1 := by
    rw [hσ_apply]
    linear_combination hquad - (CharTwo.two_eq_zero : (2 : K) = 0)
  obtain ⟨Q,hQ,hline⟩ := oddHermitianFrame_exists σ hσ hI i ω htrace hnorm
  exact ⟨Q,hQ,hline,wireSum_hermitianFrame_image σ i Q hQ hline⟩

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
