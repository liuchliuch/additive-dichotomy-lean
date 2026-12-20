import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedPolar

/-! Involution coefficients of the signed polar action over the field of nine elements. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open CFSG.ClassicalGroups.UnitaryFlag CFSG.LinearGroups CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher Matrix Module
open scoped Matrix Pointwise

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section FixedField

variable {F : Type*} [Field F] (h : UnitaryFieldData 3 1 F)

private theorem fieldThree_fixed_norm_one {a : F} (ha : a ≠ 0) (hfix : h.bar a = a) :
    h.norm a = 1 := by
  letI : Finite F := h.finite
  let K := h.fixedField
  letI : Fintype K := Fintype.ofFinite _
  let e : K ≃+* ZMod 3 :=
    FiniteField.ringEquivOfCardEq (by
      simpa only [Nat.card_eq_fintype_card, ZMod.card, pow_one] using h.card_fixedField)
  let z : K := ⟨a, h.mem_fixedField.mpr hfix⟩
  have hz : e z ≠ 0 := fun hz => ha (congrArg Subtype.val ((map_eq_zero_iff e e.injective).mp hz))
  have hsquare : ∀ y : ZMod 3, y ≠ 0 → y * y = 1 := by decide
  have hzz : z * z = 1 := e.injective (by rw [map_mul, map_one]; exact hsquare _ hz)
  change a * h.bar a = 1
  rw [hfix]
  exact congrArg Subtype.val hzz

end FixedField

variable {F : Type} [Field F] (h : UnitaryFieldData 3 1 F) {r ε : ℕ}

local notation "I" => hypIsotropicLines h r ε
local notation "V" => (HypIndex r ε → F)
local notation "B" => hypForm h r ε

private theorem involution_smul_twice (t : hypSU h r ε) (ht : t ^ 2 = 1) (w : V) :
    t • (t • w) = w := by
  rw [← mul_smul, ← pow_two, ht, one_smul]

theorem signedUnitaryPointScale_eq_one_of_involution_fixed
    (v : hypIsotropicLines h r ε → HypIndex r ε → F)
    (hv₀ : ∀ x : hypIsotropicLines h r ε, v x ≠ 0)
    (hv : ∀ x : hypIsotropicLines h r ε,
      (x : Submodule F (HypIndex r ε → F)) = F ∙ v x)
    (t : hypSU h r ε) (ht : t ^ 2 = 1) (x : I) (hx : t • x = x) :
    signedUnitaryPointScale h v hv₀ hv t x = 1 := by
  let a := unitaryPointScale h v hv₀ hv t x
  have hact : t • v x = a • v x := by
    simpa only [hx] using (unitaryPointScale_spec h v hv₀ hv t x).2
  have hlinear (c : F) (w : V) : t • (c • w) = c • (t • w) :=
    Matrix.mulVec_smul _ _ _
  have hsq : a * a = 1 := by
    apply smul_left_injective F (hv₀ x)
    change (a * a) • v x = (1 : F) • v x
    rw [mul_smul, ← hact, ← hlinear, ← hact, involution_smul_twice h t ht, one_smul]
  have hnorm : h.norm a = 1 := by
    rcases mul_self_eq_one_iff.mp hsq with ha | ha
    · simp [UnitaryFieldData.norm, ha]
    · simp [UnitaryFieldData.norm, ha]
  change fieldThreeNormSign h a = 1
  simp [fieldThreeNormSign, hnorm]

theorem signedUnitaryPointScale_mul_incidence_of_involution
    (v : hypIsotropicLines h r ε → HypIndex r ε → F)
    (hv₀ : ∀ x : hypIsotropicLines h r ε, v x ≠ 0)
    (hv : ∀ x : hypIsotropicLines h r ε,
      (x : Submodule F (HypIndex r ε → F)) = F ∙ v x)
    (t : hypSU h r ε) (ht : t ^ 2 = 1) (x : I) :
    signedUnitaryPointScale h v hv₀ hv t x * signedPolarIncidence h v (t • x) x =
      (by classical exact if LineOrth h x (t • x) then (0 : ℂ) else 1) := by
  classical
  let a := unitaryPointScale h v hv₀ hv t x
  let b := B (v x) (t • v x)
  let z := B (v x) (v (t • x))
  have hact : t • v x = a • v (t • x) := (unitaryPointScale_spec h v hv₀ hv t x).2
  have ha : a ≠ 0 := (unitaryPointScale_spec h v hv₀ hv t x).1
  have hb : b = a * z := by
    change B (v x) (t • v x) = a * B (v x) (v (t • x))
    rw [hact, LinearMap.map_smul, smul_eq_mul]
  have hbfix : h.bar b = b := by
    change h.bar (B (v x) (t • v x)) = B (v x) (t • v x)
    rw [(hypForm_isSymm h).eq (v x) (t • v x)]
    have hi := hypForm_smul_smul h t (v x) (t • v x)
    rwa [involution_smul_twice h t ht] at hi
  have horth : LineOrth h x (t • x) ↔ z = 0 := by
    change SubOrtho B (x : Submodule F V) ((t • x : I) : Submodule F V) ↔ _
    rw [hv x, hv (t • x)]
    exact orth_span_iff _ _
  rw [signedPolarIncidence_swap h v (t • x) x]
  change fieldThreeNormSign h a * (if z = 0 then 0 else fieldThreeNormSign h z) = _
  by_cases hz : z = 0
  · simp [hz, horth.mpr hz]
  · have hb₀ : b ≠ 0 := by rw [hb]; exact mul_ne_zero ha hz
    have hnorm := fieldThree_fixed_norm_one h hb₀ hbfix
    have hsign : fieldThreeNormSign h b = 1 := by simp [fieldThreeNormSign, hnorm]
    rw [if_neg hz, if_neg (fun hx => hz (horth.mp hx)),
      ← fieldThreeNormSign_mul h ha hz, ← hb, hsign]

/-- The signed coefficient is the complement of the unsigned polar coefficient. -/
theorem signedUnitaryPointScale_mul_incidence_eq_one_sub_polar_of_involution
    (v : hypIsotropicLines h r ε → HypIndex r ε → F)
    (hv₀ : ∀ x : hypIsotropicLines h r ε, v x ≠ 0)
    (hv : ∀ x : hypIsotropicLines h r ε,
      (x : Submodule F (HypIndex r ε → F)) = F ∙ v x)
    (t : hypSU h r ε) (ht : t ^ 2 = 1) (x : I) :
    signedUnitaryPointScale h v hv₀ hv t x * signedPolarIncidence h v (t • x) x =
      1 - polarIncidence h (t • x) x := by
  classical
  rw [signedUnitaryPointScale_mul_incidence_of_involution h v hv₀ hv t ht x,
    polarIncidence_swap h (t • x) x]
  by_cases hx : LineOrth h x (t • x) <;> simp [polarIncidence, hx]

/-- Negating one hyperbolic pair displaces an isotropic point across the polar graph. -/
theorem exists_fieldThree_involution_moving_nonorthogonal_line (hr : 2 ≤ r) :
    ∃ t : hypSU h r ε, ∃ x : I, t ^ 2 = 1 ∧ ¬ LineOrth h x (t • x) := by
  classical
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun hg => by
    have h01 := congrArg Fin.val hg
    norm_num [i₀, i₁] at h01
  have hi10 : i₁ ≠ i₀ := Ne.symm hi01
  let a : Fin r → Fˣ := fun i => if i = i₀ then -1 else 1
  let d : Fin ε → Fˣ := 1
  have hterm (i : Fin r) : (a i : F) / h.bar (a i) = 1 := by
    by_cases hi : i = i₀ <;> simp [a, hi]
  have hratio : torusRatio h a d = 1 := by simp [torusRatio, d, hterm]
  obtain ⟨t, _, htMat⟩ := torusMat_mem_hypSU h a
    (d := d) (fun j => by simp [d, UnitaryFieldData.norm]) hratio
  have hentries_sq (k : HypIndex r ε) :
      torusEntries h a d k * torusEntries h a d k = 1 := by
    rcases k with k | k | k
    · by_cases hk : k = i₀ <;> simp [torusEntries, a, hk]
    · simp [torusEntries, d]
    · by_cases hk : k = i₀ <;> simp [torusEntries, a, hk]
  have ht : t ^ 2 = 1 := by
    rw [pow_two]
    apply Subtype.ext
    apply Units.ext
    change t.val.val * t.val.val = 1
    simp only [htMat, Matrix.diagonal_mul_diagonal, hentries_sq, Matrix.diagonal_one]
  let e₀ : V := Pi.single (.inl i₀) 1
  let f₀ : V := Pi.single (.inr (.inr i₀)) 1
  let e₁ : V := Pi.single (.inl i₁) 1
  let f₁ : V := Pi.single (.inr (.inr i₁)) 1
  let u₀ := e₀ + f₀
  let u₁ := e₁ - f₁
  let w := u₀ + u₁
  have hbasis (k : HypIndex r ε) :
      t • (Pi.single k (1 : F) : V) = torusEntries h a d k • Pi.single k 1 := by
    change t.val.val *ᵥ Pi.single k 1 = _
    rw [htMat]
    funext j
    rw [Matrix.mulVec_diagonal]
    by_cases hj : j = k
    · subst j
      simp [Pi.smul_apply]
    · simp [Pi.smul_apply, hj, Ne.symm hj]
  have he₀ : t • e₀ = -e₀ := by simpa [e₀, a, torusEntries] using hbasis (.inl i₀)
  have hf₀ : t • f₀ = -f₀ := by simpa [f₀, a, torusEntries] using hbasis (.inr (.inr i₀))
  have he₁ : t • e₁ = e₁ := by simpa [e₁, a, torusEntries, hi10] using hbasis (.inl i₁)
  have hf₁ : t • f₁ = f₁ := by simpa [f₁, a, torusEntries, hi10] using hbasis (.inr (.inr i₁))
  have hadd (y z : V) : t • (y + z) = t • y + t • z := Matrix.mulVec_add _ _ _
  have hsub (y z : V) : t • (y - z) = t • y - t • z := Matrix.mulVec_sub _ _ _
  have ht_w : t • w = -u₀ + u₁ := by
    dsimp only [w, u₀, u₁]
    rw [hadd, hadd, hsub, he₀, hf₀, he₁, hf₁, neg_add]
  have hpair₀ (y : V) : B u₀ y = y (.inr (.inr i₀)) + y (.inl i₀) := by
    simp [u₀, e₀, f₀, LinearMap.add_apply, hypForm_single_left]
  have hpair₁ (y : V) : B u₁ y = y (.inr (.inr i₁)) - y (.inl i₁) := by
    simp [u₁, e₁, f₁, LinearMap.sub_apply, hypForm_single_left]
  have hw₀ : w ≠ 0 := by
    intro hzero
    have hcoordinate := congrFun hzero (Sum.inl i₀ : HypIndex r ε)
    exact (one_ne_zero : (1 : F) ≠ 0) (by
      simpa [w, u₀, u₁, e₀, f₀, e₁, f₁, hi01, hi10, Pi.add_apply, Pi.sub_apply] using hcoordinate)
  have hself : B w w = 0 := by
    change B (u₀ + u₁) w = 0
    rw [map_add B u₀ u₁, LinearMap.add_apply, hpair₀, hpair₁]
    simp [w, u₀, u₁, e₀, f₀, e₁, f₁, hi01, hi10, Pi.add_apply, Pi.sub_apply] <;> ring
  have hmove : B w (t • w) = -(4 : F) := by
    change B (u₀ + u₁) (t • w) = _
    rw [map_add B u₀ u₁, LinearMap.add_apply, hpair₀, hpair₁, ht_w]
    simp [u₀, u₁, e₀, f₀, e₁, f₁, hi01, hi10, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    <;> ring
  letI : CharP F 3 := h.charP
  have hfour : (4 : F) ≠ 0 := by
    intro hz
    have hd : 3 ∣ 4 := (CharP.cast_eq_zero_iff F 3 4).mp hz
    norm_num at hd
  let x : I := ⟨F ∙ w, span_mem_hypIsotropicLines h hw₀ hself⟩
  refine ⟨t, x, ht, ?_⟩
  intro horth
  have hw_mem : w ∈ (x : Submodule F V) := Submodule.mem_span_singleton_self _
  have htw_mem := Submodule.smul_mem_pointwise_smul w t (x : Submodule F V) hw_mem
  change t • w ∈ ((t • x : I) : Submodule F V) at htw_mem
  have hzero := horth w hw_mem (t • w) htw_mem
  rw [hmove] at hzero
  exact (neg_ne_zero.mpr hfour) hzero

theorem exists_fieldThree_order_two_moving_nonorthogonal_line (hr : 2 ≤ r) :
    ∃ t : hypSU h r ε, ∃ x : I, orderOf t = 2 ∧ ¬ LineOrth h x (t • x) := by
  obtain ⟨t, x, ht, hmove⟩ :=
    exists_fieldThree_involution_moving_nonorthogonal_line (ε := ε) h hr
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨t, x, orderOf_eq_prime ht ?_, hmove⟩
  intro he
  apply hmove
  have htx : t • x = x := by
    rw [← hypProjLineAction_hypProj_apply h t x]
    simp only [he, map_one, Equiv.Perm.one_apply]
  rw [htx]
  exact lineOrth_self h x

end

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
