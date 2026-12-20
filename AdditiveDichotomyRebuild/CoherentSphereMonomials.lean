import AdditiveDichotomyRebuild.CoherentSphereResolution

/-!
# Higher-degree sphere monomials from actual unitary invariance

This proves the vanishing half of the sphere-monomial formula in arbitrary
degree. The measure is the constructed Haar-cone probability measure, and
the coordinate phase is a concrete unitary built from a complex root of
unity. No phase-invariance or moment hypothesis is assumed.
-/
namespace AdditiveDichotomyRebuild.CoherentSphereMonomials

open CoherentSphereResolution MeasureTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Actual multiplication by a unit complex scalar. -/
def scalarUnitary (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun z := ζ * z
  invFun z := star ζ * z
  left_inv z := by
    change star ζ * (ζ * z) = z
    rw [← mul_assoc, complex_star_mul_self, hζ]
    norm_num
  right_inv z := by
    change ζ * (star ζ * z) = z
    rw [← mul_assoc, mul_comm ζ (star ζ), complex_star_mul_self, hζ]
    norm_num
  map_add' z w := mul_add _ _ _
  map_smul' c z := by change ζ * (c * z) = c * (ζ * z); ring
  norm_map' z := by change ‖ζ * z‖ = ‖z‖; rw [norm_mul, hζ, one_mul]

/-- A genuine diagonal coordinate-phase unitary. -/
def coordinatePhase (j : α) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun k => if k = j then scalarUnitary ζ hζ else LinearIsometryEquiv.refl ℂ ℂ)

@[simp] theorem coordinatePhase_apply (j k : α) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (z : EuclideanSpace ℂ α) :
    coordinatePhase j ζ hζ z k = if k = j then ζ * z k else z k := by
  simp only [coordinatePhase, LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply]
  split_ifs <;> rfl

/-- A literal coordinate monomial, using an occupation exponent for each coordinate. -/
def sphereMonomial (a : α → ℕ) (z : ComplexSphere α) : ℂ :=
  ∏ i, z.val i ^ a i

/-- The exact character of a monomial under a single-coordinate phase. -/
theorem sphereMonomial_coordinatePhase (a : α → ℕ) (j : α) (ζ : ℂ)
    (hζ : ‖ζ‖ = 1) (z : ComplexSphere α) :
    sphereMonomial a (sphereHomeomorph _ (unitaryAsReal (coordinatePhase j ζ hζ)) z) =
      ζ ^ a j * sphereMonomial a z := by
  unfold sphereMonomial
  simp only [sphereHomeomorph_coe, unitaryAsReal_apply, coordinatePhase_apply]
  have h (k : α) : (if k = j then ζ * z.val k else z.val k) ^ a k =
      (if k = j then ζ ^ a j else 1) * z.val k ^ a k := by
    by_cases hk : k = j
    · subst k
      simp [mul_pow]
    · simp [hk]
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  simp

variable [Nonempty α]

lemma continuous_sphereMonomial (a : α → ℕ) : Continuous (sphereMonomial a) :=
  continuous_finsetProd _ (fun i _ => (continuous_coordinate i).pow (a i))

lemma integrable_mixedMonomial (a b : α → ℕ) :
    Integrable (fun z => star (sphereMonomial a z) * sphereMonomial b z) (sigma α) :=
  ((continuous_sphereMonomial a).star.mul (continuous_sphereMonomial b)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Actual phase covariance of the mixed moment in every degree. -/
theorem mixedMonomial_phase_identity (a b : α → ℕ) (j : α) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    (star (ζ ^ a j) * ζ ^ b j) *
      (∫ z, star (sphereMonomial a z) * sphereMonomial b z ∂sigma α) =
      ∫ z, star (sphereMonomial a z) * sphereMonomial b z ∂sigma α := by
  have h := (sigma_unitarilyInvariant (coordinatePhase j ζ hζ)).integral_comp
    (sphereHomeomorph _ (unitaryAsReal (coordinatePhase j ζ hζ))).measurableEmbedding
    (fun z => star (sphereMonomial a z) * sphereMonomial b z)
  simp_rw [sphereMonomial_coordinatePhase, star_mul] at h
  have hh (z : ComplexSphere α) :
      (star (sphereMonomial a z) * star (ζ ^ a j)) * (ζ ^ b j * sphereMonomial b z) =
        (star (ζ ^ a j) * ζ ^ b j) *
          (star (sphereMonomial a z) * sphereMonomial b z) := by ring
  simp_rw [hh] at h
  rw [integral_const_mul] at h
  exact h

/-- Unequal exponents are separated by an explicit finite-order unit phase. -/
theorem exists_separating_phase (p q : ℕ) (hpq : p ≠ q) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ star (ζ ^ p) * ζ ^ q ≠ 1 := by
  let m := p + q + 1
  have hm : m ≠ 0 := by omega
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hroot : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm
  have hnorm : ‖ζ‖ = 1 := hroot.norm'_eq_one hm
  refine ⟨ζ, hnorm, ?_⟩
  intro he
  have hunit : ζ * star ζ = 1 := by
    rw [mul_comm, complex_star_mul_self, hnorm]
    norm_num
  have hpowers : ζ ^ p = ζ ^ q := by
    calc
      ζ ^ p = ζ ^ p * (star (ζ ^ p) * ζ ^ q) := by rw [he, mul_one]
      _ = (ζ * star ζ) ^ p * ζ ^ q := by rw [mul_pow, star_pow]; ring
      _ = ζ ^ q := by rw [hunit, one_pow, one_mul]
  exact hpq (hroot.pow_inj (by omega) (by omega) hpowers)

/-- The full off-diagonal sphere-monomial identity at arbitrary degrees. -/
theorem integral_mixedMonomial_eq_zero (a b : α → ℕ) (hab : a ≠ b) :
    (∫ z, star (sphereMonomial a z) * sphereMonomial b z ∂sigma α) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by
    by_contra h
    apply hab
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨ζ, hζ, hne⟩ := exists_separating_phase (a j) (b j) hj
  have hi := mixedMonomial_phase_identity a b j ζ hζ
  have hz : (star (ζ ^ a j) * ζ ^ b j - 1) *
      (∫ z, star (sphereMonomial a z) * sphereMonomial b z ∂sigma α) = 0 := by
    linear_combination hi
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)


open CoherentExcitationDecay

/-- Actual occupation counts of an ordered tensor-coordinate word. -/
def wordOccupation {n : ℕ} (w : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter (fun i => w i = a)).card

/-- Ordered coherent tensor coordinates equal the corresponding occupation monomial. -/
theorem coherentTensor_eq_sphereMonomial (n : ℕ) (w : Fin n → α) (z : ComplexSphere α) :
    coherentTensor n z.val w = sphereMonomial (wordOccupation w) z := by
  simpa [coherentTensor, sphereMonomial, wordOccupation] using
    (Finset.prod_fiberwise' Finset.univ w (fun j => z.val j)).symm

/-- All off-occupation matrix entries of the actual coherent frame vanish. -/
theorem integral_coherentTensor_cross_eq_zero (n : ℕ) (u v : Fin n → α)
    (huv : wordOccupation u ≠ wordOccupation v) :
    (∫ z : ComplexSphere α,
      star (coherentTensor n z.val u) * coherentTensor n z.val v ∂sigma α) = 0 := by
  simp_rw [coherentTensor_eq_sphereMonomial]
  exact integral_mixedMonomial_eq_zero _ _ huv

/-- The sum of all diagonal ordered-coordinate frame entries is one, in every degree.
This is a constraint on the remaining diagonal moments, not the full resolution. -/
theorem sum_integral_coherentTensor_diagonal (n : ℕ) :
    (∑ w : Fin n → α, ∫ z : ComplexSphere α, ‖coherentTensor n z.val w‖ ^ 2 ∂sigma α) = 1 := by
  have hint (w : Fin n → α) :
      Integrable (fun z : ComplexSphere α => ‖coherentTensor n z.val w‖ ^ 2) (sigma α) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin n → α => ℂ) w).comp
      (continuous_coherentTensor n)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ (fun w _ => hint w)]
  simpa only [← EuclideanSpace.norm_sq_eq] using integral_coherentTensor_norm_sq (α := α) n

end
end AdditiveDichotomyRebuild.CoherentSphereMonomials
