import AdditiveDichotomyRebuild.FormConventionBridge

/-!
# A finite square-root extension for a form multiplier

For a character χ of H with values in ℂˣ, take the full subgroup
`{(h,z) ∈ H × ℂˣ | z² = χ(h)}`. A choice of square root establishes
existence and counts the fibers. Multiplication is inherited from
H × ℂˣ, so the chosen roots need not vary multiplicatively.

Given a matrix representation ρ, the map `(h,z) ↦ z⁻¹ ρ(h)` is a
representation of the extension. If `A = ρ(h)` satisfies
`Aᵀ B A = χ(h) B`, normalization removes the multiplier. For invertible
B, the tensor equation for B⁻¹ has the same original multiplier χ(h).
-/

open scoped BigOperators

namespace AdditiveDichotomyRebuild.FiniteFormExtension

noncomputable section

section SquareRoots

/-- Squaring the principal root; the current Complex API uses complex powers. -/
theorem sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  exact Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)

/-- A root selected only for proving existence and finiteness. -/
def chosenRoot (c : ℂˣ) : ℂˣ :=
  Units.mk0 (Complex.sqrt (c : ℂ)) (by
    intro h
    have hs := sqrt_sq (c : ℂ)
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    exact c.ne_zero hs.symm)

@[simp] theorem chosenRoot_sq (c : ℂˣ) : chosenRoot c ^ 2 = c := by
  apply Units.ext
  change Complex.sqrt (c : ℂ) ^ 2 = (c : ℂ)
  exact sqrt_sq _

/-- Every root is one of two explicit roots. No multiplicative section is used. -/
theorem root_eq_or_neg (c z : ℂˣ) (hz : z ^ 2 = c) :
    z = chosenRoot c ∨ z = -chosenRoot c := by
  have hz' : (z : ℂ) ^ 2 = (c : ℂ) := by
    exact congrArg (fun u : ℂˣ => (u : ℂ)) hz
  have hr : (chosenRoot c : ℂ) ^ 2 = (c : ℂ) := by
    exact congrArg (fun u : ℂˣ => (u : ℂ)) (chosenRoot_sq c)
  have hp : ((z : ℂ) - (chosenRoot c : ℂ)) *
      ((z : ℂ) + (chosenRoot c : ℂ)) = 0 := by
    calc
      _ = (z : ℂ) ^ 2 - (chosenRoot c : ℂ) ^ 2 := by ring
      _ = 0 := by rw [hz', hr]; ring
  rcases mul_eq_zero.mp hp with hp | hp
  · left
    apply Units.ext
    exact sub_eq_zero.mp hp
  · right
    apply Units.ext
    change (z : ℂ) = -(chosenRoot c : ℂ)
    exact eq_neg_iff_add_eq_zero.mpr hp

abbrev RootFiber (c : ℂˣ) := {z : ℂˣ // z ^ 2 = c}

/-- A two-element encoding, not a group map. -/
def rootBit (c : ℂˣ) (z : RootFiber c) : Bool := by
  classical
  exact if (z : ℂˣ) = chosenRoot c then false else true

theorem rootBit_injective (c : ℂˣ) : Function.Injective (rootBit c) := by
  classical
  intro x y h
  by_cases hx : (x : ℂˣ) = chosenRoot c
  · have hy : (y : ℂˣ) = chosenRoot c := by
      by_contra hy
      simp [rootBit, hx, hy] at h
    exact Subtype.ext (hx.trans hy.symm)
  · have hy : (y : ℂˣ) ≠ chosenRoot c := by
      intro hy
      simp [rootBit, hx, hy] at h
    have hx' := (root_eq_or_neg c x.val x.property).resolve_left hx
    have hy' := (root_eq_or_neg c y.val y.property).resolve_left hy
    exact Subtype.ext (hx'.trans hy'.symm)

instance rootFiberFintype (c : ℂˣ) : Fintype (RootFiber c) :=
  Fintype.ofInjective (rootBit c) (rootBit_injective c)

theorem rootFiber_card_le_two (c : ℂˣ) : Fintype.card (RootFiber c) ≤ 2 := by
  simpa using Fintype.card_le_of_injective (rootBit c) (rootBit_injective c)

/-- Both signs are distinct because the scalar is a unit in characteristic zero. -/
theorem neg_chosenRoot_ne (c : ℂˣ) : -chosenRoot c ≠ chosenRoot c := by
  intro h
  have he : -(chosenRoot c : ℂ) = (chosenRoot c : ℂ) :=
    congrArg (fun u : ℂˣ => (u : ℂ)) h
  exact (chosenRoot c).ne_zero (CharZero.neg_eq_self_iff.mp he)

theorem rootBit_surjective (c : ℂˣ) : Function.Surjective (rootBit c) := by
  classical
  intro b
  cases b with
  | false => exact ⟨⟨chosenRoot c, chosenRoot_sq c⟩, by simp [rootBit]⟩
  | true =>
    refine ⟨⟨-chosenRoot c, ?_⟩, ?_⟩
    · simp
    · simp [rootBit, neg_chosenRoot_ne c]

/-- Each projection fiber has exactly two roots, rather than merely at most two. -/
theorem rootFiber_card_eq_two (c : ℂˣ) : Fintype.card (RootFiber c) = 2 := by
  simpa using Fintype.card_congr
    (Equiv.ofBijective (rootBit c) ⟨rootBit_injective c, rootBit_surjective c⟩)

end SquareRoots

section Extension

variable {H : Type*} [Group H]

/-- The actual pullback subgroup, with both roots retained. -/
def squareRootExtension (χ : H →* ℂˣ) : Subgroup (H × ℂˣ) where
  carrier := {x | x.2 ^ 2 = χ x.1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change (x.2 * y.2) ^ 2 = χ (x.1 * y.1)
    rw [mul_pow, hx, hy, map_mul]
  inv_mem' := by
    intro x hx
    change (x.2⁻¹) ^ 2 = χ (x.1⁻¹)
    rw [inv_pow, hx, map_inv]

abbrev Extension (χ : H →* ℂˣ) := ↥(squareRootExtension χ)

def projection (χ : H →* ℂˣ) : Extension χ →* H where
  toFun x := x.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Unlike the chosen root, this coordinate map is a genuine character. -/
def rootCharacter (χ : H →* ℂˣ) : Extension χ →* ℂˣ where
  toFun x := x.val.2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem rootCharacter_sq (χ : H →* ℂˣ) (x : Extension χ) :
    rootCharacter χ x ^ 2 = χ (projection χ x) := x.property

theorem projection_surjective (χ : H →* ℂˣ) :
    Function.Surjective (projection χ) := by
  intro h
  exact ⟨⟨(h, chosenRoot (χ h)), chosenRoot_sq (χ h)⟩, rfl⟩

/-- The group is a disjoint union of its actual root fibers. -/
def extensionFiberEquiv (χ : H →* ℂˣ) :
    Extension χ ≃ (h : H) × RootFiber (χ h) where
  toFun x := ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
  invFun x := ⟨(x.1, x.2.val), x.2.property⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

instance extensionFintype [Fintype H] (χ : H →* ℂˣ) : Fintype (Extension χ) :=
  Fintype.ofEquiv ((h : H) × RootFiber (χ h)) (extensionFiberEquiv χ).symm

/-- A finiteness statement that does not require a selected enumeration of H. -/
theorem extension_finite [Finite H] (χ : H →* ℂˣ) : Finite (Extension χ) := by
  let : Fintype H := Fintype.ofFinite H
  infer_instance

/-- Explicit identification of a projection fiber with a quadratic-root fiber. -/
def projectionFiberEquiv (χ : H →* ℂˣ) (h : H) :
    {x : Extension χ // projection χ x = h} ≃ RootFiber (χ h) where
  toFun x := ⟨rootCharacter χ x.val, by
    rw [rootCharacter_sq, x.property]⟩
  invFun z := ⟨⟨(h, z.val), z.property⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact x.property.symm
    · rfl
  right_inv z := by apply Subtype.ext; rfl

theorem projection_fiber_card_le_two [Fintype H] (χ : H →* ℂˣ) (h : H) :
    Nat.card {x : Extension χ // projection χ x = h} ≤ 2 := by
  rw [Nat.card_congr (projectionFiberEquiv χ h), Nat.card_eq_fintype_card]
  exact rootFiber_card_le_two (χ h)

theorem projection_fiber_card_eq_two [Fintype H] (χ : H →* ℂˣ) (h : H) :
    Nat.card {x : Extension χ // projection χ x = h} = 2 := by
  rw [Nat.card_congr (projectionFiberEquiv χ h), Nat.card_eq_fintype_card]
  exact rootFiber_card_eq_two (χ h)

theorem extension_card [Fintype H] (χ : H →* ℂˣ) :
    Fintype.card (Extension χ) = 2 * Fintype.card H := by
  rw [Fintype.card_congr (extensionFiberEquiv χ), Fintype.card_sigma]
  simp [rootFiber_card_eq_two, mul_comm]

/-- The exact projection kernel consists of the two central sign coordinates. -/
theorem projection_kernel_coordinates (χ : H →* ℂˣ) (x : Extension χ) :
    projection χ x = 1 ↔
      x.val.1 = 1 ∧ (x.val.2 = 1 ∨ x.val.2 = -1) := by
  constructor
  · intro hx
    refine ⟨hx, ?_⟩
    have hp : (x.val.2 : ℂ) ^ 2 = 1 := by
      have hu := rootCharacter_sq χ x
      rw [hx, map_one] at hu
      exact congrArg (fun u : ℂˣ => (u : ℂ)) hu
    rcases sq_eq_one_iff.mp hp with hp | hp
    · exact Or.inl (Units.ext hp)
    · exact Or.inr (Units.ext hp)
  · exact fun hx => hx.1

/-- The kernel is central, so this is a finite central extension when H is finite. -/
theorem kernel_central (χ : H →* ℂˣ) (x : Extension χ)
    (hx : projection χ x = 1) (y : Extension χ) : x * y = y * x := by
  apply Subtype.ext
  apply Prod.ext
  · change x.val.1 * y.val.1 = y.val.1 * x.val.1
    change x.val.1 = 1 at hx
    rw [hx, one_mul, mul_one]
  · exact mul_comm _ _

end Extension

section PhaseNorms

/-- Elementary real algebra, isolated to avoid assuming that characters are phases. -/
theorem nonneg_pow_eq_one {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0)
    (h : a ^ n = 1) : a = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rcases lt_trichotomy a 1 with hlt | heq | hgt
  · have hp : ∀ k : ℕ, a ^ k ≤ 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          a ^ (k + 1) = a ^ k * a := pow_succ _ _
          _ ≤ 1 * a := mul_le_mul_of_nonneg_right ih ha
          _ ≤ 1 := by simpa using le_of_lt hlt
    have hc : a ^ (m + 1) < 1 := by
      calc
        a ^ (m + 1) = a ^ m * a := pow_succ _ _
        _ ≤ 1 * a := mul_le_mul_of_nonneg_right (hp m) ha
        _ < 1 := by simpa using hlt
    rw [h] at hc
    exact (lt_irrefl _ hc).elim
  · exact heq
  · have hp : ∀ k : ℕ, 1 ≤ a ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          1 ≤ 1 * a := by simpa using le_of_lt hgt
          _ ≤ a ^ k * a := mul_le_mul_of_nonneg_right ih ha
          _ = a ^ (k + 1) := (pow_succ _ _).symm
    have hc : 1 < a ^ (m + 1) := by
      calc
        1 < 1 * a := by simpa using hgt
        _ ≤ a ^ m * a := mul_le_mul_of_nonneg_right (hp m) ha
        _ = a ^ (m + 1) := (pow_succ _ _).symm
    rw [h] at hc
    exact (lt_irrefl _ hc).elim

/-- A character of a finite group takes values of absolute value one. -/
theorem finiteCharacter_norm_one {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (h : H) : ‖(χ h : ℂ)‖ = 1 := by
  have hp : (χ h : ℂ) ^ Fintype.card H = 1 := by
    have he := congrArg (fun g : H => (χ g : ℂ)) (pow_card_eq_one (x := h))
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using he
  have hn : ‖(χ h : ℂ)‖ ^ Fintype.card H = 1 := by
    simpa only [norm_pow, norm_one] using congrArg (fun z : ℂ => ‖z‖) hp
  exact nonneg_pow_eq_one (norm_nonneg _) Fintype.card_ne_zero hn

theorem inverseRoot_norm_one {H : Type*} [Group H] [Fintype H]
    (χ : H →* ℂˣ) (x : Extension χ) :
    ‖(((rootCharacter χ x)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  simpa using finiteCharacter_norm_one (rootCharacter χ) x⁻¹

end PhaseNorms

section MatrixRepresentation

variable {H ι : Type*} [Group H] [Fintype ι] [DecidableEq ι]

abbrev Mat := Matrix ι ι ℂ
abbrev MatUnit := (Mat (ι := ι))ˣ

open FormConventionBridge

@[simp] theorem scalarUnit_one : scalarMatrixUnit (ι := ι) 1 = 1 := by
  apply Units.ext
  simp [scalarMatrixUnit_val]

@[simp] theorem scalarUnit_mul (c d : ℂˣ) :
    scalarMatrixUnit (ι := ι) (c * d) = scalarMatrixUnit c * scalarMatrixUnit d := by
  apply Units.ext
  simp [scalarMatrixUnit_val, smul_smul, mul_comm]

/-- Inversion of the root coordinate is multiplicative because ℂˣ is commutative. -/
def inverseRootCharacter (χ : H →* ℂˣ) : Extension χ →* ℂˣ where
  toFun x := (rootCharacter χ x)⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_inv_rev, mul_comm]

/-- The actual normalized matrix representation. -/
def normalizedRepresentation (χ : H →* ℂˣ) (ρ : H →* MatUnit (ι := ι)) :
    Extension χ →* MatUnit (ι := ι) where
  toFun x := scalarMatrixUnit (inverseRootCharacter χ x) * ρ (projection χ x)
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, scalarUnit_mul]
    calc
      (scalarMatrixUnit (inverseRootCharacter χ x) *
          scalarMatrixUnit (inverseRootCharacter χ y)) *
          (ρ (projection χ x) * ρ (projection χ y)) =
          scalarMatrixUnit (inverseRootCharacter χ x) *
            (scalarMatrixUnit (inverseRootCharacter χ y) * ρ (projection χ x)) *
            ρ (projection χ y) := by group
      _ = scalarMatrixUnit (inverseRootCharacter χ x) *
            (ρ (projection χ x) * scalarMatrixUnit (inverseRootCharacter χ y)) *
            ρ (projection χ y) := by rw [scalarMatrixUnit_commute (inverseRootCharacter χ y) (ρ (projection χ x))]
      _ = _ := by group

@[simp] theorem normalizedRepresentation_val (χ : H →* ℂˣ)
    (ρ : H →* MatUnit (ι := ι)) (x : Extension χ) :
    (normalizedRepresentation χ ρ x : Mat (ι := ι)) =
      (((rootCharacter χ x)⁻¹ : ℂˣ) : ℂ) • (ρ (projection χ x) : Mat (ι := ι)) := by
  change (((inverseRootCharacter χ x : ℂ) • (1 : Mat (ι := ι))) *
    (ρ (projection χ x) : Mat (ι := ι))) = _
  simp only [smul_mul_assoc, one_mul]
  rfl

/-- Scalar coefficient canceled by the defining root equation, not by a choice law. -/
theorem inverseRoot_sq_multiplier (χ : H →* ℂˣ) (x : Extension χ) :
    ((((rootCharacter χ x)⁻¹ : ℂˣ) : ℂ) ^ 2) * (χ (projection χ x) : ℂ) = 1 := by
  have hu : (rootCharacter χ x)⁻¹ ^ 2 * χ (projection χ x) = 1 := by
    rw [← rootCharacter_sq, inv_pow, inv_mul_cancel]
  exact congrArg (fun u : ℂˣ => (u : ℂ)) hu

/-- Exact covariant B-isometry after normalization. No nondegeneracy assumption
is needed for this equation; nondegeneracy is needed for the inverse-form bridge. -/
theorem normalized_preserves_form (χ : H →* ℂˣ)
    (ρ : H →* MatUnit (ι := ι)) (B : Mat (ι := ι))
    (hB : ∀ h, (ρ h : Mat (ι := ι)).transpose * B * (ρ h : Mat (ι := ι)) = (χ h : ℂ) • B)
    (x : Extension χ) :
    FiniteMoment.PreservesBilinearForm B (normalizedRepresentation χ ρ x : Mat (ι := ι)) := by
  let a : ℂ := (((rootCharacter χ x)⁻¹ : ℂˣ) : ℂ)
  have ha : (a * a) * (χ (projection χ x) : ℂ) = 1 := by
    simpa only [a, pow_two] using inverseRoot_sq_multiplier χ x
  have ht (M : Mat (ι := ι)) : (a • M).transpose = a • M.transpose := rfl
  unfold FiniteMoment.PreservesBilinearForm
  simp only [normalizedRepresentation_val]
  change (a • (ρ (projection χ x) : Mat (ι := ι))).transpose * B *
    (a • (ρ (projection χ x) : Mat (ι := ι))) = B
  calc
    _ = ((a * a) * (χ (projection χ x) : ℂ)) • B := by
      simp only [ht, smul_mul_assoc, mul_smul_comm, smul_smul, hB, mul_assoc]
    _ = B := by rw [ha, one_smul]

/-- The inverse form matrix carries the tensor equation with the SAME χ. -/
theorem original_tensor_inverse (χ : H →* ℂˣ)
    (ρ : H →* MatUnit (ι := ι)) (B : MatUnit (ι := ι))
    (hB : ∀ h, (ρ h : Mat (ι := ι)).transpose * (B : Mat (ι := ι)) * (ρ h : Mat (ι := ι)) =
      (χ h : ℂ) • (B : Mat (ι := ι))) (h : H) :
    (ρ h : Mat (ι := ι)) * ((B⁻¹ : MatUnit) : Mat (ι := ι)) * (ρ h : Mat (ι := ι)).transpose =
      (χ h : ℂ) • ((B⁻¹ : MatUnit) : Mat (ι := ι)) :=
  (covariant_iff_tensor_inverse (ρ h) B (χ h)).mp (hB h)

/-- Consequently normalization fixes the inverse tensor matrix exactly. -/
theorem normalized_preserves_inverse_tensor (χ : H →* ℂˣ)
    (ρ : H →* MatUnit (ι := ι)) (B : MatUnit (ι := ι))
    (hB : ∀ h, (ρ h : Mat (ι := ι)).transpose * (B : Mat (ι := ι)) * (ρ h : Mat (ι := ι)) =
      (χ h : ℂ) • (B : Mat (ι := ι))) (x : Extension χ) :
    (normalizedRepresentation χ ρ x : Mat (ι := ι)) * ((B⁻¹ : MatUnit) : Mat (ι := ι)) *
      (normalizedRepresentation χ ρ x : Mat (ι := ι)).transpose = ((B⁻¹ : MatUnit) : Mat (ι := ι)) := by
  have hc := normalized_preserves_form χ ρ (B : Mat (ι := ι)) hB x
  have hc' : (normalizedRepresentation χ ρ x : Mat (ι := ι)).transpose * (B : Mat (ι := ι)) *
      (normalizedRepresentation χ ρ x : Mat (ι := ι)) = ((1 : ℂˣ) : ℂ) • (B : Mat (ι := ι)) := by
    simpa [FiniteMoment.PreservesBilinearForm] using hc
  simpa using (covariant_iff_tensor_inverse (normalizedRepresentation χ ρ x) B 1).mp hc'

/-- Both literal unitary equations; no substitution of a Hermitian form for B. -/
def IsUnitaryMatrix (A : Mat (ι := ι)) : Prop :=
  A.conjTranspose * A = 1 ∧ A * A.conjTranspose = 1

theorem phase_unitary (a : ℂ) (ha : ‖a‖ = 1) (A : Mat (ι := ι))
    (hA : IsUnitaryMatrix A) : IsUnitaryMatrix (a • A) := by
  have hsq : Complex.normSq a = 1 := by
    rw [Complex.normSq_eq_norm_sq, ha]
    norm_num
  have hs : star a * a = 1 := by
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at hsq ⊢ <;>
      nlinarith
  have hs' : a * star a = 1 := by rw [mul_comm]; exact hs
  have ht : (a • A).conjTranspose = star a • A.conjTranspose := by
    ext i j
    change star (a * A j i) = star a * star (A j i)
    rw [star_mul, mul_comm]
  rcases hA with ⟨hl, hr⟩
  constructor
  · rw [ht, smul_mul_assoc, mul_smul_comm, smul_smul, hl, hs, one_smul]
  · rw [ht, smul_mul_assoc, mul_smul_comm, smul_smul, hr, hs', one_smul]

theorem normalized_unitary [Fintype H] (χ : H →* ℂˣ)
    (ρ : H →* MatUnit (ι := ι)) (hρ : ∀ h, IsUnitaryMatrix (ρ h : Mat (ι := ι)))
    (x : Extension χ) : IsUnitaryMatrix (normalizedRepresentation χ ρ x : Mat (ι := ι)) := by
  rw [normalizedRepresentation_val]
  exact phase_unitary _ (inverseRoot_norm_one χ x) _ (hρ (projection χ x))

/-- Fourth moments agree by an ACTUAL finite surjective homomorphism and phases. -/
theorem normalized_fourthMoment [Fintype H] (χ : H →* ℂˣ)
    (ρ : H →* MatUnit (ι := ι)) :
    FiniteMoment.fourthMoment (fun x : Extension χ =>
      (normalizedRepresentation χ ρ x : Mat (ι := ι))) =
      FiniteMoment.fourthMoment (fun h : H => (ρ h : Mat (ι := ι))) := by
  simp only [normalizedRepresentation_val]
  exact FiniteMoment.fourthMoment_phase_surjective_hom
    (projection χ) (projection_surjective χ) (fun h => (ρ h : Mat (ι := ι)))
    (fun x => (((rootCharacter χ x)⁻¹ : ℂˣ) : ℂ))
    (fun x => inverseRoot_norm_one χ x)

end MatrixRepresentation

section ProjectiveImage

variable {H ι : Type*} [Group H] [Fintype ι] [DecidableEq ι]

open FormConventionBridge

/-- Scalar equivalence of actual invertible matrices. -/
def ProjectivelyEquivalent (A B : MatUnit (ι := ι)) : Prop :=
  ∃ c : ℂˣ, A = scalarMatrixUnit c * B

def projectiveSetoid : Setoid (MatUnit (ι := ι)) where
  r := ProjectivelyEquivalent
  iseqv := ⟨by
    intro A
    exact ⟨1, by simp⟩,
    by
      intro A B h
      rcases h with ⟨c, rfl⟩
      refine ⟨c⁻¹, ?_⟩
      rw [← mul_assoc, ← scalarUnit_mul]
      simp,
    by
      intro A B C hAB hBC
      rcases hAB with ⟨c, hc⟩
      rcases hBC with ⟨d, hd⟩
      refine ⟨c * d, ?_⟩
      rw [hc, hd, scalarUnit_mul, mul_assoc]⟩

/-- Concrete scalar quotient. A bundled PGL/PU adapter is not claimed. -/
abbrev ProjectiveMatrix := Quotient (projectiveSetoid (ι := ι))

def projectiveClass (A : MatUnit (ι := ι)) : ProjectiveMatrix (ι := ι) :=
  Quotient.mk _ A

theorem normalized_projectiveClass (χ : H →* ℂˣ)
    (ρ : H →* MatUnit (ι := ι)) (x : Extension χ) :
    projectiveClass (normalizedRepresentation χ ρ x) =
      projectiveClass (ρ (projection χ x)) := by
  apply Quotient.sound
  exact ⟨inverseRootCharacter χ x, rfl⟩

/-- Equality of image SETS in the actual scalar quotient, using surjectivity.
No chosen lift is treated as a homomorphism. -/
theorem normalized_projective_image (χ : H →* ℂˣ)
    (ρ : H →* MatUnit (ι := ι)) :
    Set.range (fun x : Extension χ => projectiveClass (normalizedRepresentation χ ρ x)) =
      Set.range (fun h : H => projectiveClass (ρ h)) := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨projection χ x, (normalized_projectiveClass χ ρ x).symm⟩
  · rintro ⟨h, rfl⟩
    rcases projection_surjective χ h with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change projectiveClass (normalizedRepresentation χ ρ x) = projectiveClass (ρ h)
    rw [normalized_projectiveClass, hx]

end ProjectiveImage

end

end AdditiveDichotomyRebuild.FiniteFormExtension
