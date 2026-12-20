import AdditiveDichotomyRebuild.FiniteCharacterAsymptotics

/-!
# Multiplicity spaces for a finite unitary lift

The physical tensor-power representation acts on `Bits n → ℂ`.
The character formula for the dimension of its intertwiner space
uses the character of the source representation at inverse elements.
At widths satisfying the scalar character condition, the scalar terms
give the leading coefficient and the remaining terms are O(ρⁿ) for ρ < 2.
-/

namespace AdditiveDichotomyRebuild.FiniteCharacterMultiplicity

open GateSemantics FiniteCharacterAsymptotics
open scoped BigOperators Classical

noncomputable section

/-- Multiplication of the literal computational-basis tensor powers. -/
theorem tensorPower_mul (A B : UnaryMatrix) (n : ℕ) :
    tensorPower (A * B) n = tensorPower A n * tensorPower B n := by
  classical
  ext y x
  simp only [tensorPower, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

/-- The actual tensor-power action of the finite lift. -/
def physicalRepresentation (L : Subgroup U2) (n : ℕ) : Representation ℂ L (State n) where
  toFun a := Matrix.toLin' (tensorPower (matrix a.val) n)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' a b := by
    change Matrix.toLin' (tensorPower (matrix (a.val * b.val)) n) =
      (Matrix.toLin' (tensorPower (matrix a.val) n)).comp
        (Matrix.toLin' (tensorPower (matrix b.val) n))
    rw [matrix_mul, tensorPower_mul, Matrix.toLin'_mul]

theorem physicalRepresentation_character (L : Subgroup U2) (n : ℕ) (a : L) :
    (physicalRepresentation L n).character a = Matrix.trace (matrix a.val) ^ n := by
  change LinearMap.trace ℂ (State n) (Matrix.toLin' (tensorPower (matrix a.val) n)) = _
  rw [Matrix.trace_toLin'_eq, trace_tensorPower]

variable {L : Subgroup U2} [Fintype L]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- For an irreducible V this is the canonical multiplicity space Hom_L(V,H_n).
It is defined directly, without assuming a decomposition or a dimension. -/
abbrev multiplicitySpace (τ : Representation ℂ L V) (n : ℕ) :=
  Representation.IntertwiningMap τ (physicalRepresentation L n)

def inverseCharacterAverage (τ : Representation ℂ L V) (n : ℕ) : ℂ :=
  (Fintype.card L : ℂ)⁻¹ * ∑ a : L,
    τ.character a⁻¹ * Matrix.trace (matrix a.val) ^ n

/-- The exact character formula for the actual Hom space, derived from
Mathlib's Reynolds-average/character theorem. No character formula is supplied. -/
theorem inverseCharacterAverage_eq_multiplicity (τ : Representation ℂ L V) (n : ℕ) :
    inverseCharacterAverage τ n = (Module.finrank ℂ (multiplicitySpace τ n) : ℂ) := by
  let : Invertible (Nat.card L : ℂ) := invertibleOfNonzero (by
    exact_mod_cast (Nat.card_pos (α := L)).ne')
  simpa only [inverseCharacterAverage, Nat.card_eq_fintype_card,
    physicalRepresentation_character, mul_comm] using
    (Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ (physicalRepresentation L n))

omit [Fintype L] in
theorem scalarCoefficient_inv (a : L) :
    scalarCoefficient a⁻¹ = star (scalarCoefficient a) := rfl

omit [Fintype L] in
theorem allowed_scalar_character_inv (τ : Representation ℂ L V) {n : ℕ}
    (hτ : AllowedAt τ n) {a : L} (ha : a ∈ scalarKernel L) :
    τ.character a⁻¹ = star (τ.character a) := by
  rw [allowed_character_scalar τ hτ ((scalarKernel L).inv_mem ha),
    allowed_character_scalar τ hτ ha, scalarCoefficient_inv]
  simp

/-- A finite-weight helper; the actual representation theorem below proves
its scalar summand condition from the original central-character restriction. -/
theorem weightedAverage_eq_leading_add_remainder (w : L → ℂ) (e n : ℕ)
    (hw : ∀ a : L, a ∈ scalarKernel L →
      w a * Matrix.trace (matrix a.val) ^ n = (e : ℂ) * 2 ^ n) :
    (Fintype.card L : ℂ)⁻¹ * ∑ a : L, w a * Matrix.trace (matrix a.val) ^ n =
      ((e : ℂ) / Nat.card (projectiveImage L)) * 2 ^ n +
        (Fintype.card L : ℂ)⁻¹ *
          ∑ a ∈ Finset.univ.filter (fun a : L => a ∉ scalarKernel L),
            w a * Matrix.trace (matrix a.val) ^ n := by
  classical
  have hcount : (Fintype.card L : ℂ) =
      (Nat.card (scalarKernel L) : ℂ) * (Nat.card (projectiveImage L) : ℂ) := by
    have hc := (scalar_card_mul_projective_card L).symm
    rw [Nat.card_eq_fintype_card (α := L)] at hc
    exact_mod_cast hc
  have hZ : (Nat.card (scalarKernel L) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := scalarKernel L)).ne'
  have hK : (Nat.card (projectiveImage L) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := projectiveImage L)).ne'
  have hsum :
      (∑ a ∈ Finset.univ.filter (fun a : L => a ∈ scalarKernel L),
        w a * Matrix.trace (matrix a.val) ^ n) =
      (Nat.card (scalarKernel L) : ℂ) * ((e : ℂ) * 2 ^ n) := by
    calc
      _ = ∑ a ∈ Finset.univ.filter (fun a : L => a ∈ scalarKernel L), (e : ℂ) * 2 ^ n := by
        apply Finset.sum_congr rfl
        intro a ha
        exact hw a (Finset.mem_filter.mp ha).2
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        congr 1
        exact_mod_cast (Fintype.card_subtype (fun a : L => a ∈ scalarKernel L)).symm.trans
          (Nat.card_eq_fintype_card).symm
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset L)
    (fun a : L => a ∈ scalarKernel L), hsum, mul_add]
  congr 1
  rw [hcount]
  field_simp [hZ, hK]

def multiplicityRemainderConstant (τ : Representation ℂ L V) : ℝ := by
  classical
  exact (Fintype.card L : ℝ)⁻¹ *
    ∑ a ∈ Finset.univ.filter (fun a : L => a ∉ scalarKernel L), ‖τ.character a⁻¹‖

omit [FiniteDimensional ℂ V] in
theorem multiplicityRemainderConstant_nonneg (τ : Representation ℂ L V) :
    0 ≤ multiplicityRemainderConstant τ := by
  unfold multiplicityRemainderConstant
  positivity

/-- An actual multiplicity dimension has the source's leading coefficient
and exponentially smaller error. This does not assume irreducibility: it
holds for every allowed finite-dimensional V, and hence for every irrep. -/
theorem multiplicity_dimension_asymptotic (τ : Representation ℂ L V) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 ∧ 0 ≤ multiplicityRemainderConstant τ ∧
      ∀ n : ℕ, AllowedAt τ n →
        ‖(Module.finrank ℂ (multiplicitySpace τ n) : ℂ) -
          ((Module.finrank ℂ V : ℂ) / Nat.card (projectiveImage L)) * 2 ^ n‖ ≤
          multiplicityRemainderConstant τ * ρ ^ n := by
  classical
  obtain ⟨ρ, hρ0, hρ2, hρ⟩ := finite_lift_trace_gap L
  refine ⟨ρ, hρ0, hρ2, multiplicityRemainderConstant_nonneg τ, ?_⟩
  intro n hn
  rw [← inverseCharacterAverage_eq_multiplicity]
  unfold inverseCharacterAverage
  rw [weightedAverage_eq_leading_add_remainder (fun a : L => τ.character a⁻¹)
    (Module.finrank ℂ V) n (by
      intro a ha
      rw [allowed_scalar_character_inv τ hn ha]
      exact scalar_character_summand τ hn ha), add_sub_cancel_left]
  unfold multiplicityRemainderConstant
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a : L => a ∉ scalarKernel L),
        ‖τ.character a⁻¹ * Matrix.trace (matrix a.val) ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a : L => a ∉ scalarKernel L),
        ‖τ.character a⁻¹‖ * ρ ^ n := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hρ a (Finset.mem_filter.mp ha).2) n)
        (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm


/-! ## The source's conjugated-character formula for concrete unitary modules -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A genuine unitary matrix representation, on its actual coordinate space. -/
def unitaryRepresentation (σ : L →* Matrix.unitaryGroup ι ℂ) :
    Representation ℂ L (ι → ℂ) where
  toFun a := Matrix.toLin' (σ a).val
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' a b := by
    change Matrix.toLin' (σ (a * b)).val =
      (Matrix.toLin' (σ a).val).comp (Matrix.toLin' (σ b).val)
    rw [map_mul, Matrix.UnitaryGroup.mul_val, Matrix.toLin'_mul]

omit [Fintype L] in
theorem unitaryRepresentation_character (σ : L →* Matrix.unitaryGroup ι ℂ) (a : L) :
    (unitaryRepresentation σ).character a = Matrix.trace (σ a).val :=
  Matrix.trace_toLin'_eq _

omit [Fintype L] in
/-- The inverse/conjugate relation is proved from the actual unitary action,
not passed as a character identity assumption. -/
theorem unitaryRepresentation_character_inv (σ : L →* Matrix.unitaryGroup ι ℂ) (a : L) :
    (unitaryRepresentation σ).character a⁻¹ = star ((unitaryRepresentation σ).character a) := by
  rw [unitaryRepresentation_character, unitaryRepresentation_character,
    map_inv, Matrix.UnitaryGroup.inv_val]
  exact Matrix.trace_conjTranspose _

/-- For concrete unitary L-modules the exact conjugated-character formula in
`rays:character-multiplicity` equals the actual multiplicity-space dimension. -/
theorem characterAverage_eq_unitary_multiplicity
    (σ : L →* Matrix.unitaryGroup ι ℂ) (n : ℕ) :
    characterAverage (unitaryRepresentation σ) n =
      (Module.finrank ℂ (multiplicitySpace (unitaryRepresentation σ) n) : ℂ) := by
  rw [← inverseCharacterAverage_eq_multiplicity]
  unfold characterAverage inverseCharacterAverage
  simp_rw [unitaryRepresentation_character_inv]

/-- One theorem combines the source's exact character formula and its
asymptotic for actual unitary modules. All constants are constructed. -/
theorem unitary_character_multiplicity_asymptotic
    (σ : L →* Matrix.unitaryGroup ι ℂ) :
    (∀ n : ℕ, characterAverage (unitaryRepresentation σ) n =
      (Module.finrank ℂ (multiplicitySpace (unitaryRepresentation σ) n) : ℂ)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 ∧
      ∀ n : ℕ, AllowedAt (unitaryRepresentation σ) n →
        ‖(Module.finrank ℂ (multiplicitySpace (unitaryRepresentation σ) n) : ℂ) -
          ((Fintype.card ι : ℂ) / Nat.card (projectiveImage L)) * 2 ^ n‖ ≤
          remainderConstant (unitaryRepresentation σ) * ρ ^ n := by
  refine ⟨characterAverage_eq_unitary_multiplicity σ, ?_⟩
  obtain ⟨ρ, hρ0, hρ2, _, hρ⟩ := characterAverage_asymptotic (unitaryRepresentation σ)
  refine ⟨ρ, hρ0, hρ2, ?_⟩
  intro n hn
  simpa only [characterAverage_eq_unitary_multiplicity, Module.finrank_pi,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using hρ n hn

end
end AdditiveDichotomyRebuild.FiniteCharacterMultiplicity
