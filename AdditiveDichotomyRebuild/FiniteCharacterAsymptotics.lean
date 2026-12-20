import AdditiveDichotomyRebuild.GateSemantics

/-!
# Character asymptotics for a finite subgroup of U(2)

Every nonscalar element has trace of modulus strictly less than two.
Finiteness makes this bound uniform. Counting the scalar kernel gives
the leading term of the character average at allowed widths, and the
uniform trace bound controls the remaining terms.
-/

namespace AdditiveDichotomyRebuild.FiniteCharacterAsymptotics

open GateSemantics
open scoped BigOperators

noncomputable section

/-- The two column norm identities of a literal unitary 2 by 2 matrix. -/
theorem unitary_column_norms {U : UnaryMatrix} (hU : IsUnitary U) :
    ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 ∧
    ‖U 0 1‖ ^ 2 + ‖U 1 1‖ ^ 2 = 1 := by
  have h0 := congrArg (fun A : UnaryMatrix => (A 0 0).re) hU.1
  have h1 := congrArg (fun A : UnaryMatrix => (A 1 1).re) hU.1
  constructor
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] using h0
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] using h1

/-- Equality in the unitary trace bound occurs only for scalar matrices. -/
theorem scalar_of_trace_norm_eq_two {U : UnaryMatrix} (hU : IsUnitary U)
    (htrace : ‖Matrix.trace U‖ = 2) : ∃ z : ℂ, U = z • (1 : UnaryMatrix) := by
  obtain ⟨h0, h1⟩ := unitary_column_norms hU
  have hd0 : ‖U 0 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖U 1 0‖, norm_nonneg (U 0 0)]
  have hd1 : ‖U 1 1‖ ≤ 1 := by nlinarith [sq_nonneg ‖U 0 1‖, norm_nonneg (U 1 1)]
  have ht : ‖U 0 0 + U 1 1‖ = 2 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htrace
  have htriangle := norm_add_le (U 0 0) (U 1 1)
  have hn0 : ‖U 0 0‖ = 1 := by linarith
  have hn1 : ‖U 1 1‖ = 1 := by linarith
  have h10 : U 1 0 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (U 1 0)])
  have h01 : U 0 1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (U 0 1)])
  have hdiag : U 0 0 = U 1 1 :=
    eq_of_norm_eq_of_norm_add_eq (hn0.trans hn1.symm) (by linarith)
  refine ⟨U 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h01, hdiag]

/-- The manuscript's strict gap holds for every nonscalar unitary matrix. -/
theorem trace_norm_lt_two_of_nonscalar {U : UnaryMatrix} (hU : IsUnitary U)
    (hscalar : ¬ ∃ z : ℂ, U = z • (1 : UnaryMatrix)) : ‖Matrix.trace U‖ < 2 := by
  obtain ⟨h0, h1⟩ := unitary_column_norms hU
  have hd0 : ‖U 0 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖U 1 0‖, norm_nonneg (U 0 0)]
  have hd1 : ‖U 1 1‖ ≤ 1 := by nlinarith [sq_nonneg ‖U 0 1‖, norm_nonneg (U 1 1)]
  have hle : ‖Matrix.trace U‖ ≤ 2 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using
      (norm_add_le (U 0 0) (U 1 1)).trans (by linarith : ‖U 0 0‖ + ‖U 1 1‖ ≤ 2)
  exact lt_of_le_of_ne hle (fun he => hscalar (scalar_of_trace_norm_eq_two hU he))


/-! ## The actual finite lift and its scalar kernel -/

abbrev U2 := Matrix.unitaryGroup Bit ℂ

def matrix (a : U2) : UnaryMatrix := a.val

@[simp] theorem matrix_one : matrix (1 : U2) = 1 := rfl
@[simp] theorem matrix_mul (a b : U2) : matrix (a * b) = matrix a * matrix b := rfl
@[simp] theorem matrix_inv (a : U2) : matrix a⁻¹ = (matrix a).conjTranspose := rfl

theorem matrix_isUnitary (a : U2) : IsUnitary (matrix a) := a.property

/-- All ambient scalar unitary matrices, not the possibly larger center of L. -/
def ambientScalars : Subgroup U2 where
  carrier := {a | ∃ z : ℂ, matrix a = z • (1 : UnaryMatrix)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨z * w, ?_⟩
    simp [matrix_mul, hz, hw, smul_smul, mul_comm]
  inv_mem' := by
    rintro a ⟨z, hz⟩
    exact ⟨star z, by simp [matrix_inv, hz]⟩

theorem scalar_commute {a : U2} (ha : a ∈ ambientScalars) (b : U2) : a * b = b * a := by
  obtain ⟨z, hz⟩ := ha
  apply Subtype.ext
  change matrix (a * b) = matrix (b * a)
  simp [matrix_mul, hz]

instance ambientScalars_normal : ambientScalars.Normal where
  conj_mem := by
    intro a ha b
    have hc := scalar_commute ha b
    simpa [← hc, mul_assoc] using ha

/-- The actual homomorphism to ambient projective unitary classes. -/
def projectiveMap (L : Subgroup U2) : L →* U2 ⧸ ambientScalars :=
  (QuotientGroup.mk' ambientScalars).comp L.subtype

abbrev scalarKernel (L : Subgroup U2) : Subgroup L := (projectiveMap L).ker
abbrev projectiveImage (L : Subgroup U2) := (projectiveMap L).range

theorem mem_scalarKernel_iff (L : Subgroup U2) (a : L) :
    a ∈ scalarKernel L ↔ ∃ z : ℂ, matrix a.val = z • (1 : UnaryMatrix) := by
  change (QuotientGroup.mk a.val : U2 ⧸ ambientScalars) = 1 ↔ _
  exact QuotientGroup.eq_one_iff a.val

/-- No scalar count is supplied: this is the actual homomorphism fiber count. -/
theorem scalar_card_mul_projective_card (L : Subgroup U2) :
    Nat.card (scalarKernel L) * Nat.card (projectiveImage L) = Nat.card L :=
  Subgroup.card_ker_mul_card_range (projectiveMap L)

/-- The scalar coefficient is the actual top-left matrix entry. -/
def scalarCoefficient {L : Subgroup U2} (a : L) : ℂ := matrix a.val 0 0

theorem scalar_matrix {L : Subgroup U2} {a : L} (ha : a ∈ scalarKernel L) :
    matrix a.val = scalarCoefficient a • (1 : UnaryMatrix) := by
  obtain ⟨z, hz⟩ := (mem_scalarKernel_iff L a).mp ha
  have hcoeff : scalarCoefficient a = z := by simp [scalarCoefficient, hz]
  rwa [hcoeff]

theorem scalar_star_mul {L : Subgroup U2} {a : L} (ha : a ∈ scalarKernel L) :
    star (scalarCoefficient a) * scalarCoefficient a = 1 := by
  have h := (matrix_isUnitary a.val).1
  rw [scalar_matrix ha] at h
  have hentry := congrArg (fun U : UnaryMatrix => U 0 0) h
  simpa [Matrix.conjTranspose_smul, smul_smul, mul_comm] using hentry

/-- A positive common gap below two exists for every finite nonscalar family. -/
theorem finite_uniform_gap {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, f a < 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 ∧ ∀ a ∈ s, f a ≤ ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ρ, hρ0, hρ2, hρ⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    refine ⟨max (f a) ρ, lt_of_lt_of_le hρ0 (le_max_right _ _),
      max_lt (hf a (Finset.mem_insert_self _ _)) hρ2, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact le_max_left _ _
    · exact (hρ b hb).trans (le_max_right _ _)

/-- Uniformity is derived from finiteness and the proved strict unitary gap. -/
theorem finite_lift_trace_gap (L : Subgroup U2) [Fintype L] :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 ∧
      ∀ a : L, a ∉ scalarKernel L → ‖Matrix.trace (matrix a.val)‖ ≤ ρ := by
  classical
  obtain ⟨ρ, hρ0, hρ2, hρ⟩ := finite_uniform_gap
    (Finset.univ.filter (fun a : L => a ∉ scalarKernel L))
    (fun a => ‖Matrix.trace (matrix a.val)‖) (by
      intro a ha
      apply trace_norm_lt_two_of_nonscalar (matrix_isUnitary a.val)
      exact fun hs => (Finset.mem_filter.mp ha).2 ((mem_scalarKernel_iff L a).mpr hs))
  exact ⟨ρ, hρ0, hρ2, fun a ha => hρ a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)⟩

/-! ## Genuine representation characters and their scalar contribution -/

variable {L : Subgroup U2} [Fintype L]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Exactly the source's allowed scalar central character at width n,
expressed on the actual representation, rather than as a character-sum oracle. -/
def AllowedAt (τ : Representation ℂ L V) (n : ℕ) : Prop :=
  ∀ a : L, a ∈ scalarKernel L → τ a = scalarCoefficient a ^ n • LinearMap.id

omit [Fintype L] in
theorem allowed_character_scalar (τ : Representation ℂ L V) {n : ℕ}
    (hτ : AllowedAt τ n) {a : L} (ha : a ∈ scalarKernel L) :
    τ.character a = (Module.finrank ℂ V : ℂ) * scalarCoefficient a ^ n := by
  simp [Representation.character, hτ a ha, mul_comm]

omit [Fintype L] in
/-- Each actual scalar contributes exactly eτ 2^n, independent of its phase. -/
theorem scalar_character_summand (τ : Representation ℂ L V) {n : ℕ}
    (hτ : AllowedAt τ n) {a : L} (ha : a ∈ scalarKernel L) :
    star (τ.character a) * Matrix.trace (matrix a.val) ^ n =
      (Module.finrank ℂ V : ℂ) * 2 ^ n := by
  rw [allowed_character_scalar τ hτ ha, scalar_matrix ha]
  simp only [star_mul, star_natCast, star_pow, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, mul_pow, Nat.cast_ofNat]
  calc
    star (scalarCoefficient a) ^ n * (Module.finrank ℂ V : ℂ) *
        (scalarCoefficient a ^ n * (2 : ℂ) ^ n) =
      (Module.finrank ℂ V : ℂ) * (star (scalarCoefficient a) * scalarCoefficient a) ^ n * 2 ^ n := by ring
    _ = _ := by rw [scalar_star_mul ha]; simp

/-- This is the literal finite-group character sum displayed in the source. -/
def characterAverage (τ : Representation ℂ L V) (n : ℕ) : ℂ :=
  (Fintype.card L : ℂ)⁻¹ * ∑ a : L, star (τ.character a) * Matrix.trace (matrix a.val) ^ n

def nonscalarRemainder (τ : Representation ℂ L V) (n : ℕ) : ℂ := by
  classical
  exact (Fintype.card L : ℂ)⁻¹ *
    ∑ a ∈ Finset.univ.filter (fun a : L => a ∉ scalarKernel L),
      star (τ.character a) * Matrix.trace (matrix a.val) ^ n

/-- The exact leading coefficient uses the cardinality of the actual projective image. -/
theorem characterAverage_eq_leading_add_remainder (τ : Representation ℂ L V) {n : ℕ}
    (hτ : AllowedAt τ n) :
    characterAverage τ n =
      ((Module.finrank ℂ V : ℂ) / Nat.card (projectiveImage L)) * 2 ^ n +
        nonscalarRemainder τ n := by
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
        star (τ.character a) * Matrix.trace (matrix a.val) ^ n) =
      (Nat.card (scalarKernel L) : ℂ) * ((Module.finrank ℂ V : ℂ) * 2 ^ n) := by
    calc
      _ = ∑ a ∈ Finset.univ.filter (fun a : L => a ∈ scalarKernel L),
          (Module.finrank ℂ V : ℂ) * 2 ^ n := by
        apply Finset.sum_congr rfl
        intro a ha
        exact scalar_character_summand τ hτ (Finset.mem_filter.mp ha).2
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        congr 1
        exact_mod_cast (Fintype.card_subtype (fun a : L => a ∈ scalarKernel L)).symm.trans
          (Nat.card_eq_fintype_card).symm
  unfold characterAverage nonscalarRemainder
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset L)
    (fun a : L => a ∈ scalarKernel L), hsum, mul_add]
  congr 1
  rw [hcount]
  field_simp [hZ, hK]


/-- The fixed finite sum of character norms supplies an explicit error constant. -/
def remainderConstant (τ : Representation ℂ L V) : ℝ := by
  classical
  exact (Fintype.card L : ℝ)⁻¹ *
    ∑ a ∈ Finset.univ.filter (fun a : L => a ∉ scalarKernel L), ‖τ.character a‖

omit [FiniteDimensional ℂ V] in
theorem remainderConstant_nonneg (τ : Representation ℂ L V) :
    0 ≤ remainderConstant τ := by
  unfold remainderConstant
  positivity

omit [FiniteDimensional ℂ V] in
theorem nonscalarRemainder_norm_le (τ : Representation ℂ L V) (n : ℕ)
    {ρ : ℝ} (hρ : ∀ a : L, a ∉ scalarKernel L → ‖Matrix.trace (matrix a.val)‖ ≤ ρ) :
    ‖nonscalarRemainder τ n‖ ≤ remainderConstant τ * ρ ^ n := by
  classical
  unfold nonscalarRemainder remainderConstant
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a : L => a ∉ scalarKernel L),
        ‖star (τ.character a) * Matrix.trace (matrix a.val) ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a : L => a ∉ scalarKernel L),
        ‖τ.character a‖ * ρ ^ n := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul, norm_star, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hρ a (Finset.mem_filter.mp ha).2) n)
        (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- The full finite-character asymptotic, with an actual projective cardinal,
an actual representation character, and a proved exponential error bound.
Only the original allowed central-character restriction is conditional in n. -/
theorem characterAverage_asymptotic (τ : Representation ℂ L V) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 ∧ 0 ≤ remainderConstant τ ∧
      ∀ n : ℕ, AllowedAt τ n →
        ‖characterAverage τ n -
          ((Module.finrank ℂ V : ℂ) / Nat.card (projectiveImage L)) * 2 ^ n‖ ≤
          remainderConstant τ * ρ ^ n := by
  obtain ⟨ρ, hρ0, hρ2, hρ⟩ := finite_lift_trace_gap L
  refine ⟨ρ, hρ0, hρ2, remainderConstant_nonneg τ, ?_⟩
  intro n hn
  rw [characterAverage_eq_leading_add_remainder τ hn, add_sub_cancel_left]
  exact nonscalarRemainder_norm_le τ n hρ

/-- The trace of the actual computational-basis tensor-power matrix is
(Tr a)^n. This includes n = 0. -/
theorem trace_tensorPower (U : UnaryMatrix) (n : ℕ) :
    Matrix.trace (tensorPower U n) = Matrix.trace U ^ n := by
  simpa only [Matrix.trace, Matrix.diag, tensorPower, Bits] using
    (Fintype.sum_pow (fun i : Bit => U i i) n).symm

end
end AdditiveDichotomyRebuild.FiniteCharacterAsymptotics
