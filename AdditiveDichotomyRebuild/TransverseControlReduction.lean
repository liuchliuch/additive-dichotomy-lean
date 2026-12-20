import AdditiveDichotomyRebuild.DualRailHopping
import AdditiveDichotomyRebuild.WeakCompressionBounds

/-!
# Actual overlapping transverse controls and computational hopping extraction

The tail register is an arbitrary finite computational basis. Both copies
and the final pin below are literal matrices on the displayed registers.
-/
namespace AdditiveDichotomyRebuild.TransverseControlReduction

open GateSemantics OneSitePauliAlgebra
open scoped BigOperators Matrix Kronecker
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

def hermitianBracket (A B : Matrix α α ℂ) : Matrix α α ℂ :=
  Complex.I • (A * B - B * A)

def headTail (B C : Matrix α α ℂ) : Matrix (Bit × α) (Bit × α) ℂ :=
  pauliX ⊗ₖ B + pauliY ⊗ₖ C

def firstHead (B C : Matrix α α ℂ) : Matrix ((Bit × Bit) × α) ((Bit × Bit) × α) ℂ :=
  (pauliX ⊗ₖ (1 : Matrix Bit Bit ℂ)) ⊗ₖ B +
    (pauliY ⊗ₖ (1 : Matrix Bit Bit ℂ)) ⊗ₖ C

def secondHead (B C : Matrix α α ℂ) : Matrix ((Bit × Bit) × α) ((Bit × Bit) × α) ℂ :=
  ((1 : Matrix Bit Bit ℂ) ⊗ₖ pauliX) ⊗ₖ B +
    ((1 : Matrix Bit Bit ℂ) ⊗ₖ pauliY) ⊗ₖ C

def pairHopping : Matrix (Bit × Bit) (Bit × Bit) ℂ :=
  pauliX ⊗ₖ pauliY - pauliY ⊗ₖ pauliX

/-- Two ordered heads share the same tail, exactly as in `lem:ic-transverse`. -/
theorem common_tail_bracket (B C : Matrix α α ℂ) :
    hermitianBracket (firstHead B C) (secondHead B C) =
      pairHopping ⊗ₖ hermitianBracket B C := by
  simp only [hermitianBracket, firstHead, secondHead, pairHopping, add_mul, mul_add,
    ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  ext ⟨⟨i, j⟩, a⟩ ⟨⟨k, l⟩, b⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.kronecker_apply]
  ring

/-- Exact square formula at the selected port. -/
theorem headTail_square (B C : Matrix α α ℂ) :
    headTail B C * headTail B C =
      (1 : Matrix Bit Bit ℂ) ⊗ₖ (B * B + C * C) +
        Complex.I • (pauliZ ⊗ₖ (B * C - C * B)) := by
  simp only [headTail, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
    DualRailHopping.XX, DualRailHopping.YY, DualRailHopping.XY, DualRailHopping.YX]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.kronecker_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, smul_eq_mul]
  ring

theorem headTail_square_of_commute {B C : Matrix α α ℂ} (h : B * C = C * B) :
    headTail B C * headTail B C = (1 : Matrix Bit Bit ℂ) ⊗ₖ (B * B + C * C) := by
  rw [headTail_square, h, sub_self, Matrix.kronecker_zero, smul_zero, add_zero]

/-- Literal compression at the same complete computational tail string. -/
def pinTail (A : Matrix ((Bit × Bit) × α) ((Bit × Bit) × α) ℂ)
    (s : α) : QubitMatrix 2 :=
  fun y x => A ((y 0, y 1), s) ((x 0, x 1), s)

theorem pin_common_tail_bracket (B C : Matrix α α ℂ) (s : α) :
    pinTail (hermitianBracket (firstHead B C) (secondHead B C)) s =
      hermitianBracket B C s s • DualRailHopping.hopping := by
  rw [common_tail_bracket]
  ext y x
  simp [pinTail, pairHopping, Matrix.kronecker_apply, DualRailHopping.hopping,
    DualRailHopping.pair, PauliSamplingCoordinates.tensor, Fin.prod_univ_succ]
  ring

theorem hermitianBracket_hermitian {B C : Matrix α α ℂ}
    (hB : B.conjTranspose = B) (hC : C.conjTranspose = C) :
    (hermitianBracket B C).conjTranspose = hermitianBracket B C := by
  simp only [hermitianBracket, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, hB, hC, Complex.star_def, Complex.conj_I]
  module

/-- Antidiagonal support with respect to an explicitly supplied involution. -/
def SupportedOnFlip (flip : α → α) (A : Matrix α α ℂ) : Prop :=
  ∀ y x, y ≠ flip x → A y x = 0

theorem flip_supported_product_diagonal {flip : α → α}
    (hf : Function.Involutive flip) {B C : Matrix α α ℂ}
    (hB : SupportedOnFlip flip B) (hC : SupportedOnFlip flip C) :
    ∀ y x, y ≠ x → (B * C) y x = 0 := by
  intro y x hyx
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z hz
  by_cases hzx : z = flip x
  · subst z
    rw [hB y (flip x) (by simpa only [hf x] using hyx), zero_mul]
  · rw [hC z x hzx, mul_zero]

theorem flip_supported_bracket_diagonal {flip : α → α}
    (hf : Function.Involutive flip) {B C : Matrix α α ℂ}
    (hB : SupportedOnFlip flip B) (hC : SupportedOnFlip flip C) :
    ∀ y x, y ≠ x → hermitianBracket B C y x = 0 := by
  intro y x h
  simp only [hermitianBracket, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    flip_supported_product_diagonal hf hB hC y x h,
    flip_supported_product_diagonal hf hC hB y x h, sub_self, mul_zero]

/-- A nonzero diagonal Hermitian bracket has an actual nonzero real
computational diagonal entry; the pin is selected from these entries. -/
theorem exists_nonzero_real_diagonal_bracket {flip : α → α}
    (hf : Function.Involutive flip) {B C : Matrix α α ℂ}
    (hB : SupportedOnFlip flip B) (hC : SupportedOnFlip flip C)
    (hBH : B.conjTranspose = B) (hCH : C.conjTranspose = C)
    (hne : B * C ≠ C * B) :
    ∃ s : α, ∃ c : ℝ, c ≠ 0 ∧ hermitianBracket B C s s = (c : ℂ) := by
  have hbr : hermitianBracket B C ≠ 0 := by
    intro h
    have hz := (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
    exact hne (sub_eq_zero.mp hz)
  obtain ⟨y, x, h⟩ : ∃ y x, hermitianBracket B C y x ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hbr (by ext y x; exact hh y x)
  have hyx : y = x := by
    by_contra hne
    exact h (flip_supported_bracket_diagonal hf hB hC y x hne)
  subst y
  have hreal := congrArg (fun M : Matrix α α ℂ => M x x)
    (hermitianBracket_hermitian hBH hCH)
  change star (hermitianBracket B C x x) = hermitianBracket B C x x at hreal
  have hi := congrArg Complex.im hreal
  have him : (hermitianBracket B C x x).im = 0 := by
    simp only [Complex.star_def, Complex.conj_im] at hi
    linarith
  have he : hermitianBracket B C x x = ((hermitianBracket B C x x).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  refine ⟨x, (hermitianBracket B C x x).re, ?_, he⟩
  intro hz
  exact h (by rw [he, hz, Complex.ofReal_zero])

/-- The noncommuting branch of transverse reduction: two actual copies,
one bracket, a computational pin, and a nonzero real rescaling give D. -/
theorem noncommuting_transverse_slices_extract_hopping {flip : α → α}
    (hf : Function.Involutive flip) {B C : Matrix α α ℂ}
    (hB : SupportedOnFlip flip B) (hC : SupportedOnFlip flip C)
    (hBH : B.conjTranspose = B) (hCH : C.conjTranspose = C)
    (hne : B * C ≠ C * B) :
    ∃ s : α, ∃ c : ℝ, c ≠ 0 ∧
      pinTail (hermitianBracket (firstHead B C) (secondHead B C)) s =
        (c : ℂ) • DualRailHopping.hopping ∧
      (c⁻¹ : ℂ) • pinTail (hermitianBracket (firstHead B C) (secondHead B C)) s =
        DualRailHopping.hopping := by
  obtain ⟨s, c, hc, he⟩ := exists_nonzero_real_diagonal_bracket hf hB hC hBH hCH hne
  refine ⟨s, c, hc, ?_, ?_⟩
  · rw [pin_common_tail_bracket, he]
  · rw [pin_common_tail_bracket, he, smul_smul]
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    simp [hc']

end
end AdditiveDichotomyRebuild.TransverseControlReduction
