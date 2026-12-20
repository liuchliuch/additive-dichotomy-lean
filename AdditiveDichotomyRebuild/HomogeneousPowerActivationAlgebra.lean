import AdditiveDichotomyRebuild.TransverseControlReduction
import AdditiveDichotomyRebuild.ComputationalSlicingCompression

/-! Actual Pauli operations used to activate a homogeneous equatorial power.
All pins below are literal complete computational matrix entries. -/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics OneSitePauliAlgebra
open TransverseControlReduction (hermitianBracket)
open scoped BigOperators Matrix Kronecker
noncomputable section

/-- The final nonzero axis retained from a real Y/Z tensor. -/
def yzAxis (a b : ℝ) : Matrix Bit Bit ℂ := (a : ℂ) • pauliY + (b : ℂ) • pauliZ

theorem yzAxis_hermitian (a b : ℝ) : (yzAxis a b).conjTranspose = yzAxis a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [yzAxis, pauliY, pauliZ, Matrix.conjTranspose_apply]

theorem XZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem ZX : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem X_yzAxis_anticommute (a b : ℝ) :
    pauliX * yzAxis a b = -(yzAxis a b * pauliX) := by
  simp only [yzAxis, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    DualRailHopping.XY, DualRailHopping.YX, XZ, ZX]
  module

theorem yzAxis_ne_zero_iff (a b : ℝ) : yzAxis a b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  constructor
  · contrapose!
    rintro ⟨rfl, rfl⟩
    simp [yzAxis]
  · rintro (ha | hb) hz
    · have h := congrArg (fun M : Matrix Bit Bit ℂ => (M 0 1).im) hz
      simp [yzAxis, pauliY, pauliZ] at h
      exact ha h
    · have h := congrArg (fun M : Matrix Bit Bit ℂ => (M 0 0).re) hz
      simp [yzAxis, pauliY, pauliZ] at h
      exact hb h

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def yzHead (B C : Matrix α α ℂ) : Matrix (Bit × α) (Bit × α) ℂ :=
  pauliY ⊗ₖ B + pauliZ ⊗ₖ C

def pinFirst (A : Matrix (Bit × α) (Bit × α) ℂ) (b : Bit) : Matrix α α ℂ :=
  fun y x => A (b,y) (b,x)

@[simp] theorem pin_yzHead_zero (B C : Matrix α α ℂ) : pinFirst (yzHead B C) 0 = C := by
  ext y x
  simp [pinFirst, yzHead, Matrix.kronecker_apply, pauliY, pauliZ]

/-- The auxiliary X register is disjoint from all original matrix ports. -/
def freshXControl (R : Matrix β β ℂ) : Matrix ((Bit × α) × β) ((Bit × α) × β) ℂ :=
  (pauliX ⊗ₖ (1 : Matrix α α ℂ)) ⊗ₖ R

/-- The Y/Z slice identity on the actual original and fresh registers. -/
theorem yz_fresh_bracket (B C : Matrix α α ℂ) (R : Matrix β β ℂ) :
    hermitianBracket (yzHead B C ⊗ₖ (1 : Matrix β β ℂ)) (freshXControl (α := α) R) =
      (2 : ℂ) • ((pauliZ ⊗ₖ B) ⊗ₖ R) - (2 : ℂ) • ((pauliY ⊗ₖ C) ⊗ₖ R) := by
  simp only [hermitianBracket, yzHead, freshXControl, Matrix.add_kronecker,
    add_mul, mul_add, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    DualRailHopping.YX, DualRailHopping.XY, XZ, ZX]
  ext ⟨⟨i,a⟩,r⟩ ⟨⟨j,b⟩,s⟩
  simp only [Matrix.kronecker_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]
  <;> ring

def pinFirstFresh (A : Matrix ((Bit × α) × β) ((Bit × α) × β) ℂ) (b : Bit) :
    Matrix (α × β) (α × β) ℂ := fun y x => A ((b,y.1),y.2) ((b,x.1),x.2)

/-- A bracket with the available homogeneous X word followed by the same
computational input/output pin extracts the Y slice and adds its fresh X tail. -/
theorem pin_yz_fresh_bracket (B C : Matrix α α ℂ) (R : Matrix β β ℂ) :
    pinFirstFresh
      (hermitianBracket (yzHead B C ⊗ₖ (1 : Matrix β β ℂ))
        (freshXControl (α := α) R)) 0 = (2 : ℂ) • (B ⊗ₖ R) := by
  rw [yz_fresh_bracket]
  ext y x
  simp [pinFirstFresh, pauliZ, pauliY, Matrix.kronecker_apply]

/-- Slice nonvanishing is derived from the actual nonzero parent matrix. -/
theorem yzHead_has_nonzero_slice {B C : Matrix α α ℂ} (h : yzHead B C ≠ 0) :
    B ≠ 0 ∨ C ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (by simp [yzHead, hn.1, hn.2])

/-- Final two-site endpoint: a nonzero Z coefficient gives unary X by
pinning; a pure nonzero Y coefficient gives D by an ordered port swap. -/
theorem yz_terminal_extracts_unary_or_hopping (a b : ℝ) (hV : yzAxis a b ≠ 0) :
    (b ≠ 0 ∧ (fun y x : Bit => (pauliX ⊗ₖ yzAxis a b) (y,0) (x,0)) =
      (b : ℂ) • pauliX) ∨
    (a ≠ 0 ∧ (a⁻¹ : ℂ) •
      (DualRailHopping.pair pauliX (yzAxis a b) -
        DualRailHopping.pair (yzAxis a b) pauliX) = DualRailHopping.hopping) := by
  by_cases hb : b = 0
  · right
    have ha : a ≠ 0 := ((yzAxis_ne_zero_iff a b).mp hV).resolve_right (not_not.mpr hb)
    refine ⟨ha, ?_⟩
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    ext y x
    simp [DualRailHopping.pair, DualRailHopping.hopping, PauliSamplingCoordinates.tensor,
      yzAxis, hb, Fin.prod_univ_succ, smul_eq_mul]
    field_simp
    <;> ring
  · left
    refine ⟨hb, ?_⟩
    ext y x
    simp [yzAxis, pauliY, pauliZ, Matrix.kronecker_apply]
    <;> ring

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
