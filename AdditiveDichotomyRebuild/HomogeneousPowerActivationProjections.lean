import AdditiveDichotomyRebuild.HomogeneousPowerActivationPairs

namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics OneSitePauliAlgebra
open TransverseControlReduction (hermitianBracket)
open scoped BigOperators Matrix Kronecker
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- This local conjugation will be implemented using a fresh homogeneous
X control, rather than presuming that unary X is already a control. -/
def adHeadX (A : Matrix (Bit × α) (Bit × α) ℂ) : Matrix (Bit × α) (Bit × α) ℂ :=
  (pauliX ⊗ₖ (1 : Matrix α α ℂ)) * A * (pauliX ⊗ₖ (1 : Matrix α α ℂ))

theorem adHeadX_apply (A : Matrix (Bit × α) (Bit × α) ℂ) (i j : Bit) (a b : α) :
    adHeadX A (i,a) (j,b) = A (flipBit i,a) (flipBit j,b) := by
  fin_cases i <;> fin_cases j <;>
    simp [adHeadX, Matrix.mul_apply, Matrix.kronecker_apply, Fintype.sum_prod_type,
      pauliX, Fin.sum_univ_succ, flipBit, Matrix.one_apply]

/-- A fresh (m-1)-site X register supplies the exact local Ad_X action
on every control that avoids those fresh wires. -/
theorem fresh_power_local_conjugation (A : Matrix (Bit × α) (Bit × α) ℂ) (m : ℕ) :
    freshXControl (α := α) (xPower (m - 1)) *
      (A ⊗ₖ (1 : QubitMatrix (m - 1))) *
      freshXControl (α := α) (xPower (m - 1)) =
      adHeadX A ⊗ₖ (1 : QubitMatrix (m - 1)) := by
  simp only [freshXControl, adHeadX, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one, xPower_square]

/-- The actual normalized head partial trace, a finite average of the
two complete computational pins. -/
def headMean (A : Matrix (Bit × α) (Bit × α) ℂ) : Matrix α α ℂ :=
  (1 / 2 : ℂ) • (pinFirst A 0 + pinFirst A 1)

def projectI (A : Matrix (Bit × α) (Bit × α) ℂ) : Matrix (Bit × α) (Bit × α) ℂ :=
  (1 : Matrix Bit Bit ℂ) ⊗ₖ headMean A

def projectX (A : Matrix (Bit × α) (Bit × α) ℂ) : Matrix (Bit × α) (Bit × α) ℂ :=
  (1 / 2 : ℂ) • (A + adHeadX A) - projectI A

def projectYZ (A : Matrix (Bit × α) (Bit × α) ℂ) : Matrix (Bit × α) (Bit × α) ℂ :=
  (1 / 2 : ℂ) • (A - adHeadX A)

theorem local_three_projection_sum (A : Matrix (Bit × α) (Bit × α) ℂ) :
    projectI A + projectX A + projectYZ A = A := by
  unfold projectX projectYZ
  module

/-- Noncommutation with the actual local X supplies a nonzero Y/Z
component; nonzero support is a conclusion of this operation. -/
theorem projectYZ_ne_zero_iff (A : Matrix (Bit × α) (Bit × α) ℂ) :
    projectYZ A ≠ 0 ↔ adHeadX A ≠ A := by
  simp only [projectYZ, ne_eq, smul_eq_zero, div_eq_zero_iff, one_ne_zero,
    OfNat.ofNat_ne_zero, or_self, false_or, sub_eq_zero, ne_comm]

/-- Actual coefficient matrices read from the original four block entries. -/
def ySlice (A : Matrix (Bit × α) (Bit × α) ℂ) : Matrix α α ℂ :=
  fun a b => (Complex.I / 2) * (A (0,a) (1,b) - A (1,a) (0,b))

def zSlice (A : Matrix (Bit × α) (Bit × α) ℂ) : Matrix α α ℂ :=
  fun a b => (1 / 2 : ℂ) * (A (0,a) (0,b) - A (1,a) (1,b))

/-- The Y/Z expansion is derived entrywise from the actual projection. -/
theorem projectYZ_eq_slices (A : Matrix (Bit × α) (Bit × α) ℂ) :
    projectYZ A = yzHead (ySlice A) (zSlice A) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [projectYZ, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    adHeadX_apply, yzHead, Matrix.add_apply, Matrix.kronecker_apply, ySlice, zSlice]
  fin_cases i <;> fin_cases j <;> simp [pauliY, pauliZ, flipBit]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring

/-- If the native conjugated control fails local X invariance, one of
the explicitly constructed computational slice recipes is nonzero. -/
theorem noninvariant_has_nonzero_extracted_slice
    (A : Matrix (Bit × α) (Bit × α) ℂ) (hA : adHeadX A ≠ A) :
    zSlice A ≠ 0 ∨ ySlice A ≠ 0 := by
  have hn := (projectYZ_ne_zero_iff A).mpr hA
  rw [projectYZ_eq_slices] at hn
  exact (yzHead_has_nonzero_slice hn).symm

/-- The Z slice is already the original computational pin of the
projected control. -/
theorem extract_zSlice (A : Matrix (Bit × α) (Bit × α) ℂ) :
    pinFirst (projectYZ A) 0 = zSlice A := by
  rw [projectYZ_eq_slices, pin_yzHead_zero]

/-- The Y slice is obtained by exactly one fresh-power bracket and one
computational pin; the only additional tensor factors are explicit X's. -/
theorem extract_ySlice (A : Matrix (Bit × α) (Bit × α) ℂ) (m : ℕ) :
    pinFirstFresh
      (hermitianBracket (projectYZ A ⊗ₖ (1 : QubitMatrix (m - 1)))
        (freshXControl (α := α) (xPower (m - 1)))) 0 =
      (2 : ℂ) • (ySlice A ⊗ₖ xPower (m - 1)) := by
  rw [projectYZ_eq_slices, pin_yz_fresh_bracket]

/-- Adding actual homogeneous X factors never destroys a nonzero slice. -/
theorem kronecker_xPower_ne_zero {B : Matrix α α ℂ} (hB : B ≠ 0) (r : ℕ) :
    B ⊗ₖ xPower r ≠ 0 := by
  intro hz
  have he := congrArg (fun M : Matrix (α × Bits r) (α × Bits r) ℂ =>
    M * ((1 : Matrix α α ℂ) ⊗ₖ xPower r)) hz
  rw [← Matrix.mul_kronecker_mul, mul_one, xPower_square, zero_mul] at he
  apply hB
  ext a b
  have h := congrArg (fun M : Matrix (α × Bits r) (α × Bits r) ℂ =>
    M (a, fun _ => 0) (b, fun _ => 0)) he
  simpa using h

/-- The actual projected noninvariant control produces an actual nonzero
output in one of the two finite pin/bracket recipes. Nonzero extracted
support is proved rather than supplied as an additional hypothesis. -/
theorem noninvariant_extracts_nonzero_control
    (A : Matrix (Bit × α) (Bit × α) ℂ) (hA : adHeadX A ≠ A) (m : ℕ) :
    pinFirst (projectYZ A) 0 ≠ 0 ∨
      pinFirstFresh
        (hermitianBracket (projectYZ A ⊗ₖ (1 : QubitMatrix (m - 1)))
          (freshXControl (α := α) (xPower (m - 1)))) 0 ≠ 0 := by
  rcases noninvariant_has_nonzero_extracted_slice A hA with hz | hy
  · exact Or.inl (by simpa only [extract_zSlice] using hz)
  · right
    rw [extract_ySlice]
    exact smul_ne_zero (by norm_num) (kronecker_xPower_ne_zero hy _)

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
