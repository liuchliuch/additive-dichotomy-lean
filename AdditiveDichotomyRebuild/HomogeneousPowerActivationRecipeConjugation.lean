import AdditiveDichotomyRebuild.HomogeneousPowerActivationRecipe

/-! Involutive conjugations are finite real bracket constructions. -/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics
open TransverseControlReduction (hermitianBracket)
noncomputable section

/-- This identity avoids adding conjugation by an arbitrary derived control as
a primitive operation of the finite recipe. -/
theorem involution_double_bracket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P A : Matrix ι ι ℂ) (hP : P * P = 1) :
    hermitianBracket P (hermitianBracket P A) = (2 : ℂ) • (P * A * P - A) := by
  simp only [hermitianBracket, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
    smul_smul, Matrix.mul_sub, Matrix.sub_mul]
  rw [show P * (P * A) = A by rw [← Matrix.mul_assoc, hP, Matrix.one_mul],
    show A * P * P = A by rw [Matrix.mul_assoc, hP, Matrix.mul_one],
    ← Matrix.mul_assoc P A P]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply]
  have hI := Complex.I_mul_I
  ring_nf
  simp [Complex.I_sq]

namespace FiniteControlRecipe

def involutionConjugate {G : GateLibrary} {m n : ℕ} {P A : QubitMatrix n}
    (rP : FiniteControlRecipe G m P) (rA : FiniteControlRecipe G m A)
    (hP : P * P = 1) : FiniteControlRecipe G m (P * A * P) :=
  cast (by
    rw [involution_double_bracket P A hP, smul_smul]
    norm_num)
    (add rA (scale (1 / 2) (bracket rP (bracket rP rA))))

def antiInvariantPart {G : GateLibrary} {m n : ℕ} {P A : QubitMatrix n}
    (rP : FiniteControlRecipe G m P) (rA : FiniteControlRecipe G m A)
    (hP : P * P = 1) :
    FiniteControlRecipe G m ((1 / 2 : ℂ) • (A - P * A * P)) :=
  cast (by
    rw [involution_double_bracket P A hP, smul_smul]
    norm_num
    module)
    (scale (-1 / 4) (bracket rP (bracket rP rA)))

end FiniteControlRecipe
end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
