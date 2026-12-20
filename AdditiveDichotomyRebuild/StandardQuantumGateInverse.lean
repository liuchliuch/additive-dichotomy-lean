import AdditiveDichotomyRebuild.StandardQuantumGateLibrary
import AdditiveDichotomyRebuild.NativeInversePlacement

/-! Exact positive words for the inverses of the three standard quantum
gates. Reversing the chronological order and repeating each application
the appropriate number of times preserves the original ordered ports. -/
namespace AdditiveDichotomyRebuild.StandardQuantumGateInverse

open GateSemantics MainDichotomySpecification StandardQuantumGateLibrary
open NativeInversePlacement PositiveNativeInverseApproximation

noncomputable section
set_option backward.isDefEq.respectTransparency false

def inverseCopies (g : Fin standardLibrary.size) : ℕ :=
  if g.val = 1 then 7 else 1

theorem unaryH_adjoint : unaryH.conjTranspose = unaryH := by
  ext y x
  fin_cases y <;> fin_cases x <;> simp [unaryH, Matrix.conjTranspose_apply]

theorem pairCNOT_adjoint : pairCNOT.conjTranspose = pairCNOT := by
  ext y x
  rcases y with ⟨a, b⟩
  rcases x with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [pairCNOT, Matrix.conjTranspose_apply, flipBit]

private theorem tPhase_squared : ((1 + Complex.I) * invSqrtTwo)^2 = Complex.I := by
  rw [mul_pow, invSqrtTwo_sq]
  calc
    (1 + Complex.I)^2 * (1 / 2 : ℂ) =
        (1 + 2 * Complex.I + Complex.I^2) * (1 / 2 : ℂ) := by ring
    _ = Complex.I := by rw [Complex.I_sq]; ring

private theorem tPhase_eighth : ((1 + Complex.I) * invSqrtTwo)^8 = 1 := by
  change ((1 + Complex.I) * invSqrtTwo)^(2*4) = 1
  rw [pow_mul, tPhase_squared]
  change Complex.I^(2*2) = 1
  rw [pow_mul, Complex.I_sq]
  norm_num

theorem unaryT_eighth : unaryT ^ 8 = 1 := by
  let d : Bit → ℂ := ![1, (1 + Complex.I) * invSqrtTwo]
  have hd : unaryT = Matrix.diagonal d := by
    ext y x
    fin_cases y <;> fin_cases x <;> simp [unaryT, d]
  rw [hd, Matrix.diagonal_pow, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [d, tPhase_eighth]

theorem unaryT_seventh : unaryT ^ 7 = unaryT.conjTranspose := by
  calc
    unaryT^7 = (unaryT^7 * unaryT) * unaryT.conjTranspose := by
      rw [mul_assoc, unaryT_isUnitary.2, mul_one]
    _ = unaryT.conjTranspose := by rw [← pow_succ, unaryT_eighth, one_mul]

private theorem submatrix_pow {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : Matrix β β ℂ) (k : ℕ) :
    (A.submatrix e e)^k = (A^k).submatrix e e := by
  induction k with
  | zero => simp [Matrix.submatrix_one_equiv]
  | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.submatrix_mul_equiv _ _ e e e]

theorem localInverseCopies (g : Fin standardLibrary.size) :
    (standardLibrary.matrix g) ^ inverseCopies g = (standardLibrary.matrix g).conjTranspose := by
  change Fin 3 at g
  change (standardMatrix g) ^ inverseCopies g = (standardMatrix g).conjTranspose
  fin_cases g
  · change (unaryH.submatrix oneBitEquiv oneBitEquiv)^1 =
      (unaryH.submatrix oneBitEquiv oneBitEquiv).conjTranspose
    rw [pow_one, Matrix.conjTranspose_submatrix, unaryH_adjoint]
  · change (unaryT.submatrix oneBitEquiv oneBitEquiv)^7 =
      (unaryT.submatrix oneBitEquiv oneBitEquiv).conjTranspose
    rw [submatrix_pow, unaryT_seventh, Matrix.conjTranspose_submatrix]
  · change (pairCNOT.submatrix twoBitEquiv twoBitEquiv)^1 =
      (pairCNOT.submatrix twoBitEquiv twoBitEquiv).conjTranspose
    rw [pow_one, Matrix.conjTranspose_submatrix, pairCNOT_adjoint]

theorem evaluate_inverseApplication {n : ℕ} (a : GateApplication standardLibrary n) :
    evaluate (List.replicate (inverseCopies a.gate) a) = a.matrix.conjTranspose := by
  rw [evaluate_replicate, GateApplication.matrix, ← place_pow, localInverseCopies,
    place_conjTranspose]

def inverseCircuit {n : ℕ} (c : Circuit standardLibrary n) : Circuit standardLibrary n :=
  c.reverse.flatMap (fun a => List.replicate (inverseCopies a.gate) a)

theorem evaluate_inverseCircuit {n : ℕ} (c : Circuit standardLibrary n) :
    evaluate (inverseCircuit c) = (evaluate c).conjTranspose := by
  induction c with
  | nil => simp [inverseCircuit]
  | cons a c ih =>
    have he : inverseCircuit (a :: c) =
        inverseCircuit c ++ List.replicate (inverseCopies a.gate) a := by
      simp [inverseCircuit, List.reverse_cons, List.flatMap_append]
    rw [he, evaluate_append, evaluate_inverseApplication, ih, evaluate_cons,
      Matrix.conjTranspose_mul]

end
end AdditiveDichotomyRebuild.StandardQuantumGateInverse
