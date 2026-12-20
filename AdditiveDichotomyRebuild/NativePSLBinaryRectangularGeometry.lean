import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSLOddHigherWeights
import CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis

/-! The two-row radical in the standard binary special linear group,
with the literal left and right Levi action on its character matrices. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix Module
open scoped MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev BinaryTail (m : ℕ) := Fin m → ZMod 2
abbrev BinaryRectangle (m : ℕ) := Matrix (Fin 2) (Fin m) (ZMod 2)

private def rectangleReindex (m : ℕ) : Fin 2 ⊕ Fin m ≃ Fin (m+2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))

private def rectangleBlock (m : ℕ) :=
  Matrix.reindexAlgEquiv (ZMod 2) (ZMod 2) (rectangleReindex m)

/-- The additive group of the two-row parabolic radical. -/
def slRectangle {m : ℕ} (x : BinaryRectangle m) : SL(m+2,ZMod 2) :=
  ⟨rectangleBlock m (Matrix.fromBlocks 1 x 0 1), by
    unfold rectangleBlock
    rw [Matrix.coe_reindexAlgEquiv,Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁]
    simp⟩

@[simp] theorem slRectangle_zero {m : ℕ} : slRectangle (0 : BinaryRectangle m) = 1 := by
  apply Subtype.ext
  change rectangleBlock m _ = 1
  rw [Matrix.fromBlocks_one,map_one]

theorem slRectangle_add {m : ℕ} (x y : BinaryRectangle m) :
    slRectangle (x+y) = slRectangle x * slRectangle y := by
  apply Subtype.ext
  change rectangleBlock m _ = rectangleBlock m _ * rectangleBlock m _
  rw [← map_mul,Matrix.fromBlocks_multiply]
  simp [add_comm]

theorem slRectangle_injective {m : ℕ} : Function.Injective (slRectangle (m := m)) := by
  intro x y h
  have hxy := (rectangleBlock m).injective (congrArg Subtype.val h)
  exact congrArg Matrix.toBlocks₁₂ hxy

/-- The top-left part of the Levi. -/
def slRectangleLeft (m : ℕ) (P : SL(2,ZMod 2)) : SL(m+2,ZMod 2) :=
  ⟨rectangleBlock m (Matrix.fromBlocks (P : Matrix _ _ _) 0 0 1), by
    unfold rectangleBlock
    rw [Matrix.coe_reindexAlgEquiv,Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁]
    simp⟩

/-- The bottom-right part of the Levi. -/
def slRectangleRight {m : ℕ} (A : SL(m,ZMod 2)) : SL(m+2,ZMod 2) :=
  ⟨rectangleBlock m (Matrix.fromBlocks 1 0 0 (A : Matrix _ _ _)), by
    unfold rectangleBlock
    rw [Matrix.coe_reindexAlgEquiv,Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁]
    simp⟩

theorem slRectangle_mul_left {m : ℕ} (x : BinaryRectangle m) (P : SL(2,ZMod 2)) :
    slRectangle x * slRectangleLeft m P =
      slRectangleLeft m P * slRectangle ((↑(P⁻¹) : Matrix _ _ _) * x) := by
  have hP : (P : Matrix (Fin 2) (Fin 2) (ZMod 2)) *
      ((P⁻¹ : SL(2,ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one]
  apply Subtype.ext
  change rectangleBlock m _ * rectangleBlock m _ = rectangleBlock m _ * rectangleBlock m _
  rw [← map_mul,← map_mul,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,
    add_zero,zero_add,← Matrix.mul_assoc,hP]

theorem slRectangle_mul_right {m : ℕ} (x : BinaryRectangle m) (A : SL(m,ZMod 2)) :
    slRectangle x * slRectangleRight A =
      slRectangleRight A * slRectangle (x * (A : Matrix _ _ _)) := by
  apply Subtype.ext
  change rectangleBlock m _ * rectangleBlock m _ = rectangleBlock m _ * rectangleBlock m _
  rw [← map_mul,← map_mul,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  simp

/-- The character pairing on the radical and its dual. -/
def rectanglePairing {m : ℕ} (x w : BinaryRectangle m) : ZMod 2 :=
  Matrix.trace (x*w.transpose)

theorem rectanglePairing_add_left {m : ℕ} (x y w : BinaryRectangle m) :
    rectanglePairing (x+y) w = rectanglePairing x w + rectanglePairing y w := by
  unfold rectanglePairing
  rw [Matrix.add_mul,Matrix.trace_add]

@[simp] theorem rectanglePairing_single {m : ℕ} (i : Fin 2) (j : Fin m)
    (w : BinaryRectangle m) :
    rectanglePairing (Matrix.single i j 1) w = w i j := by
  change (Matrix.single i j (1 : ZMod 2) * w.transpose).trace = w i j
  simpa only [one_smul,Matrix.transpose_apply] using
    (Matrix.trace_single_mul i j (1 : ZMod 2) w.transpose)

theorem rectanglePairing_leftLevi {m : ℕ} (x w : BinaryRectangle m)
    (P : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    rectanglePairing (P*x) w = rectanglePairing x (P.transpose*w) := by
  unfold rectanglePairing
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,← Matrix.mul_assoc]
  exact (Matrix.trace_mul_cycle x w.transpose P).symm

theorem rectanglePairing_rightLevi {m : ℕ} (x w : BinaryRectangle m)
    (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    rectanglePairing (x*A) w = rectanglePairing x (w*A.transpose) := by
  unfold rectanglePairing
  rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  exact congrArg Matrix.trace (Matrix.mul_assoc x A w.transpose)

/-- Specify a character by its two row vectors. -/
def rectangleRows {m : ℕ} (u v : BinaryTail m) : BinaryRectangle m := ![u,v]

@[simp] theorem rectangleRows_zero {m : ℕ} (u v : BinaryTail m) : rectangleRows u v 0 = u := rfl
@[simp] theorem rectangleRows_one {m : ℕ} (u v : BinaryTail m) : rectangleRows u v 1 = v := rfl

theorem rectangleRows_eta {m : ℕ} (w : BinaryRectangle m) :
    rectangleRows (w 0) (w 1) = w := by
  ext i j
  fin_cases i <;> rfl

theorem rectangleRows_right {m : ℕ} (u v : BinaryTail m)
    (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    rectangleRows u v * A.transpose = rectangleRows (A *ᵥ u) (A *ᵥ v) := by
  ext i j
  have h := congrFun (Matrix.vecMul_transpose A (rectangleRows u v i)) j
  fin_cases i <;> exact h

/-- Real matrices for the row swap and the elementary shear. -/
def slRectangleSwap : SL(2,ZMod 2) :=
  ⟨!![0,1;1,0], by rw [Matrix.det_fin_two]; decide⟩

def slRectangleShear : SL(2,ZMod 2) :=
  ⟨!![1,0;1,1], by rw [Matrix.det_fin_two]; decide⟩

theorem rectangleRows_swap {m : ℕ} (u v : BinaryTail m) :
    Matrix.transpose (↑slRectangleSwap : Matrix _ _ _) * rectangleRows u v =
      rectangleRows v u := by
  ext i j
  fin_cases i <;> simp [slRectangleSwap,Matrix.mul_apply,Fin.sum_univ_two]

theorem rectangleRows_shear {m : ℕ} (u v : BinaryTail m) :
    Matrix.transpose (↑slRectangleShear : Matrix _ _ _) * rectangleRows u v =
      rectangleRows (u+v) v := by
  ext i j
  fin_cases i <;> simp [slRectangleShear,Matrix.mul_apply,Fin.sum_univ_two]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
