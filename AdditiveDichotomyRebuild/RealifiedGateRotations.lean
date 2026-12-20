import AdditiveDichotomyRebuild.Realification
import AdditiveDichotomyRebuild.MainDichotomySpecification
import AdditiveDichotomyRebuild.PlaneRotationCore

/-!
# Plane rotations for the realified H, T, and CNOT gates

Two ordered data bits and a shared phase rebit give an eight-dimensional real
space. H and T act on the first data bit and leave the second unchanged. CNOT
uses the first bit as control and the second as target.

Each certificate expresses a realified gate from `MainDichotomySpecification`
as a finite product of plane rotations through rational multiples of π.
Native synthesis and its running time are outside the scope of these
identities.
-/
namespace AdditiveDichotomyRebuild.RealifiedGateRotations
open GateSemantics MainDichotomySpecification PlaneRotationCore Realification
open scoped BigOperators Matrix
noncomputable section

abbrev Basis := (Bit × Bit) × Bool

/-- Lexicographic data,data,phase ordering; phase false precedes phase true. -/
def basis : Fin 8 → Basis :=
  ![((0, 0), false), ((0, 0), true), ((0, 1), false), ((0, 1), true),
    ((1, 0), false), ((1, 0), true), ((1, 1), false), ((1, 1), true)]

theorem basis_bijective : Function.Bijective basis := by decide

def basisEquiv : Fin 8 ≃ Basis := Equiv.ofBijective basis basis_bijective

/-- Identity padding on the second data qubit. -/
def paddedUnary (U : UnaryMatrix) : Matrix (Bit × Bit) (Bit × Bit) ℂ :=
  fun y x => if y.2 = x.2 then U y.1 x.1 else 0

def realH : Matrix (Fin 8) (Fin 8) ℝ :=
  (realify (paddedUnary unaryH)).submatrix basis basis

def realT : Matrix (Fin 8) (Fin 8) ℝ :=
  (realify (paddedUnary unaryT)).submatrix basis basis

def realCNOT : Matrix (Fin 8) (Fin 8) ℝ :=
  (realify pairCNOT).submatrix basis basis

/-- Literal connection to reference gate symbol 0, including its qubit index. -/
theorem paddedH_reference (y x : Bit × Bit) :
    paddedUnary unaryH y x = if y.2 = x.2 then
      standardMatrix 0 (oneBitEquiv.symm y.1) (oneBitEquiv.symm x.1) else 0 := rfl

/-- Literal connection to reference gate symbol 1. -/
theorem paddedT_reference (y x : Bit × Bit) :
    paddedUnary unaryT y x = if y.2 = x.2 then
      standardMatrix 1 (oneBitEquiv.symm y.1) (oneBitEquiv.symm x.1) else 0 := rfl

/-- Ordered reference gate symbol 2 uses exactly this pair-CNOT convention. -/
theorem CNOT_reference (y x : Bit × Bit) :
    pairCNOT y x = standardMatrix 2 (twoBitEquiv.symm y) (twoBitEquiv.symm x) := by
  change pairCNOT y x =
    pairCNOT (twoBitEquiv (twoBitEquiv.symm y)) (twoBitEquiv (twoBitEquiv.symm x))
  simp

private theorem invSqrtTwo_re : invSqrtTwo.re = Real.sqrt 2 / 2 := by
  simp only [invSqrtTwo, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp
  nlinarith

private theorem invSqrtTwo_im : invSqrtTwo.im = 0 := by
  simp [invSqrtTwo, ← Complex.ofReal_inv]

/-- H requires six rotations. All angles are rational multiples of pi. -/
def hRotations : List (Matrix (Fin 8) (Fin 8) ℝ) :=
  [rotation 4 5 Real.pi, rotation 6 7 Real.pi,
    rotation 3 7 (-(Real.pi / 4)), rotation 2 6 (-(Real.pi / 4)),
    rotation 1 5 (-(Real.pi / 4)), rotation 0 4 (-(Real.pi / 4))]

/-- T is two disjoint negative-quarter-turn planes on the common phase bit. -/
def tRotations : List (Matrix (Fin 8) (Fin 8) ℝ) :=
  [rotation 6 7 (-(Real.pi / 4)), rotation 4 5 (-(Real.pi / 4))]

/-- Two swaps have even parity: their two negative signs form one pi plane. -/
def cnotRotations : List (Matrix (Fin 8) (Fin 8) ℝ) :=
  [rotation 6 7 Real.pi, rotation 5 7 (-(Real.pi / 2)),
    rotation 4 6 (-(Real.pi / 2))]

/-- Exact equality with the checked standard Hadamard, padded then realified. -/
theorem h_certificate : evaluateMatrices hRotations = realH := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hRotations, evaluateMatrices, mul_assoc, rotation_mul_apply] <;>
    norm_num [PlaneRotationCore.rotation, PlaneRotationCore.embed, realH, realify, paddedUnary, basis, unaryH,
      invSqrtTwo_re, invSqrtTwo_im, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Exact equality with the checked standard T, on the one shared phase rebit. -/
theorem t_certificate : evaluateMatrices tRotations = realT := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tRotations, evaluateMatrices, mul_assoc, rotation_mul_apply] <;>
    norm_num [PlaneRotationCore.rotation, PlaneRotationCore.embed, realT, realify, paddedUnary, basis, unaryT,
      Complex.mul_re, Complex.mul_im, invSqrtTwo_re, invSqrtTwo_im,
      Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Exact equality with the checked standard ordered-control/target CNOT. -/
theorem cnot_certificate : evaluateMatrices cnotRotations = realCNOT := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cnotRotations, evaluateMatrices, mul_assoc, rotation_mul_apply] <;>
    norm_num [PlaneRotationCore.rotation, PlaneRotationCore.embed, realCNOT, realify, basis, pairCNOT, flipBit]

/-- A concrete finite description of one plane exponential at a rational-pi angle. -/
structure RationalPlaneStep where
  first : Fin 8
  second : Fin 8
  distinct : first ≠ second
  angle : ℚ

def RationalPlaneStep.matrix (s : RationalPlaneStep) : Matrix (Fin 8) (Fin 8) ℝ :=
  NormedSpace.exp (((s.angle : ℝ) * Real.pi) • generator s.first s.second)

def hProgram : List RationalPlaneStep :=
  [⟨4, 5, by decide, 1⟩, ⟨6, 7, by decide, 1⟩,
    ⟨3, 7, by decide, -1 / 4⟩, ⟨2, 6, by decide, -1 / 4⟩,
    ⟨1, 5, by decide, -1 / 4⟩, ⟨0, 4, by decide, -1 / 4⟩]

def tProgram : List RationalPlaneStep :=
  [⟨6, 7, by decide, -1 / 4⟩, ⟨4, 5, by decide, -1 / 4⟩]

def cnotProgram : List RationalPlaneStep :=
  [⟨6, 7, by decide, 1⟩, ⟨5, 7, by decide, -1 / 2⟩,
    ⟨4, 6, by decide, -1 / 2⟩]

theorem program_lengths : hProgram.length = 6 ∧ tProgram.length = 2 ∧
    cnotProgram.length = 3 := by decide

theorem step_matrix (s : RationalPlaneStep) :
    s.matrix = rotation s.first s.second ((s.angle : ℝ) * Real.pi) :=
  exp_generator s.first s.second s.distinct _

private theorem quarter_angle : (-1 / 4 : ℝ) * Real.pi = -(Real.pi / 4) := by ring
private theorem half_angle : (-1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) := by ring

theorem h_program_certificate : evaluateMatrices (hProgram.map RationalPlaneStep.matrix) = realH := by
  simpa [hProgram, step_matrix, hRotations, quarter_angle] using h_certificate

theorem t_program_certificate : evaluateMatrices (tProgram.map RationalPlaneStep.matrix) = realT := by
  simpa [tProgram, step_matrix, tRotations, quarter_angle] using t_certificate

theorem cnot_program_certificate :
    evaluateMatrices (cnotProgram.map RationalPlaneStep.matrix) = realCNOT := by
  simpa [cnotProgram, step_matrix, cnotRotations, half_angle] using cnot_certificate

end
end AdditiveDichotomyRebuild.RealifiedGateRotations
