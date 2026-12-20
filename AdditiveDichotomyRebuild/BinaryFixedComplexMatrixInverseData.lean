import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixLinear
import AdditiveDichotomyRebuild.BinaryMixtureRatioMachine
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Exact fixed polynomial expressions for a complex integer matrix's
determinant and adjugate.  The finite permutation table is part of the
fixed program, and every rational arithmetic denominator is exactly one. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrixInverse

open BinaryComplexFixedPrecision (Numerator)
open BinaryComplexRationalArithmetic (Valid addData multiplyData)
open BinaryMixtureRatio (bareData rawValue)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] Matrix

abbrev RData := BinaryComplexRationalArithmetic.Data

inductive Expr (d : ℕ) where
  | constant (a : Numerator)
  | entry (i j : Fin d)
  | add (a b : Expr d)
  | multiply (a b : Expr d)

def evalData {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) : Expr d → RData
  | .constant a => bareData a
  | .entry i j => bareData (A i j)
  | .add a b => addData (evalData A a) (evalData A b)
  | .multiply a b => multiplyData (evalData A a) (evalData A b)

def evalComplex {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Expr d → ℂ
  | .constant a => rawValue a
  | .entry i j => A i j
  | .add a b => evalComplex A a + evalComplex A b
  | .multiply a b => evalComplex A a * evalComplex A b

def rawMatrixValue {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) :
    Matrix (Fin d) (Fin d) ℂ := fun i j => rawValue (A i j)

theorem evalData_den {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (e : Expr d) :
    (evalData A e).2.2 = 1 := by
  induction e with
  | constant a => rfl
  | entry i j => rfl
  | add a b ha hb => simp only [evalData, addData, ha, hb, mul_one]
  | multiply a b ha hb => simp only [evalData, multiplyData, ha, hb, mul_one]

theorem evalData_valid {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (e : Expr d) :
    Valid (evalData A e) := by
  unfold Valid
  rw [evalData_den]
  norm_num

theorem evalData_value {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (e : Expr d) :
    BinaryComplexRationalArithmetic.value (evalData A e) = evalComplex (rawMatrixValue A) e := by
  induction e with
  | constant a => rfl
  | entry i j => rfl
  | add a b ha hb =>
    rw [evalData, BinaryComplexRationalArithmetic.value_addData
      (evalData_valid A a) (evalData_valid A b), ha, hb]
    rfl
  | multiply a b ha hb =>
    rw [evalData, BinaryComplexRationalArithmetic.value_multiplyData
      (evalData_valid A a) (evalData_valid A b), ha, hb]
    rfl

theorem rawValue_real (z : ℤ) : rawValue (z, 0) = (z : ℂ) := by
  simp [rawValue, bareData, BinaryComplexRationalArithmetic.value]

def sumExpr {d : ℕ} : List (Expr d) → Expr d
  | [] => .constant (0, 0)
  | e :: es => .add e (sumExpr es)

def prodExpr {d : ℕ} : List (Expr d) → Expr d
  | [] => .constant (1, 0)
  | e :: es => .multiply e (prodExpr es)

theorem evalComplex_sumExpr {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (es : List (Expr d)) :
    evalComplex A (sumExpr es) = (es.map (evalComplex A)).sum := by
  induction es with
  | nil => simp [sumExpr, evalComplex, rawValue_real]
  | cons e es ih => simp only [sumExpr, evalComplex, List.map_cons, List.sum_cons, ih]

theorem evalComplex_prodExpr {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (es : List (Expr d)) :
    evalComplex A (prodExpr es) = (es.map (evalComplex A)).prod := by
  induction es with
  | nil => simp [prodExpr, evalComplex, rawValue_real]
  | cons e es ih => simp only [prodExpr, evalComplex, List.map_cons, List.prod_cons, ih]

def detExprOf {d : ℕ} (E : Matrix (Fin d) (Fin d) (Expr d)) : Expr d :=
  sumExpr ((Finset.univ : Finset (Equiv.Perm (Fin d))).toList.map fun σ =>
    .multiply (.constant ((Equiv.Perm.sign σ : ℤ), 0))
      (prodExpr (List.ofFn fun i => E (σ i) i)))

theorem evalComplex_detExprOf {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (E : Matrix (Fin d) (Fin d) (Expr d)) :
    evalComplex A (detExprOf E) = Matrix.det (fun i j => evalComplex A (E i j)) := by
  unfold detExprOf
  rw [evalComplex_sumExpr, List.map_map]
  simp only [Function.comp_def, evalComplex, evalComplex_prodExpr, rawValue_real,
    List.map_ofFn, List.prod_ofFn]
  rw [Finset.sum_map_toList, Matrix.det_apply']

def detExpr (d : ℕ) : Expr d := detExprOf (fun i j => .entry i j)

def adjExpr {d : ℕ} (i j : Fin d) : Expr d :=
  detExprOf (Matrix.updateRow (fun a b => Expr.entry a b) j
    (fun b => if b = i then Expr.constant (1, 0) else Expr.constant (0, 0)))

theorem evalComplex_detExpr {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    evalComplex A (detExpr d) = A.det := by
  rw [detExpr, evalComplex_detExprOf]
  rfl

theorem evalComplex_adjExpr {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    evalComplex A (adjExpr i j) = A.adjugate i j := by
  rw [adjExpr, evalComplex_detExprOf, Matrix.adjugate_apply]
  apply congrArg Matrix.det
  ext a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    by_cases hb : b = i
    · subst b
      simp [evalComplex, rawValue_real]
    · simp [evalComplex, rawValue_real, hb]
  · simp only [Matrix.updateRow_ne ha, evalComplex]

def detData {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) : RData := evalData A (detExpr d)
def adjData {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (i j : Fin d) : RData :=
  evalData A (adjExpr i j)

theorem detData_den {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) : (detData A).2.2 = 1 :=
  evalData_den A _

theorem adjData_den {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (i j : Fin d) :
    (adjData A i j).2.2 = 1 := evalData_den A _

theorem detData_value {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) :
    BinaryComplexRationalArithmetic.value (detData A) = (rawMatrixValue A).det := by
  rw [detData, evalData_value, evalComplex_detExpr]

theorem adjData_value {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (i j : Fin d) :
    BinaryComplexRationalArithmetic.value (adjData A i j) = (rawMatrixValue A).adjugate i j := by
  rw [adjData, evalData_value, evalComplex_adjExpr]

theorem value_eq_rawValue_of_den_one (a : RData) (ha : a.2.2 = 1) :
    BinaryComplexRationalArithmetic.value a = rawValue (a.1, a.2.1) := by
  simp only [BinaryComplexRationalArithmetic.value, rawValue, bareData, ha,
    Nat.cast_one, div_one]

theorem rawValue_mul_integer (a : Numerator) (z : ℤ) :
    rawValue (a.1 * z, a.2 * z) = (z : ℂ) * rawValue a := by
  simp only [rawValue, bareData, BinaryComplexRationalArithmetic.value, Nat.cast_one,
    div_one, Int.cast_mul]
  ring

def inverseDenominator {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) : ℕ :=
  ((detData A).1 ^ 2 + (detData A).2.1 ^ 2).natAbs

def inverseNumerator {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (m : ℕ) (i j : Fin d) :
    Numerator :=
  let z := multiplyData (adjData A i j) (BinaryComplexRationalArithmetic.conjugateData (detData A))
  (z.1 * (2 : ℤ) ^ m, z.2.1 * (2 : ℤ) ^ m)

theorem pair_square_norm (a : Numerator) :
    ((a.1 ^ 2 + a.2 ^ 2).natAbs : ℝ) = ‖rawValue a‖ ^ 2 := by
  have hn : 0 ≤ a.1 ^ 2 + a.2 ^ 2 := by positivity
  have hi : (((a.1 ^ 2 + a.2 ^ 2).natAbs : ℕ) : ℤ) = a.1 ^ 2 + a.2 ^ 2 := by
    rw [Int.natCast_natAbs, abs_of_nonneg hn]
  have hr := congrArg (fun z : ℤ => (z : ℝ)) hi
  rw [Complex.sq_norm]
  simpa only [Int.cast_natCast, Int.cast_add, Int.cast_pow,
    Complex.normSq_apply, BinaryMixtureRatio.rawValue_re, BinaryMixtureRatio.rawValue_im,
    ← pow_two] using hr

theorem inverseDenominator_norm {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) :
    (inverseDenominator A : ℝ) = ‖(rawMatrixValue A).det‖ ^ 2 := by
  rw [← detData_value A, value_eq_rawValue_of_den_one _ (detData_den A)]
  exact pair_square_norm ((detData A).1, (detData A).2.1)

theorem inverseDenominator_eq_zero_iff {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) :
    inverseDenominator A = 0 ↔ (rawMatrixValue A).det = 0 := by
  constructor
  · intro h
    have hs : ‖(rawMatrixValue A).det‖ ^ 2 = 0 := by
      rw [← inverseDenominator_norm, h]
      norm_num
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · intro h
    have hs : (inverseDenominator A : ℝ) = 0 := by
      rw [inverseDenominator_norm, h]
      simp
    exact_mod_cast hs

theorem inverseNumerator_rawValue {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (m : ℕ)
    (i j : Fin d) :
    rawValue (inverseNumerator A m i j) =
      (2 : ℂ) ^ m * ((rawMatrixValue A).adjugate i j * star ((rawMatrixValue A).det)) := by
  let z := multiplyData (adjData A i j)
    (BinaryComplexRationalArithmetic.conjugateData (detData A))
  have hz : z.2.2 = 1 := by
    simp only [z, multiplyData, BinaryComplexRationalArithmetic.conjugateData,
      detData_den, adjData_den, mul_one]
  change rawValue (z.1 * (2 : ℤ) ^ m, z.2.1 * (2 : ℤ) ^ m) = _
  rw [rawValue_mul_integer (z.1, z.2.1) ((2 : ℤ) ^ m),
    ← value_eq_rawValue_of_den_one z hz]
  rw [show z = multiplyData (adjData A i j)
    (BinaryComplexRationalArithmetic.conjugateData (detData A)) from rfl,
    BinaryComplexRationalArithmetic.value_multiplyData (a := adjData A i j)
      (b := BinaryComplexRationalArithmetic.conjugateData (detData A))
      (evalData_valid A (adjExpr i j))
      (BinaryComplexRationalArithmetic.conjugateData_valid (evalData_valid A (detExpr d))),
    BinaryComplexRationalArithmetic.value_conjugateData, adjData_value, detData_value]
  simp only [Int.cast_pow, Int.cast_ofNat]
  rfl

theorem rationalPairValue_eq_div (a : Numerator) (q : ℕ) :
    ProductSimulationError.rationalPairValue a q = rawValue a / (q : ℂ) := by
  change _ = rawValue a / ((q : ℝ) : ℂ)
  apply Complex.ext <;>
    simp only [ProductSimulationError.rationalPairValue_re, ProductSimulationError.rationalPairValue_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im,
      BinaryMixtureRatio.rawValue_re, BinaryMixtureRatio.rawValue_im]

/-- Exact rational adjugate-over-determinant semantics, before any final
dyadic rounding. The sole nonzero premise is the actual integer test. -/
theorem inverseQuotient_value {d : ℕ} (A : BinaryFixedComplexMatrix.Data d) (m : ℕ)
    (i j : Fin d) (hden : 0 < inverseDenominator A) :
    ProductSimulationError.rationalPairValue (inverseNumerator A m i j) (inverseDenominator A) =
      (2 : ℂ) ^ m * (rawMatrixValue A).adjugate i j / (rawMatrixValue A).det := by
  have hD : (rawMatrixValue A).det ≠ 0 := by
    intro h
    exact (Nat.ne_of_gt hden) ((inverseDenominator_eq_zero_iff A).mpr h)
  have hstar : star ((rawMatrixValue A).det) ≠ 0 := star_ne_zero.mpr hD
  have hcast : (inverseDenominator A : ℂ) =
      (rawMatrixValue A).det * star ((rawMatrixValue A).det) := by
    change (inverseDenominator A : ℂ) =
      (rawMatrixValue A).det * (starRingEnd ℂ) ((rawMatrixValue A).det)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast inverseDenominator_norm A
  rw [rationalPairValue_eq_div, inverseNumerator_rawValue, hcast]
  field_simp

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrixInverse
