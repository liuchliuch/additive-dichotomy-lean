import AdditiveDichotomyRebuild.BinaryHomogeneousPolynomialSpecification
import AdditiveDichotomyRebuild.Reconstruction.AlgebraicBisectionBits

/-! Shared-denominator states for actual binary algebraic bisection. The
homogeneous integer sign test agrees with the existing rational algorithm
when the common denominator is positive. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicBisection

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryIntegerPolynomial (partsValue_integerCodec_put)
open BinaryHomogeneousPolynomial
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits

abbrev State := SharedDenominator

def encodeState (s : State) : Binary :=
  integerCodec.put s.left ++ (integerCodec.put s.right ++ integerCodec.put s.denominator)

def decodeState (bits : Binary) : State :=
  ⟨partsValue bits, partsValue (afterInteger bits), partsValue (afterInteger (afterInteger bits))⟩

@[simp] theorem partsValue_put_append (z : ℤ) (tail : Binary) :
    partsValue (integerCodec.put z ++ tail) = z :=
  (integerCodec_get_parts _ tail z (integerCodec.get_put z tail)).1

@[simp] theorem afterInteger_put_append (z : ℤ) (tail : Binary) :
    afterInteger (integerCodec.put z ++ tail) = tail :=
  (integerCodec_get_parts _ tail z (integerCodec.get_put z tail)).2

@[simp] theorem afterInteger_put (z : ℤ) : afterInteger (integerCodec.put z) = [] := by
  simpa using afterInteger_put_append z []

@[simp] theorem decodeState_encodeState (s : State) : decodeState (encodeState s) = s := by
  cases s
  simp only [decodeState, encodeState, partsValue_put_append, afterInteger_put_append,
    partsValue_integerCodec_put]

theorem decodeState_accepted (bits leftTail rightTail suffix : Binary) (s : State)
    (hl : integerCodec.get bits = some (s.left, leftTail))
    (hr : integerCodec.get leftTail = some (s.right, rightTail))
    (hd : integerCodec.get rightTail = some (s.denominator, suffix)) :
    decodeState bits = s := by
  have hl' := integerCodec_get_parts bits leftTail s.left hl
  have hr' := integerCodec_get_parts leftTail rightTail s.right hr
  have hd' := integerCodec_get_parts rightTail suffix s.denominator hd
  cases s
  simp only [decodeState, hl'.1, hl'.2, hr'.1, hr'.2, hd'.1]

theorem integerCodec_length (z : ℤ) :
    (integerCodec.put z).length = 2 * (encodeNat z.natAbs).length + 4 := by
  simp [integerCodec_put, BinaryNaturalPower.pack]
  omega

theorem encodeState_length (s : State) :
    (encodeState s).length = 2 * (encodeNat s.left.natAbs).length +
      2 * (encodeNat s.right.natAbs).length + 2 * (encodeNat s.denominator.natAbs).length + 12 := by
  simp only [encodeState, List.length_append, integerCodec_length]
  omega

def branchStep (branch : Bool) (s : State) : State :=
  if branch then ⟨s.left + s.right, 2 * s.right, 2 * s.denominator⟩
  else ⟨2 * s.left, s.left + s.right, 2 * s.denominator⟩

def branchFlag (coeffs : List ℤ) (s : State) : ℤ :=
  if homogeneousValue coeffs (s.left + s.right) (2 * s.denominator) ≤ 0 then 1 else 0

def nextState (coeffs : List ℤ) (s : State) : State :=
  branchStep (decide (homogeneousValue coeffs (s.left + s.right) (2 * s.denominator) ≤ 0)) s

theorem branchFlag_zero_or_one (coeffs : List ℤ) (s : State) :
    branchFlag coeffs s = 0 ∨ branchFlag coeffs s = 1 := by
  unfold branchFlag
  split_ifs <;> simp

theorem nextState_formula (coeffs : List ℤ) (s : State) :
    nextState coeffs s =
      ⟨2 * s.left + branchFlag coeffs s * (s.right - s.left),
       s.left + s.right + branchFlag coeffs s * (s.right - s.left), 2 * s.denominator⟩ := by
  by_cases h : homogeneousValue coeffs (s.left + s.right) (2 * s.denominator) ≤ 0
  · simp only [nextState, branchStep, branchFlag, h, decide_true, ite_true]
    congr 1 <;> ring
  · simp [nextState, branchStep, branchFlag, h]

theorem branchStep_fits (branch : Bool) {s : State} {b : ℕ} (h : fitsState b s) :
    fitsState (b + 1) (branchStep branch s) := by
  obtain ⟨hl, hr, hd⟩ := h
  cases branch
  · exact ⟨fits_double hl, fits_add hl hr, fits_double hd⟩
  · exact ⟨fits_add hl hr, fits_double hr, fits_double hd⟩

theorem nextState_fits (coeffs : List ℤ) {s : State} {b : ℕ} (h : fitsState b s) :
    fitsState (b + 1) (nextState coeffs s) := branchStep_fits _ h

@[simp] theorem nextState_denominator (coeffs : List ℤ) (s : State) :
    (nextState coeffs s).denominator = 2 * s.denominator := by
  rw [nextState_formula]

theorem nextState_eq_stepZ (coeffs : List ℤ) (s : State) (hd : 0 < s.denominator) :
    nextState coeffs s = stepZ (coeffs.map (fun c : ℤ => (c : ℚ))) s := by
  have h := homogeneousValue_nonpos_iff coeffs (s.left + s.right) (2 * s.denominator) (by omega)
  rw [← midpoint_representation s] at h
  simp only [nextState, branchStep, decide_eq_true_eq, h, stepZ]

end AdditiveDichotomyRebuild.BinaryAlgebraicBisection
