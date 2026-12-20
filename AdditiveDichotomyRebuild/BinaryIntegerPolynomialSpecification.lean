import AdditiveDichotomyRebuild.BinaryIntegerArithmetic

/-!
# Fixed integer coefficient lists and Horner semantics

Coefficients are stored in ascending degree order: `[c₀,c₁,...]` denotes
`c₀ + x * (c₁ + x * ...)`. The polynomial is an actual `Polynomial ℤ`,
and its evaluation is proved equal to the literal integer Horner fold.
-/
namespace AdditiveDichotomyRebuild.BinaryIntegerPolynomial

open ComputationalBitModel BinaryIntegerArithmetic

noncomputable def coefficientPolynomial : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * coefficientPolynomial cs

def hornerValue (coeffs : List ℤ) (x : ℤ) : ℤ :=
  coeffs.foldr (fun c accumulator => c + x * accumulator) 0

@[simp] theorem eval_coefficientPolynomial (coeffs : List ℤ) (x : ℤ) :
    (coefficientPolynomial coeffs).eval x = hornerValue coeffs x := by
  induction coeffs with
  | nil => simp [coefficientPolynomial, hornerValue]
  | cons c cs ih => simp [coefficientPolynomial, ih, hornerValue]

@[simp] theorem partsValue_integerCodec_put (z : ℤ) : partsValue (integerCodec.put z) = z :=
  (integerCodec_get_parts (integerCodec.put z) [] z (by simpa using integerCodec.get_put z [])).1

end AdditiveDichotomyRebuild.BinaryIntegerPolynomial
