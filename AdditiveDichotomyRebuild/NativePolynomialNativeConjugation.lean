import AdditiveDichotomyRebuild.NativeCircuitCleanBlock
import AdditiveDichotomyRebuild.NativeConjugationOperator

/-!
# Polynomial native clean families under actual native conjugation

The forward gate is exact. Its adjoint is approximated by a positive native
word with the fixed-library inverse polynomial. Composing these zero-auxiliary
blocks with the given clean family retains all endpoint phases and gives an
explicit polynomial resource bound.
-/
namespace AdditiveDichotomyRebuild.NativePolynomialNativeConjugation

open GateSemantics WeakCompressionBounds NativeFreshAncillaComposition
open NativePolynomialCleanControl NativeCircuitCleanBlock NativeConjugationOperator
open PositiveWordSubstitution EncodedNativeLieControls

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem conjugation_resource_bound (C d L e k x y : ℕ) (hk : 0 < k)
    (hx : x ≤ C * (2 * k) ^ d) (hy : y ≤ L * (2 * k) ^ e) :
    1 + x + y ≤ (C * 2 ^ d + L * 2 ^ e + 1) * k ^ max d e := by
  have hk' : 1 ≤ k := hk
  have h1 : 1 ≤ k ^ max d e := one_le_pow₀ hk'
  have hxd : x ≤ (C * 2 ^ d) * k ^ max d e := by
    calc
      x ≤ C * (2 * k) ^ d := hx
      _ = (C * 2 ^ d) * k ^ d := by rw [mul_pow, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (pow_le_pow_right₀ hk' (le_max_left _ _))
  have hye : y ≤ (L * 2 ^ e) * k ^ max d e := by
    calc
      y ≤ L * (2 * k) ^ e := hy
      _ = (L * 2 ^ e) * k ^ e := by rw [mul_pow, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (pow_le_pow_right₀ hk' (le_max_right _ _))
  nlinarith

/-- Exact positive forward application and positive inverse approximants
conjugate a bounded-time clean family at the unchanged physical width. -/
theorem polynomial_native_conjugation_family {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (A : Operator (Bits n))
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (T : ℝ) (C d : ℕ)
    (hF : PolynomialNativeCleanFamily G A T C d) :
    PolynomialNativeCleanFamily G (conjugate a A) T
      (C * 2 ^ d + libraryConstant G * 2 ^ libraryDegree G + 1)
      (max d (libraryDegree G)) := by
  intro t ht k hk
  obtain ⟨u, hu, hlu, hau⟩ := hF t ht (2 * k) (by omega)
  obtain ⟨v, hv, hlv, hav⟩ := exists_inverse_block a k hk
  let f := ofCircuit [a]
  have hf : f.Approximates (operator a) 0 := by
    simpa only [f, operator, evaluate_cons, evaluate_nil, one_mul]
      using ofCircuit_approximates [a]
  have hflow : ‖NormedSpace.exp (t • A)‖ ≤ 1 :=
    skew_exp_norm_le_one _ (real_smul_skewAdjoint A hA t)
  have he := (hf.mul hu hflow).mul hv (adjointOperator_norm_le_one a)
  have hbudget : (0 : ℝ) + 1 / ((2 * k : ℕ) : ℝ) + (1 / (k : ℝ)) / 2 =
      1 / (k : ℝ) := by
    push_cast
    ring
  refine ⟨(f.mul u).mul v, ?_, ?_, ?_⟩
  · rw [exp_conjugate]
    simpa only [hbudget, adjointOperator] using he
  · simp only [NativeBlock.mul_length]
    change 1 + u.length + v.length ≤ _
    exact conjugation_resource_bound C d (libraryConstant G) (libraryDegree G)
      k u.length v.length hk hlu hlv
  · simp only [NativeBlock.mul_auxiliary, hav]
    change 0 + u.auxiliary + 0 ≤ _
    have h := conjugation_resource_bound C d (libraryConstant G) (libraryDegree G)
      k u.auxiliary 0 hk hau (Nat.zero_le _)
    omega

/-- Actual native conjugation requires no inverse-gate or conjugated-family
premise: both are discharged by the positive inverse-word construction. -/
theorem polynomial_native_conjugation {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (A : Operator (Bits n))
    (hA : PolynomialNativeCleanGenerator G A) :
    PolynomialNativeCleanGenerator G (conjugate a A) := by
  refine ⟨conjugate_skewAdjoint a A hA.1, ?_⟩
  intro T hT
  obtain ⟨C, d, hF⟩ := hA.2 T hT
  exact ⟨_, _, polynomial_native_conjugation_family a A hA.1 T C d hF⟩

/-- The same closure in the manuscript's Hermitian-generator convention. -/
theorem polynomial_skew_nativeConjugate {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (A : QubitMatrix n)
    (hA : PolynomialNativeCleanGenerator G (skewOperator A)) :
    PolynomialNativeCleanGenerator G
      (skewOperator (a.matrix * A * a.matrix.conjTranspose)) := by
  rw [skewOperator_conjugate]
  exact polynomial_native_conjugation a (skewOperator A) hA

end
end AdditiveDichotomyRebuild.NativePolynomialNativeConjugation
