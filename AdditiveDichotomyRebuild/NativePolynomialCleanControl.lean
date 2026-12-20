import AdditiveDichotomyRebuild.NativeCleanLieRealization
import AdditiveDichotomyRebuild.AdmissibleLieClosureBudgets
import AdditiveDichotomyRebuild.PositiveNativeCleanApproximation

/-!
# Polynomial mathematical families of actual positive native clean controls

This module closes the sum and Lie-bracket construction at the actual native
circuit-list level. Primitive bounded-time clean families are the only
simulation hypotheses. Output words, all endpoint bits, fresh auxiliary
counts, explicit accuracy allocation, repetition counts and fixed polynomial
length bounds are proved. Every output gate belongs to the original library.

`PolynomialNativeCleanGenerator` is deliberately a mathematical family
property, not the source's encoded effective compiler: efficient computable
entries, certified finite-precision search, and deterministic bit-runtime
remain separate. It does not assume the desired sum/bracket family, local
Taylor bounds, unknown-phase coherent controls, or any postselection divisor.
-/
namespace AdditiveDichotomyRebuild.NativePolynomialCleanControl

open GateSemantics WeakCompressionBounds GroupCommutatorBounds LieProductFormulaBounds
  NativeFreshAncillaComposition AdmissibleLieClosureBudgets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {G : GateLibrary} {n : ℕ}

/-- Actual positive native implementations, at both signs of bounded time,
with the same polynomial controlling both gate count and auxiliary qubits. -/
def PolynomialNativeCleanFamily (G : GateLibrary) (A : Operator (Bits n))
    (T : ℝ) (C d : ℕ) : Prop :=
  ∀ (t : ℝ), |t| ≤ T → ∀ (k : ℕ), 0 < k → ∃ u : NativeBlock G n,
    u.Approximates (NormedSpace.exp (t • A)) (1 / (k : ℝ)) ∧
    u.length ≤ C * k ^ d ∧ u.auxiliary ≤ C * k ^ d

/-- A source-facing mathematical admissibility property, with every bounded
interval included. No encoded algorithm or runtime is hidden in this name. -/
def PolynomialNativeCleanGenerator (G : GateLibrary) (A : Operator (Bits n)) : Prop :=
  A ∈ skewAdjoint (Operator (Bits n)) ∧
    ∀ T : ℝ, 0 ≤ T → ∃ C d : ℕ, PolynomialNativeCleanFamily G A T C d

/-- A weaker requested tolerance does not change the native witness word. -/
theorem approximates_mono {u : NativeBlock G n} {V : Operator (Bits n)} {ε η : ℝ}
    (h : u.Approximates V ε) (he : ε ≤ η) : u.Approximates V η := by
  obtain ⟨ζ, hζ, herr⟩ := h
  exact ⟨ζ, hζ, herr.trans he⟩

/-- Put two different fixed primitive polynomials under one common budget. -/
theorem family_mono {A : Operator (Bits n)} {T : ℝ} {C d C' d' : ℕ}
    (h : PolynomialNativeCleanFamily G A T C d) (hC : C ≤ C') (hd : d ≤ d') :
    PolynomialNativeCleanFamily G A T C' d' := by
  intro t ht k hk
  obtain ⟨u, he, hl, ha⟩ := h t ht k hk
  have hp : C * k ^ d ≤ C' * k ^ d' :=
    Nat.mul_le_mul hC (pow_le_pow_right₀ (show 1 ≤ k by omega) hd)
  exact ⟨u, he, hl.trans hp, ha.trans hp⟩

/-- The same explicit polynomial bounds either gate count or fresh qubits. -/
theorem sum_resource_bound (c C d k x y : ℕ)
    (hx : x ≤ C * (4 * (c * k) * k) ^ d)
    (hy : y ≤ C * (4 * (c * k) * k) ^ d) :
    (c * k) * (x + y) ≤ (2 * c * C * (4 * c) ^ d) * k ^ (2 * d + 1) := by
  exact (Nat.mul_le_mul_left (c * k) (Nat.add_le_add hx hy)).trans_eq
    (sum_polynomial_word_budget c C d k)

/-- Four source calls with inverse accuracy 8ck³ give degree 3d+2. -/
theorem bracket_resource_bound (c C d k x y z w : ℕ)
    (hx : x ≤ C * (8 * (c * k ^ 2) * k) ^ d)
    (hy : y ≤ C * (8 * (c * k ^ 2) * k) ^ d)
    (hz : z ≤ C * (8 * (c * k ^ 2) * k) ^ d)
    (hw : w ≤ C * (8 * (c * k ^ 2) * k) ^ d) :
    (c * k ^ 2) * (x + y + z + w) ≤
      (4 * c * C * (8 * c) ^ d) * k ^ (3 * d + 2) := by
  have hsum : x + y + z + w ≤ 4 * (C * (8 * (c * k ^ 2) * k) ^ d) := by omega
  exact (Nat.mul_le_mul_left _ hsum).trans_eq (bracket_polynomial_word_budget c C d k)

/-- Sum closure is derived from primitive families, with r=ck and per-call
inverse accuracy 4ck². Output is a literal positive native circuit. -/
theorem polynomial_native_sum (A B : Operator (Bits n))
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (hB : B ∈ skewAdjoint (Operator (Bits n)))
    (T : ℝ) (hT : 0 ≤ T) (C d : ℕ)
    (simA : PolynomialNativeCleanFamily G A (max T 1) C d)
    (simB : PolynomialNativeCleanFamily G B (max T 1) C d) :
    let c := sumCoefficient (‖A‖ + ‖B‖) T
    PolynomialNativeCleanFamily G (A + B) T (2 * c * C * (4 * c) ^ d) (2 * d + 1) := by
  let c := sumCoefficient (‖A‖ + ‖B‖) T
  change PolynomialNativeCleanFamily G (A + B) T (2 * c * C * (4 * c) ^ d) (2 * d + 1)
  intro t ht k hk
  let r := c * k
  let m := 4 * r * k
  obtain ⟨hr, hsmall, hlarge⟩ := sum_schedule_conditions (‖A‖ + ‖B‖) T t (by positivity) hT ht k hk
  have hr' : 0 < r := hr
  have hm : 0 < m := by dsimp [m]; positivity
  have htime := divided_time_bound T t hT ht r hr'
  obtain ⟨u, hu, hlu, hau⟩ := simA (t / r) htime m hm
  obtain ⟨v, hv, hlv, hav⟩ := simB (t / r) htime m hm
  refine ⟨NativeBlock.sumWord u v r, ?_, ?_, ?_⟩
  · have he := NativeBlock.sumWord_error A B hA hB t r hr' hsmall u v _ _ hu hv
    change (NativeBlock.sumWord u v r).Approximates _
      ((r : ℝ) * (1 / (4 * r * k : ℕ) + 1 / (4 * r * k : ℕ)) + _) at he
    rw [sum_implementation_budget r k hr' hk] at he
    apply approximates_mono he
    have ha := sum_analytic_budget (3 * t ^ 2 * (‖A‖ + ‖B‖) ^ 2) (by positivity) r k hr' hk
      (by nlinarith [hlarge])
    linarith
  · rw [NativeBlock.sumWord_length]
    exact sum_resource_bound c C d k u.length v.length hlu hlv
  · rw [NativeBlock.sumWord_auxiliary]
    exact sum_resource_bound c C d k u.auxiliary v.auxiliary hau hav

/-- Bracket closure includes both signs of target time, separately supplied
positive/negative primitive flow simulators, and r=ck² fresh repetitions. -/
theorem polynomial_native_bracket (A B : Operator (Bits n))
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (hB : B ∈ skewAdjoint (Operator (Bits n)))
    (T : ℝ) (hT : 0 ≤ T) (C d : ℕ)
    (simA : PolynomialNativeCleanFamily G A (max T 1) C d)
    (simB : PolynomialNativeCleanFamily G B (max T 1) C d) :
    let c := bracketCoefficient (‖A‖ + ‖B‖) T
    PolynomialNativeCleanFamily G (bracket A B) T (4 * c * C * (8 * c) ^ d) (3 * d + 2) := by
  let c := bracketCoefficient (‖A‖ + ‖B‖) T
  change PolynomialNativeCleanFamily G (bracket A B) T (4 * c * C * (8 * c) ^ d) (3 * d + 2)
  intro t ht k hk
  let r := c * k ^ 2
  let m := 8 * r * k
  let s := Real.sqrt (|t| / r)
  obtain ⟨hr, hsmall, hlarge⟩ := bracket_schedule_conditions (‖A‖ + ‖B‖) T t (by positivity) hT ht k hk
  have hr' : 0 < r := hr
  have hm : 0 < m := by dsimp [m]; positivity
  have htime : |s| ≤ max T 1 := sqrt_time_bound T t hT ht r hr'
  have htime' : |-s| ≤ max T 1 := by rwa [abs_neg]
  obtain ⟨u, hu, hlu, hau⟩ := simA s htime m hm
  obtain ⟨v, hv, hlv, hav⟩ := simB s htime m hm
  obtain ⟨um, hum, hlum, haum⟩ := simA (-s) htime' m hm
  obtain ⟨vm, hvm, hlvm, havm⟩ := simB (-s) htime' m hm
  refine ⟨NativeBlock.signedBracketWord u v um vm t r, ?_, ?_, ?_⟩
  · have he := NativeBlock.signedBracketWord_error A B hA hB t r hr' hsmall u v um vm _ hu hv hum hvm
    change (NativeBlock.signedBracketWord u v um vm t r).Approximates _
      (4 * (r : ℝ) * (1 / (8 * r * k : ℕ)) + _) at he
    rw [bracket_implementation_budget r k hr' hk] at he
    apply approximates_mono he
    have ha := bracket_analytic_budget
      (14 * |t| * Real.sqrt |t| * (‖A‖ + ‖B‖) ^ 3) (by positivity) r k hr' hk
      (by convert hlarge using 1; ring)
    linarith
  · rw [NativeBlock.signedBracketWord_length]
    exact bracket_resource_bound c C d k u.length v.length um.length vm.length hlu hlv hlum hlvm
  · rw [NativeBlock.signedBracketWord_auxiliary]
    exact bracket_resource_bound c C d k u.auxiliary v.auxiliary um.auxiliary vm.auxiliary hau hav haum havm

/-- The mathematical admissible-generator class is closed under sums. -/
theorem PolynomialNativeCleanGenerator.add {A B : Operator (Bits n)}
    (hA : PolynomialNativeCleanGenerator G A) (hB : PolynomialNativeCleanGenerator G B) :
    PolynomialNativeCleanGenerator G (A + B) := by
  refine ⟨add_skewAdjoint A B hA.1 hB.1, ?_⟩
  intro T hT
  obtain ⟨CA, dA, hFA⟩ := hA.2 (max T 1) (by positivity)
  obtain ⟨CB, dB, hFB⟩ := hB.2 (max T 1) (by positivity)
  let C := CA + CB
  let d := max dA dB
  have hFA' : PolynomialNativeCleanFamily G A (max T 1) C d :=
    family_mono hFA (by dsimp [C]; omega) (le_max_left _ _)
  have hFB' : PolynomialNativeCleanFamily G B (max T 1) C d :=
    family_mono hFB (by dsimp [C]; omega) (le_max_right _ _)
  exact ⟨_, _, polynomial_native_sum A B hA.1 hB.1 T hT C d hFA' hFB'⟩

/-- The mathematical admissible-generator class is closed under actual Lie
brackets. Hermitian generators use A=iH, giving [iH,iK]=i(i[H,K]). -/
theorem PolynomialNativeCleanGenerator.bracket {A B : Operator (Bits n)}
    (hA : PolynomialNativeCleanGenerator G A) (hB : PolynomialNativeCleanGenerator G B) :
    PolynomialNativeCleanGenerator G (GroupCommutatorBounds.bracket A B) := by
  refine ⟨bracket_skewAdjoint A B hA.1 hB.1, ?_⟩
  intro T hT
  obtain ⟨CA, dA, hFA⟩ := hA.2 (max T 1) (by positivity)
  obtain ⟨CB, dB, hFB⟩ := hB.2 (max T 1) (by positivity)
  let C := CA + CB
  let d := max dA dB
  have hFA' : PolynomialNativeCleanFamily G A (max T 1) C d :=
    family_mono hFA (by dsimp [C]; omega) (le_max_left _ _)
  have hFB' : PolynomialNativeCleanFamily G B (max T 1) C d :=
    family_mono hFB (by dsimp [C]; omega) (le_max_right _ _)
  exact ⟨_, _, polynomial_native_bracket A B hA.1 hB.1 T hT C d hFA' hFB'⟩

/-- Fixed real scalar multiplication only rescales the requested time; no
new native gates, auxiliaries, or controlled unknown phases are introduced. -/
theorem PolynomialNativeCleanGenerator.smul {A : Operator (Bits n)}
    (hA : PolynomialNativeCleanGenerator G A) (s : ℝ) :
    PolynomialNativeCleanGenerator G (s • A) := by
  refine ⟨real_smul_skewAdjoint A hA.1 s, ?_⟩
  intro T hT
  obtain ⟨C, d, hF⟩ := hA.2 (|s| * T) (by positivity)
  refine ⟨C, d, ?_⟩
  intro t ht k hk
  have htime : |t * s| ≤ |s| * T := by
    rw [abs_mul]
    calc
      |t| * |s| ≤ T * |s| := mul_le_mul_of_nonneg_right ht (abs_nonneg s)
      _ = _ := mul_comm _ _
  obtain ⟨u, he, hl, ha⟩ := hF (t * s) htime k hk
  exact ⟨u, by simpa only [smul_smul] using he, hl, ha⟩

/-- A signed primitive-family premise records actual source words and
complete endpoint labels, not an assumed positive simulator. -/
def PolynomialSignedCleanFamily (G : GateLibrary) (A : Operator (Bits n))
    (T : ℝ) (C d : ℕ) : Prop :=
  ∀ (t : ℝ), |t| ≤ T → ∀ (k : ℕ), 0 < k →
    ∃ (m : ℕ) (w : PositiveWordSubstitution.SignedWord G (n + m)) (a b : Bits m) (ζ : ℂ),
      ‖ζ‖ = 1 ∧
      ‖AdmissibleLieClosure.endpoint (splitMatrix (PositiveWordSubstitution.evaluateSigned w)) a b -
        ζ • NormedSpace.exp (t • A)‖ ≤ 1 / (k : ℝ) ∧
      w.length ≤ C * k ^ d ∧ m ≤ C * k ^ d

/-- Uniform native-arity inverse replacement has a fixed polynomial degree;
ambient width and simulator auxiliaries do not occur in the exponent. -/
theorem positive_replacement_budget (C d k L e w : ℕ) (hk : 0 < k) (hw : w ≤ C * k ^ d) :
    w * L * (((w + 1) * k) ^ e) ≤
      (C * L * (C + 1) ^ e) * k ^ (d + (d + 1) * e) := by
  have hkpow : 1 ≤ k ^ d := one_le_pow₀ (show 1 ≤ k by omega)
  have hw' : w + 1 ≤ (C + 1) * k ^ d := by nlinarith
  calc
    _ ≤ (C * k ^ d) * L * (((C + 1) * k ^ d * k) ^ e) := by gcongr
    _ = _ := by rw [show (C + 1) * k ^ d * k = (C + 1) * k ^ (d + 1) by rw [pow_succ]; ring,
      mul_pow, ← pow_mul, pow_add]; ring

/-- A signed polynomial clean family becomes an actual positive-native
family by the checked inverse-word substitution. No extra synthesis premise
or error oracle is introduced, and all auxiliary endpoint bits are retained. -/
theorem polynomial_signed_to_positive (A : Operator (Bits n)) (T : ℝ) (C d : ℕ)
    (h : PolynomialSignedCleanFamily G A T C d) :
    let C₀ := C * 2 ^ d
    let L := PositiveWordSubstitution.libraryConstant G
    let e := PositiveWordSubstitution.libraryDegree G
    PolynomialNativeCleanFamily G A T (C₀ + C₀ * L * (C₀ + 1) ^ e) (d + (d + 1) * e) := by
  let C₀ := C * 2 ^ d
  let L := PositiveWordSubstitution.libraryConstant G
  let e := PositiveWordSubstitution.libraryDegree G
  change PolynomialNativeCleanFamily G A T (C₀ + C₀ * L * (C₀ + 1) ^ e) (d + (d + 1) * e)
  intro t ht k hk
  obtain ⟨m, w, a, b, ζ, hζ, he, hl, ha⟩ := h t ht (2 * k) (by omega)
  have hfrac : (1 : ℝ) / ((2 * k : ℕ) : ℝ) = (1 / (k : ℝ)) / 2 := by
    push_cast
    rw [div_div, mul_comm (k : ℝ) (2 : ℝ)]
  have he' : ‖AdmissibleLieClosure.endpoint (splitMatrix (PositiveWordSubstitution.evaluateSigned w)) a b -
      ζ • NormedSpace.exp (t • A)‖ ≤ (1 / (k : ℝ)) / 2 := he.trans_eq hfrac
  have hl' : w.length ≤ C₀ * k ^ d := by simpa only [C₀, mul_pow, mul_assoc] using hl
  have ha' : m ≤ C₀ * k ^ d := by simpa only [C₀, mul_pow, mul_assoc] using ha
  obtain ⟨u, huaux, hulen, huerr⟩ :=
    PositiveNativeCleanApproximation.exists_positive_clean_block_allocated G w a b
      (NormedSpace.exp (t • A)) ζ hζ k hk he'
  have hpoly := positive_replacement_budget C₀ d k L e w.length hk hl'
  have hd : d ≤ d + (d + 1) * e := by omega
  have hkpow : k ^ d ≤ k ^ (d + (d + 1) * e) := pow_le_pow_right₀ (show 1 ≤ k by omega) hd
  refine ⟨u, ⟨ζ, hζ, huerr.le⟩, ?_, ?_⟩
  · exact (hulen.trans hpoly).trans (Nat.mul_le_mul_right _ (by omega))
  · rw [huaux]
    exact ha'.trans (Nat.mul_le_mul (by omega) hkpow)

end
end AdditiveDichotomyRebuild.NativePolynomialCleanControl
