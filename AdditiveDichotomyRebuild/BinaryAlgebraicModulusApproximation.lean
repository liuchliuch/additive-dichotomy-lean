import AdditiveDichotomyRebuild.BinaryAlgebraicComplexApproximation

/-! Actual nonnegative dyadic approximation of the modulus of a fixed
algebraic complex number. Algebraicity of the modulus is derived internally;
the sign is cleared by the actual prefix-decoding and concatenation machines. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicModulusApproximation

open ComputationalBitModel GateSemantics

theorem algebraic_norm (z : ℂ) (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ ‖z‖ := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  have h := ((CollectiveConservation.algebraic_re hz).pow 2).add
    ((CollectiveConservation.algebraic_im hz).pow 2)
  convert h using 1
  simpa only [Complex.normSq_apply, pow_two] using Complex.sq_norm z

def absoluteDyadic (d : ComputationalBitModel.Dyadic) : ComputationalBitModel.Dyadic :=
  (false, d.2)

theorem absoluteDyadic_value (d : ComputationalBitModel.Dyadic) :
    (absoluteDyadic d).value = |d.value| := by
  rcases d with ⟨s, a, e⟩
  cases s <;> simp [absoluteDyadic, Dyadic.value, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (a:ℝ))]

def absoluteOutput (bits : Binary) : Binary :=
  block [false] ++ BinarySecondBlockDecoder.afterFirstBlock bits

theorem bitPolyTime_absoluteOutput : BitPolyTime absoluteOutput :=
  (BinaryNaturalDivision.bitPolyTime_const (block [false])).append
    BinarySecondBlockDecoder.bitPolyTime_afterFirstBlock

theorem absoluteOutput_put (d : ComputationalBitModel.Dyadic) :
    absoluteOutput (dyadicCodec.put d) = dyadicCodec.put (absoluteDyadic d) := by
  simp [absoluteOutput, dyadicCodec, absoluteDyadic, binaryCodec]

noncomputable def outputNorm (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) : Binary :=
  absoluteOutput (BinaryAlgebraicApproximation.algebraicOutput ‖z‖ (algebraic_norm z hz) bits)

theorem bitPolyTime_outputNorm (z : ℂ) (hz : IsAlgebraic ℚ z) : BitPolyTime (outputNorm z hz) :=
  bitPolyTime_absoluteOutput.comp
    (BinaryAlgebraicApproximation.bitPolyTime_algebraicOutput ‖z‖ (algebraic_norm z hz))

theorem outputNorm_correct (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) :
    ∃ d : ComputationalBitModel.Dyadic, dyadicCodec.decode (outputNorm z hz bits) = some d ∧
      d.1 = false ∧ 0 ≤ d.value ∧
      |d.value - ‖z‖| ≤ (2 : ℝ) ^ (-(bits.length : ℤ)) := by
  obtain ⟨d, hd, he⟩ := BinaryAlgebraicComplexApproximation.realOutput_correct_exact
    ‖z‖ (algebraic_norm z hz) bits
  refine ⟨absoluteDyadic d, ?_, rfl, ?_, ?_⟩
  · rw [outputNorm, hd, absoluteOutput_put]
    exact dyadicCodec.decode_put _
  · rw [absoluteDyadic_value]
    positivity
  · rw [absoluteDyadic_value]
    have h := abs_abs_sub_abs_le d.value ‖z‖
    rw [abs_of_nonneg (norm_nonneg z)] at h
    exact h.trans he

theorem exists_bitPolyTime_modulus (z : ℂ) (hz : IsAlgebraic ℚ z) :
    ∃ f : Binary → Binary, BitPolyTime f ∧ ∀ bits,
      ∃ d : ComputationalBitModel.Dyadic, dyadicCodec.decode (f bits) = some d ∧
        d.1 = false ∧ 0 ≤ d.value ∧ |d.value - ‖z‖| ≤ (2 : ℝ) ^ (-(bits.length : ℤ)) :=
  ⟨outputNorm z hz, bitPolyTime_outputNorm z hz, outputNorm_correct z hz⟩

theorem exists_bitPolyTime_gate_modulus (G : GateLibrary) (g : Fin G.size)
    (y x : Bits (G.arity g)) :
    ∃ f : Binary → Binary, BitPolyTime f ∧ ∀ bits,
      ∃ d : ComputationalBitModel.Dyadic, dyadicCodec.decode (f bits) = some d ∧
        d.1 = false ∧ 0 ≤ d.value ∧
          |d.value - ‖G.matrix g y x‖| ≤ (2 : ℝ) ^ (-(bits.length : ℤ)) :=
  exists_bitPolyTime_modulus _ (G.algebraic g y x)

end AdditiveDichotomyRebuild.BinaryAlgebraicModulusApproximation
