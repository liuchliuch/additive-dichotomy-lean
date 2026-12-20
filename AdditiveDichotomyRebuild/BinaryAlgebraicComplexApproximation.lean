import AdditiveDichotomyRebuild.BinaryAlgebraicApproximation

/-! Actual finite bit machines for fixed algebraic complex constants and native
gate entries. Each coordinate uses one additional precision token. The two
actual dyadic output words are concatenated by the proved finite flattening
machine, and the result is the existing pair codec. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicComplexApproximation

open ComputationalBitModel GateSemantics

abbrev DyadicComplex := ComputationalBitModel.Dyadic × ComputationalBitModel.Dyadic

def complexCodec : Codec DyadicComplex := dyadicCodec.pair dyadicCodec

noncomputable def complexValue (d : DyadicComplex) : ℂ :=
  (d.1.value : ℂ) + (d.2.value : ℂ) * Complex.I

@[simp] theorem complexValue_re (d : DyadicComplex) : (complexValue d).re = d.1.value := by
  simp [complexValue]

@[simp] theorem complexValue_im (d : DyadicComplex) : (complexValue d).im = d.2.value := by
  simp [complexValue]

/-- The precise printed word, in addition to the real approximation theorem. -/
theorem realOutput_correct_exact (x : ℝ) (hx : IsAlgebraic ℚ x) (bits : Binary) :
    ∃ d : ComputationalBitModel.Dyadic,
      BinaryAlgebraicApproximation.algebraicOutput x hx bits = dyadicCodec.put d ∧
      |d.value - x| ≤ (2 : ℝ) ^ (-(bits.length : ℤ)) := by
  let c := AlgebraicFixedRootCode.fixedRealCode x hx
  refine ⟨BinaryAlgebraicApproximation.codeApproximation c bits.length, ?_, ?_⟩
  · exact BinaryAlgebraicApproximation.codeOutput_formula c bits
  · obtain ⟨d, hd, he⟩ := BinaryAlgebraicApproximation.algebraicOutput_correct x hx bits
    change dyadicCodec.decode (BinaryAlgebraicApproximation.codeOutput c bits) = some d at hd
    rw [BinaryAlgebraicApproximation.codeOutput_formula, Codec.decode_put] at hd
    cases Option.some.inj hd
    exact he

noncomputable def realOutput (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) : Binary :=
  BinaryAlgebraicApproximation.algebraicOutput z.re (CollectiveConservation.algebraic_re hz)
    (bits ++ [true])

noncomputable def imagOutput (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) : Binary :=
  BinaryAlgebraicApproximation.algebraicOutput z.im (CollectiveConservation.algebraic_im hz)
    (bits ++ [true])

noncomputable def complexOutput (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) : Binary :=
  realOutput z hz bits ++ imagOutput z hz bits

theorem bitPolyTime_realOutput (z : ℂ) (hz : IsAlgebraic ℚ z) :
    BitPolyTime (realOutput z hz) :=
  (BinaryAlgebraicApproximation.bitPolyTime_algebraicOutput z.re
    (CollectiveConservation.algebraic_re hz)).comp
      (BinarySuffixMachine.bitPolyTime_append_fixed [true])

theorem bitPolyTime_imagOutput (z : ℂ) (hz : IsAlgebraic ℚ z) :
    BitPolyTime (imagOutput z hz) :=
  (BinaryAlgebraicApproximation.bitPolyTime_algebraicOutput z.im
    (CollectiveConservation.algebraic_im hz)).comp
      (BinarySuffixMachine.bitPolyTime_append_fixed [true])

/-- This includes the actual copying, suffix, framing and concatenation costs. -/
theorem bitPolyTime_complexOutput (z : ℂ) (hz : IsAlgebraic ℚ z) :
    BitPolyTime (complexOutput z hz) :=
  (bitPolyTime_realOutput z hz).append (bitPolyTime_imagOutput z hz)

theorem twice_successor_precision (m : ℕ) :
    (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(m : ℤ)) := by
  simp only [zpow_neg, zpow_natCast, pow_succ]
  field_simp
  norm_num

/-- The exact pair encoding and complex error hold for every precision word,
regardless of the values of its bits. -/
theorem complexOutput_correct_exact (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) :
    ∃ d : DyadicComplex, complexOutput z hz bits = complexCodec.put d ∧
      ‖complexValue d - z‖ ≤ (2 : ℝ) ^ (-(bits.length : ℤ)) := by
  obtain ⟨a, ha, hea⟩ := realOutput_correct_exact z.re
    (CollectiveConservation.algebraic_re hz) (bits ++ [true])
  obtain ⟨b, hb, heb⟩ := realOutput_correct_exact z.im
    (CollectiveConservation.algebraic_im hz) (bits ++ [true])
  refine ⟨(a, b), ?_, ?_⟩
  · exact congrArg₂ List.append ha hb
  · have hn := Complex.norm_le_abs_re_add_abs_im (complexValue (a, b) - z)
    simp only [Complex.sub_re, Complex.sub_im, complexValue_re, complexValue_im] at hn
    simp only [List.length_append, List.length_singleton] at hea heb
    exact hn.trans ((add_le_add hea heb).trans_eq (twice_successor_precision bits.length))

theorem complexOutput_correct (z : ℂ) (hz : IsAlgebraic ℚ z) (bits : Binary) :
    ∃ d : DyadicComplex, complexCodec.decode (complexOutput z hz bits) = some d ∧
      ‖complexValue d - z‖ ≤ (2 : ℝ) ^ (-(bits.length : ℤ)) := by
  obtain ⟨d, hd, he⟩ := complexOutput_correct_exact z hz bits
  exact ⟨d, hd ▸ complexCodec.decode_put d, he⟩

theorem exists_bitPolyTime_complex_approximator (z : ℂ) (hz : IsAlgebraic ℚ z) :
    ∃ f : Binary → Binary, BitPolyTime f ∧ ∀ bits,
      ∃ d : DyadicComplex, complexCodec.decode (f bits) = some d ∧
        ‖complexValue d - z‖ ≤ (2 : ℝ) ^ (-(bits.length : ℤ)) :=
  ⟨complexOutput z hz, bitPolyTime_complexOutput z hz, complexOutput_correct z hz⟩

/-- A fixed original gate entry has an actual finite polynomial-time machine;
its only varying input is the precision word. Algebraicity comes from the
original library, with no numerical-code or entry-approximator premise. -/
theorem exists_bitPolyTime_gate_entry (G : GateLibrary) (g : Fin G.size)
    (y x : Bits (G.arity g)) :
    ∃ f : Binary → Binary, BitPolyTime f ∧ ∀ bits,
      ∃ d : DyadicComplex, complexCodec.decode (f bits) = some d ∧
        ‖complexValue d - G.matrix g y x‖ ≤ (2 : ℝ) ^ (-(bits.length : ℤ)) :=
  exists_bitPolyTime_complex_approximator (G.matrix g y x) (G.algebraic g y x)

end AdditiveDichotomyRebuild.BinaryAlgebraicComplexApproximation
