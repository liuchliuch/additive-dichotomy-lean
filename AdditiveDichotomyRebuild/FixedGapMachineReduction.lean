import AdditiveDichotomyRebuild.VariableGapSpecification
import AdditiveDichotomyRebuild.BinarySuffixMachine
import AdditiveDichotomyRebuild.CodecAppendSemantics

/-!
# Certified fixed-gap to variable-gap reductions

The reduction appends one fixed suffix containing the exact rational
thresholds and unary inverse-gap budget. `BinarySuffixMachine` supplies the
actual finite machine and its linear label-step bound. Parser append
stability handles every successfully decoded source description, including
noncanonical encodings of natural numbers, without assuming the source
input is the canonical serialization of its decoded instance.

The original native circuit and both complete endpoints are preserved.
These are classical many-one reductions, not BQP membership proofs.
-/
namespace AdditiveDichotomyRebuild.FixedGapMachineReduction

open GateSemantics ComputationalBitModel MainDichotomySpecification
open VariableGapSpecification BinarySuffixMachine

/-- Only these fixed bits are appended; the source instance is untouched. -/
def fixedGapSuffix (a b : Threshold) (k : ℕ) : Binary :=
  (thresholdCodec.pair (thresholdCodec.pair binaryCodec)).put
    (a, b, List.replicate k true)

theorem encode_withFixedGap {S : Signature} (i : Instance S) (a b : Threshold) (k : ℕ)
    (hab : a.rat < b.rat) (hb : b.rat ≤ 1)
    (hk : (1 : ℚ) / ((k : ℚ) + 1) ≤ b.rat - a.rat) :
    encodeGapInstance (withFixedGap i a b k hab hb hk) =
      encodeInstance i ++ fixedGapSuffix a b k := rfl

/-- Parsing succeeds for all source inputs in the promise, not only for
canonical encodings. The proof does not execute a parser in the reduction. -/
theorem decode_append_fixedGap {S : Signature} {bits : Binary} {i : Instance S}
    (hi : decodeInstance S bits = some i) (a b : Threshold) (k : ℕ)
    (hab : a.rat < b.rat) (hb : b.rat ≤ 1)
    (hk : (1 : ℚ) / ((k : ℚ) + 1) ≤ b.rat - a.rat) :
    decodeGapInstance S (bits ++ fixedGapSuffix a b k) =
      some (withFixedGap i a b k hab hb hk) := by
  have hr : rawCodec.get (bits ++ fixedGapSuffix a b k) =
      some (i.val, fixedGapSuffix a b k) := by
    simpa using rawCodec_append_stable bits i.val [] (decodeInstance_get_eq hi)
      (fixedGapSuffix a b k)
  have ht : (thresholdCodec.pair (thresholdCodec.pair binaryCodec)).get
      (fixedGapSuffix a b k) = some ((a, b, List.replicate k true), []) := by
    simpa [fixedGapSuffix] using
      (thresholdCodec.pair (thresholdCodec.pair binaryCodec)).get_put
        (a, b, List.replicate k true) []
  have hg : gapCodec.get (bits ++ fixedGapSuffix a b k) =
      some ((i.val, a, b, List.replicate k true), []) := by
    change (do
      let (native, rest) ← rawCodec.get (bits ++ fixedGapSuffix a b k)
      let (thresholds, tail) ← (thresholdCodec.pair (thresholdCodec.pair binaryCodec)).get rest
      pure ((native, thresholds), tail)) = _
    simp [hr, ht]
  have hv : RawGapInstance.Valid S (i.val, a, b, List.replicate k true) :=
    (withFixedGap i a b k hab hb hk).property
  simp [decodeGapInstance, Codec.decode, hg, hv, withFixedGap]

/-- Every fixed rational pair with a fixed inverse-gap budget has an actual
polynomial-time many-one reduction to the explicit variable-gap problem.
The runtime witness is constructed, never supplied as a hypothesis. -/
theorem fixedGap_manyOneReduction {S : Signature} (f : Instance S → ℝ)
    (a b : Threshold) (k : ℕ) (hab : a.rat < b.rat) (hb : b.rat ≤ 1)
    (hk : (1 : ℚ) / ((k : ℚ) + 1) ≤ b.rat - a.rat) :
    ManyOneReduction
      (gapProblem f a.value b.value (by
        change (a.rat : ℝ) < (b.rat : ℝ)
        exact_mod_cast hab))
      (variableGapProblem f) := by
  refine ⟨fun bits => bits ++ fixedGapSuffix a b k,
    bitPolyTime_append_fixed (fixedGapSuffix a b k), ?_, ?_⟩
  · rintro bits ⟨i, hi, hy⟩
    refine ⟨withFixedGap i a b k hab hb hk,
      decode_append_fixedGap hi a b k hab hb hk, ?_⟩
    simpa using hy
  · rintro bits ⟨i, hi, hn⟩
    refine ⟨withFixedGap i a b k hab hb hk,
      decode_append_fixedGap hi a b k hab hb hk, ?_⟩
    simpa using hn

/-- The manuscript's exact modulus thresholds are preserved, with no
rounding of 2/5 or 3/5 to dyadic numbers. -/
theorem modulus_fixed_to_variable (G : GateLibrary) :
    ManyOneReduction (nativeModulusGap G) (nativeVariableModulusGap G) := by
  have h := fixedGap_manyOneReduction
    (S := nativeSignature G) Instance.modulus (2, 4) (3, 4) 4
    (by norm_num [Threshold.rat]) (by norm_num [Threshold.rat])
    (by norm_num [Threshold.rat])
  norm_num [nativeModulusGap, nativeVariableModulusGap, Threshold.value, Threshold.rat] at h ⊢
  exact h

/-- The manuscript's exact probability thresholds are handled by the same
machine construction, changing only its fixed suffix. -/
theorem probability_fixed_to_variable (G : GateLibrary) :
    ManyOneReduction (nativeProbabilityGap G) (nativeVariableProbabilityGap G) := by
  have h := fixedGap_manyOneReduction
    (S := nativeSignature G) Instance.probability (1, 5) (1, 2) 5
    (by norm_num [Threshold.rat]) (by norm_num [Threshold.rat])
    (by norm_num [Threshold.rat])
  norm_num [nativeProbabilityGap, nativeVariableProbabilityGap, Threshold.value, Threshold.rat] at h ⊢
  exact h

end AdditiveDichotomyRebuild.FixedGapMachineReduction
