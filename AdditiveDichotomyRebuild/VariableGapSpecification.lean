import AdditiveDichotomyRebuild.MainDichotomySpecification

/-!
# Rational thresholds for variable-gap promises

A valid input specifies a native circuit with complete input and
output strings, rational thresholds `0 ≤ a < b ≤ 1`, and a unary budget
`k` satisfying `1 / (k + 1) ≤ b - a`. For an input of length `n`, the
inverse gap is at most `n + 1`. Encoding a threshold by its numerator
and its denominator minus one represents `2/5`, `3/5`, `1/6` and `1/3`
exactly.

The fixed-gap embeddings preserve the native instance and both sides
of each promise. This module defines the membership and completeness
statements. `VariableGapQuantumMembership` supplies the membership
proofs and relates the combined dichotomy to fixed-gap hardness.
-/
namespace AdditiveDichotomyRebuild.VariableGapSpecification

open GateSemantics ComputationalBitModel MainDichotomySpecification

/-- `num / (denMinusOne + 1)`, with no division-by-zero encoding. -/
abbrev Threshold := ℕ × ℕ

def Threshold.rat (a : Threshold) : ℚ := (a.1 : ℚ) / ((a.2 : ℚ) + 1)

noncomputable def Threshold.value (a : Threshold) : ℝ := (a.rat : ℝ)

theorem Threshold.rat_nonneg (a : Threshold) : 0 ≤ a.rat := by
  unfold Threshold.rat
  positivity

theorem Threshold.value_nonneg (a : Threshold) : 0 ≤ a.value := by
  change (0 : ℝ) ≤ (a.rat : ℝ)
  exact_mod_cast a.rat_nonneg

def thresholdCodec : Codec Threshold := natCodec.pair natCodec

/-- Original complete instance, lower threshold, upper threshold, unary budget. -/
abbrev RawGapInstance := RawInstance × Threshold × Threshold × Binary

def gapCodec : Codec RawGapInstance :=
  rawCodec.pair (thresholdCodec.pair (thresholdCodec.pair binaryCodec))

/-- All tests use finite syntax and exact rational arithmetic. The budget
must be unary: arbitrary payload bits are not silently accepted as precision. -/
def RawGapInstance.Valid (S : Signature) (r : RawGapInstance) : Prop :=
  r.1.Valid S ∧
  (∀ b ∈ r.2.2.2, b = true) ∧
  r.2.1.rat < r.2.2.1.rat ∧
  r.2.2.1.rat ≤ 1 ∧
  (1 : ℚ) / ((r.2.2.2.length : ℚ) + 1) ≤ r.2.2.1.rat - r.2.1.rat

instance (S : Signature) (r : RawGapInstance) : Decidable (r.Valid S) := by
  unfold RawGapInstance.Valid
  infer_instance

abbrev GapInstance (S : Signature) := {r : RawGapInstance // r.Valid S}

def encodeGapInstance {S : Signature} (i : GapInstance S) : Binary := gapCodec.put i.val

def decodeGapInstance (S : Signature) (bits : Binary) : Option (GapInstance S) := do
  let r ← gapCodec.decode bits
  if h : r.Valid S then some ⟨r, h⟩ else none

@[simp] theorem decode_encode_gapInstance {S : Signature} (i : GapInstance S) :
    decodeGapInstance S (encodeGapInstance i) = some i := by
  rcases i with ⟨r, h⟩
  simp [decodeGapInstance, encodeGapInstance, h]

theorem encodeGapInstance_injective (S : Signature) :
    Function.Injective (@encodeGapInstance S) := by
  intro a b h
  exact Subtype.ext (gapCodec.put_injective h)

namespace GapInstance

def native {S : Signature} (i : GapInstance S) : Instance S := ⟨i.val.1, i.property.1⟩

def lowThreshold {S : Signature} (i : GapInstance S) : Threshold := i.val.2.1

def highThreshold {S : Signature} (i : GapInstance S) : Threshold := i.val.2.2.1

def budget {S : Signature} (i : GapInstance S) : ℕ := i.val.2.2.2.length

noncomputable def low {S : Signature} (i : GapInstance S) : ℝ := i.lowThreshold.value

noncomputable def high {S : Signature} (i : GapInstance S) : ℝ := i.highThreshold.value

theorem low_nonneg {S : Signature} (i : GapInstance S) : 0 ≤ i.low :=
  i.lowThreshold.value_nonneg

theorem low_lt_high {S : Signature} (i : GapInstance S) : i.low < i.high := by
  change (i.val.2.1.rat : ℝ) < (i.val.2.2.1.rat : ℝ)
  exact_mod_cast i.property.2.2.1

theorem high_le_one {S : Signature} (i : GapInstance S) : i.high ≤ 1 := by
  change (i.val.2.2.1.rat : ℝ) ≤ 1
  exact_mod_cast i.property.2.2.2.1

theorem inverse_budget_le_gap {S : Signature} (i : GapInstance S) :
    1 / ((i.budget : ℝ) + 1) ≤ i.high - i.low := by
  change (1 : ℝ) / ((i.val.2.2.2.length : ℝ) + 1) ≤
    (i.val.2.2.1.rat : ℝ) - (i.val.2.1.rat : ℝ)
  have h := (Rat.cast_le (K := ℝ)).2 i.property.2.2.2.2
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_sub] using h

/-- The entire unary precision budget is part of the actual serialized input. -/
theorem budget_le_encoding_length {S : Signature} (i : GapInstance S) :
    i.budget ≤ (encodeGapInstance i).length := by
  simp only [budget, encodeGapInstance, gapCodec, Codec.pair, binaryCodec,
    List.length_append, length_block]
  omega

/-- Each valid description has at least an inverse-linear gap in its own
bit length. In particular the encoding has no exponentially tiny free gap. -/
theorem inverse_length_le_gap {S : Signature} (i : GapInstance S) :
    1 / (((encodeGapInstance i).length : ℝ) + 1) ≤ i.high - i.low := by
  have hb : (i.budget : ℝ) + 1 ≤ ((encodeGapInstance i).length : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right i.budget_le_encoding_length 1
  exact (one_div_le_one_div_of_le (by positivity) hb).trans i.inverse_budget_le_gap

/-- Squaring nonnegative modulus thresholds loses at most a square in gap,
exactly the quantitative step used in `prop:quantum-membership`. -/
theorem squared_gap_lower_bound {S : Signature} (i : GapInstance S) :
    (i.high - i.low) ^ 2 ≤ i.high ^ 2 - i.low ^ 2 := by
  have ha := i.low_nonneg
  have hab := i.low_lt_high
  nlinarith

theorem squared_inverse_budget_le_probability_gap {S : Signature} (i : GapInstance S) :
    (1 / ((i.budget : ℝ) + 1)) ^ 2 ≤ i.high ^ 2 - i.low ^ 2 := by
  have h := i.inverse_budget_le_gap
  have h0 : (0 : ℝ) ≤ 1 / ((i.budget : ℝ) + 1) := by positivity
  have hs := mul_self_le_mul_self h0 h
  nlinarith [i.squared_gap_lower_bound]

end GapInstance

/-- Malformed descriptions and numerical values strictly inside the gap
remain outside the promise. No decision procedure for `f` is assumed. -/
noncomputable def variableGapProblem {S : Signature} (f : Instance S → ℝ) :
    PromiseProblem where
  yes bits := ∃ i : GapInstance S,
    decodeGapInstance S bits = some i ∧ i.high ≤ f i.native
  no bits := ∃ i : GapInstance S,
    decodeGapInstance S bits = some i ∧ f i.native ≤ i.low
  disjoint bits := by
    rintro ⟨⟨i, hi, hyes⟩, ⟨j, hj, hno⟩⟩
    have hij : i = j := Option.some.inj (hi.symm.trans hj)
    subst j
    exact (not_le_of_gt i.low_lt_high) (hyes.trans hno)

@[simp] theorem variableGapProblem_yes_encode {S : Signature} (f : Instance S → ℝ)
    (i : GapInstance S) :
    (variableGapProblem f).yes (encodeGapInstance i) ↔ i.high ≤ f i.native := by
  constructor
  · rintro ⟨j, hj, h⟩
    have hij : i = j :=
      Option.some.inj ((decode_encode_gapInstance i).symm.trans hj)
    simpa only [hij] using h
  · intro h
    exact ⟨i, decode_encode_gapInstance i, h⟩

@[simp] theorem variableGapProblem_no_encode {S : Signature} (f : Instance S → ℝ)
    (i : GapInstance S) :
    (variableGapProblem f).no (encodeGapInstance i) ↔ f i.native ≤ i.low := by
  constructor
  · rintro ⟨j, hj, h⟩
    have hij : i = j :=
      Option.some.inj ((decode_encode_gapInstance i).symm.trans hj)
    simpa only [hij] using h
  · intro h
    exact ⟨i, decode_encode_gapInstance i, h⟩

/-- Insert rational thresholds and a unary precision budget without changing
any native gate, ordered placement, input endpoint or output endpoint. -/
def withFixedGap {S : Signature} (i : Instance S) (a b : Threshold) (k : ℕ)
    (hab : a.rat < b.rat) (hb : b.rat ≤ 1)
    (hk : (1 : ℚ) / ((k : ℚ) + 1) ≤ b.rat - a.rat) : GapInstance S :=
  ⟨(i.val, a, b, List.replicate k true), by
    refine ⟨i.property, ?_, hab, hb, ?_⟩
    · intro bit hbit
      simpa using List.eq_of_mem_replicate hbit
    · simpa using hk⟩

@[simp] theorem withFixedGap_native {S : Signature} (i : Instance S)
    (a b : Threshold) (k : ℕ) (hab : a.rat < b.rat) (hb : b.rat ≤ 1)
    (hk : (1 : ℚ) / ((k : ℚ) + 1) ≤ b.rat - a.rat) :
    (withFixedGap i a b k hab hb hk).native = i := rfl

@[simp] theorem withFixedGap_low {S : Signature} (i : Instance S)
    (a b : Threshold) (k : ℕ) (hab : a.rat < b.rat) (hb : b.rat ≤ 1)
    (hk : (1 : ℚ) / ((k : ℚ) + 1) ≤ b.rat - a.rat) :
    (withFixedGap i a b k hab hb hk).low = a.value := rfl

@[simp] theorem withFixedGap_high {S : Signature} (i : Instance S)
    (a b : Threshold) (k : ℕ) (hab : a.rat < b.rat) (hb : b.rat ≤ 1)
    (hk : (1 : ℚ) / ((k : ℚ) + 1) ≤ b.rat - a.rat) :
    (withFixedGap i a b k hab hb hk).high = b.value := rfl

/-- Exact fixed thresholds for the modulus problem, with inverse-gap budget 5. -/
def modulusEmbedding {S : Signature} (i : Instance S) : GapInstance S :=
  withFixedGap i (2, 4) (3, 4) 4
    (by norm_num [Threshold.rat]) (by norm_num [Threshold.rat])
    (by norm_num [Threshold.rat])

/-- Exact fixed thresholds for probability, with inverse-gap budget 6. -/
def probabilityEmbedding {S : Signature} (i : Instance S) : GapInstance S :=
  withFixedGap i (1, 5) (1, 2) 5
    (by norm_num [Threshold.rat]) (by norm_num [Threshold.rat])
    (by norm_num [Threshold.rat])

@[simp] theorem modulusEmbedding_native {S : Signature} (i : Instance S) :
    (modulusEmbedding i).native = i := rfl

@[simp] theorem probabilityEmbedding_native {S : Signature} (i : Instance S) :
    (probabilityEmbedding i).native = i := rfl

@[simp] theorem modulusEmbedding_low {S : Signature} (i : Instance S) :
    (modulusEmbedding i).low = (2 / 5 : ℝ) := by
  norm_num [modulusEmbedding, Threshold.value, Threshold.rat]

@[simp] theorem modulusEmbedding_high {S : Signature} (i : Instance S) :
    (modulusEmbedding i).high = (3 / 5 : ℝ) := by
  norm_num [modulusEmbedding, Threshold.value, Threshold.rat]

@[simp] theorem probabilityEmbedding_low {S : Signature} (i : Instance S) :
    (probabilityEmbedding i).low = (1 / 6 : ℝ) := by
  norm_num [probabilityEmbedding, Threshold.value, Threshold.rat]

@[simp] theorem probabilityEmbedding_high {S : Signature} (i : Instance S) :
    (probabilityEmbedding i).high = (1 / 3 : ℝ) := by
  norm_num [probabilityEmbedding, Threshold.value, Threshold.rat]

noncomputable def nativeVariableModulusGap (G : GateLibrary) : PromiseProblem :=
  variableGapProblem (S := nativeSignature G) Instance.modulus

noncomputable def nativeVariableProbabilityGap (G : GateLibrary) : PromiseProblem :=
  variableGapProblem (S := nativeSignature G) Instance.probability

/-- The modulus embedding preserves both promises on canonical native inputs.
This is an exact semantic embedding, not a machine runtime certificate. -/
theorem modulusEmbedding_promises {G : GateLibrary} (i : Instance (nativeSignature G)) :
    ((nativeVariableModulusGap G).yes (encodeGapInstance (modulusEmbedding i)) ↔
      (nativeModulusGap G).yes (encodeInstance i)) ∧
    ((nativeVariableModulusGap G).no (encodeGapInstance (modulusEmbedding i)) ↔
      (nativeModulusGap G).no (encodeInstance i)) := by
  simp [nativeVariableModulusGap, nativeModulusGap]

/-- The same full native instance yields the exact probability embedding. -/
theorem probabilityEmbedding_promises {G : GateLibrary}
    (i : Instance (nativeSignature G)) :
    ((nativeVariableProbabilityGap G).yes (encodeGapInstance (probabilityEmbedding i)) ↔
      (nativeProbabilityGap G).yes (encodeInstance i)) ∧
    ((nativeVariableProbabilityGap G).no (encodeGapInstance (probabilityEmbedding i)) ↔
      (nativeProbabilityGap G).no (encodeInstance i)) := by
  simp [nativeVariableProbabilityGap, nativeProbabilityGap]

/-- BQP membership for the variable-gap modulus and probability
problems with rational thresholds and a unary gap budget. -/
def VariableGapMembershipClaim (G : GateLibrary) : Prop :=
  InBQP (nativeVariableModulusGap G) ∧ InBQP (nativeVariableProbabilityGap G)

/-- BQP completeness of both variable-gap problems for libraries
outside the three structural classes. -/
def VariableGapDichotomyClaim (G : GateLibrary) : Prop :=
  ¬ InStructuralUnion G →
    BQPComplete (nativeVariableModulusGap G) ∧ BQPComplete (nativeVariableProbabilityGap G)

/-- The complete-endpoint dichotomy combines `MainDichotomyClaim`
with the variable-gap conclusion. -/
def FullMainDichotomyClaim (G : GateLibrary) : Prop :=
  MainDichotomyClaim G ∧ VariableGapDichotomyClaim G

end AdditiveDichotomyRebuild.VariableGapSpecification
