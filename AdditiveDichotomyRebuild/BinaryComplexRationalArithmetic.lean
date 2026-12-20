import AdditiveDichotomyRebuild.BinaryComplexRationalArithmeticMachine
import Mathlib.Analysis.Complex.Norm

/-! Exact arithmetic for complex rational common-denominator encodings.
The algorithms are total on raw strings. Their accepted-prefix specifications
permit noncanonical payloads and any remaining suffix. -/
namespace AdditiveDichotomyRebuild.BinaryComplexRationalArithmetic
open ComputationalBitModel
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem denominator_ne_zero {a : Data} (ha : Valid a) : (a.2.2 : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt ha)

theorem value_addData {a b : Data} (ha : Valid a) (hb : Valid b) :
    value (addData a b) = value a + value b := by
  have ha0 := denominator_ne_zero ha
  have hb0 := denominator_ne_zero hb
  simp only [value, addData, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp
  ring

theorem value_multiplyData {a b : Data} (ha : Valid a) (hb : Valid b) :
    value (multiplyData a b) = value a * value b := by
  have ha0 := denominator_ne_zero ha
  have hb0 := denominator_ne_zero hb
  simp only [value, multiplyData, Int.cast_sub, Int.cast_add, Int.cast_mul, Nat.cast_mul]
  field_simp
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

theorem value_conjugateData (a : Data) :
    value (conjugateData a) = (starRingEnd ℂ) (value a) := by
  simp [value, conjugateData, map_div₀, map_add, map_mul]

private theorem normSqData_eq_multiply (a : Data) :
    normSqData a = multiplyData a (conjugateData a) := by
  rcases a with ⟨ar, ai, ad⟩
  simp [normSqData, multiplyData, conjugateData]
  ring

theorem value_normSqData {a : Data} (ha : Valid a) :
    value (normSqData a) = (Complex.normSq (value a) : ℂ) := by
  rw [normSqData_eq_multiply, value_multiplyData ha (conjugateData_valid ha), value_conjugateData]
  exact Complex.mul_conj (value a)

theorem value_normSqData_norm {a : Data} (ha : Valid a) :
    value (normSqData a) = ((‖value a‖ ^ 2 : ℝ) : ℂ) := by
  rw [value_normSqData ha, Complex.normSq_eq_norm_sq]

/-- Two accepted consecutive records are enough: no canonical encoding and no
empty-suffix hypothesis is required. -/
theorem addOutput_of_get {bits tail suffix : Binary} {a b : Data}
    (ha : codec.get bits = some (a, tail)) (hb : codec.get tail = some (b, suffix)) :
    addOutput bits = codec.put (addData a b) := by
  obtain ⟨hra, htail⟩ := codec_get_components bits tail a ha
  obtain ⟨hrb, _⟩ := codec_get_components tail suffix b hb
  rw [addOutput_formula, hra, htail, hrb]

theorem multiplyOutput_of_get {bits tail suffix : Binary} {a b : Data}
    (ha : codec.get bits = some (a, tail)) (hb : codec.get tail = some (b, suffix)) :
    multiplyOutput bits = codec.put (multiplyData a b) := by
  obtain ⟨hra, htail⟩ := codec_get_components bits tail a ha
  obtain ⟨hrb, _⟩ := codec_get_components tail suffix b hb
  rw [multiplyOutput_formula, hra, htail, hrb]

theorem conjugateOutput_of_get {bits tail : Binary} {a : Data}
    (ha : codec.get bits = some (a, tail)) :
    conjugateOutput bits = codec.put (conjugateData a) := by
  rw [conjugateOutput_formula, (codec_get_components bits tail a ha).1]

theorem normSqOutput_of_get {bits tail : Binary} {a : Data}
    (ha : codec.get bits = some (a, tail)) :
    normSqOutput bits = codec.put (normSqData a) := by
  rw [normSqOutput_formula, (codec_get_components bits tail a ha).1]

/-- An actual polynomial-time total machine and its exact valid-output semantics. -/
theorem add_correct {bits tail suffix : Binary} {a b : Data}
    (hpa : codec.get bits = some (a, tail)) (hpb : codec.get tail = some (b, suffix))
    (ha : Valid a) (hb : Valid b) :
    codec.decode (addOutput bits) = some (addData a b) ∧
      Valid (addData a b) ∧ value (addData a b) = value a + value b := by
  rw [addOutput_of_get hpa hpb, codec.decode_put]
  exact ⟨rfl, addData_valid ha hb, value_addData ha hb⟩

theorem multiply_correct {bits tail suffix : Binary} {a b : Data}
    (hpa : codec.get bits = some (a, tail)) (hpb : codec.get tail = some (b, suffix))
    (ha : Valid a) (hb : Valid b) :
    codec.decode (multiplyOutput bits) = some (multiplyData a b) ∧
      Valid (multiplyData a b) ∧ value (multiplyData a b) = value a * value b := by
  rw [multiplyOutput_of_get hpa hpb, codec.decode_put]
  exact ⟨rfl, multiplyData_valid ha hb, value_multiplyData ha hb⟩

theorem conjugate_correct {bits tail : Binary} {a : Data}
    (hpa : codec.get bits = some (a, tail)) (ha : Valid a) :
    codec.decode (conjugateOutput bits) = some (conjugateData a) ∧
      Valid (conjugateData a) ∧ value (conjugateData a) = (starRingEnd ℂ) (value a) := by
  rw [conjugateOutput_of_get hpa, codec.decode_put]
  exact ⟨rfl, conjugateData_valid ha, value_conjugateData a⟩

theorem normSq_correct {bits tail : Binary} {a : Data}
    (hpa : codec.get bits = some (a, tail)) (ha : Valid a) :
    codec.decode (normSqOutput bits) = some (normSqData a) ∧
      Valid (normSqData a) ∧ value (normSqData a) = ((‖value a‖ ^ 2 : ℝ) : ℂ) := by
  rw [normSqOutput_of_get hpa, codec.decode_put]
  exact ⟨rfl, normSqData_valid ha, value_normSqData_norm ha⟩

end
end AdditiveDichotomyRebuild.BinaryComplexRationalArithmetic
