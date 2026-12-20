import AdditiveDichotomyRebuild.BinaryProductGateUpdateCoordinates

/-! The actual product-state serialization fits a uniform linear budget
per wire whenever the represented unary vectors have norm at most two.
The numerator and bit-length bounds are derived from that norm premise. -/
namespace AdditiveDichotomyRebuild.BinaryProductStateSize

open ComputationalBitModel Computability BinaryIntegerArithmetic BinaryComplexFixedPrecision
open BinaryUnaryFixedPrecisionUpdate (VectorData vectorCodec vectorValue)
open BinaryProductGateUpdate (arrayCode)
open BinaryNaturalPower (pack)
open BinaryFramedListFold (stream)

theorem natAbs_le_scaled_two {z : ℤ} (M : ℕ)
    (hz : |BinaryDyadicFixedPrecision.fixedValue z M| ≤ 2) :
    z.natAbs ≤ 2 * 2 ^ M := by
  have hp : (0 : ℝ) < 2 ^ M := by positivity
  have habs : |(z : ℝ)| = (z.natAbs : ℝ) := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs z).symm
  have hreal : (z.natAbs : ℝ) ≤ 2 * 2 ^ M := by
    rw [BinaryDyadicFixedPrecision.fixedValue, abs_div, abs_of_pos hp, habs] at hz
    exact (div_le_iff₀ hp).mp hz
  exact_mod_cast hreal

theorem numerator_natAbs_of_norm_le_two (v : VectorData) (M : ℕ)
    (hv : ‖vectorValue v M‖ ≤ 2) :
    v.1.1.natAbs ≤ 2 * 2 ^ M ∧ v.1.2.natAbs ≤ 2 * 2 ^ M ∧
    v.2.1.natAbs ≤ 2 * 2 ^ M ∧ v.2.2.natAbs ≤ 2 * 2 ^ M := by
  have hzero : ‖value v.1 M‖ ≤ 2 := by
    simpa only [vectorValue, Matrix.cons_val_zero] using
      (PiLp.norm_apply_le (vectorValue v M) 0).trans hv
  have hone : ‖value v.2 M‖ ≤ 2 := by
    simpa only [vectorValue, Matrix.cons_val_one, Matrix.cons_val_zero] using
      (PiLp.norm_apply_le (vectorValue v M) 1).trans hv
  exact ⟨natAbs_le_scaled_two M (by simpa only [value_re] using (Complex.abs_re_le_norm _).trans hzero),
    natAbs_le_scaled_two M (by simpa only [value_im] using (Complex.abs_im_le_norm _).trans hzero),
    natAbs_le_scaled_two M (by simpa only [value_re] using (Complex.abs_re_le_norm _).trans hone),
    natAbs_le_scaled_two M (by simpa only [value_im] using (Complex.abs_im_le_norm _).trans hone)⟩

theorem encodeNat_length_of_le_scaled_two {a : ℕ} (M : ℕ) (ha : a ≤ 2 * 2 ^ M) :
    (encodeNat a).length ≤ M + 2 := by
  apply BinaryNaturalPower.canonical_length_le _ (BinaryAdditionMachine.canonical_encodeNat _)
  rw [BinaryAdditionMachine.valueBits_encodeNat]
  have hp : 0 < (2 : ℕ) ^ M := by positivity
  rw [pow_add]
  norm_num
  omega

theorem integerCodec_length_of_natAbs_le_scaled_two {z : ℤ} (M : ℕ)
    (hz : z.natAbs ≤ 2 * 2 ^ M) : (integerCodec.put z).length ≤ 2 * M + 8 := by
  have h := encodeNat_length_of_le_scaled_two M hz
  simp only [integerCodec_put, pack, List.length_append, length_block, List.length_cons, List.length_nil]
  omega

theorem vectorCodec_length_of_norm_le_two (v : VectorData) (M : ℕ)
    (hv : ‖vectorValue v M‖ ≤ 2) : (vectorCodec.put v).length ≤ 8 * M + 32 := by
  obtain ⟨h00, h01, h10, h11⟩ := numerator_natAbs_of_norm_le_two v M hv
  have hl00 := integerCodec_length_of_natAbs_le_scaled_two M h00
  have hl01 := integerCodec_length_of_natAbs_le_scaled_two M h01
  have hl10 := integerCodec_length_of_natAbs_le_scaled_two M h10
  have hl11 := integerCodec_length_of_natAbs_le_scaled_two M h11
  simp only [vectorCodec, pairCodec, Codec.pair, List.length_append]
  omega

theorem vectorCodec_length_of_norm_le_two_coarse (v : VectorData) (M : ℕ)
    (hv : ‖vectorValue v M‖ ≤ 2) : (vectorCodec.put v).length ≤ 8 * M + 40 := by
  have h := vectorCodec_length_of_norm_le_two v M hv
  omega

theorem stream_length_of_payload_bound (items : List Binary) (C : ℕ)
    (h : ∀ item ∈ items, item.length ≤ C) : (stream items).length ≤ items.length * (2 * C + 1) := by
  induction items with
  | nil => simp
  | cons item items ih =>
      have hh := h item (by simp)
      have ht := ih (fun b hb => h b (by simp [hb]))
      simp only [BinaryFramedListFold.stream_cons, List.length_append, length_block, List.length_cons]
      nlinarith

theorem arrayCode_length_of_norm_le_two {n : ℕ} (v : Fin n → VectorData) (M : ℕ)
    (hv : ∀ i, ‖vectorValue (v i) M‖ ≤ 2) : (arrayCode v).length ≤ n * (16 * M + 81) := by
  have h := stream_length_of_payload_bound (List.ofFn (fun i => vectorCodec.put (v i))) (8 * M + 40)
    (by
      intro word hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact vectorCodec_length_of_norm_le_two_coarse (v i) M (hv i))
  have he : 2 * (8 * M + 40) + 1 = 16 * M + 81 := by omega
  simpa only [arrayCode, List.length_ofFn, he] using h

/-- The common precision is `m+2`, giving exactly the per-wire constant
used by the actual circuit-loop capacity word. -/
theorem common_precision_arrayCode_length {n : ℕ} (v : Fin n → VectorData) (m : ℕ)
    (hv : ∀ i, ‖vectorValue (v i) (m + 2)‖ ≤ 2) :
    (arrayCode v).length ≤ n * (16 * m + 113) := by
  have h := arrayCode_length_of_norm_le_two v (m + 2) hv
  convert h using 1

end AdditiveDichotomyRebuild.BinaryProductStateSize
