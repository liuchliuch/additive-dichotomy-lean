import AdditiveDichotomyRebuild.BinaryIntegerArithmetic
import AdditiveDichotomyRebuild.BinaryNaturalDivision
import AdditiveDichotomyRebuild.Reconstruction.AlgebraicBisectionBits

/-! Numeric bounds for actual integer codec words, including all malformed
inputs accepted by the total positive/negative-parts decoder. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicBisection

open ComputationalBitModel Computability BinaryIntegerArithmetic
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower BinaryNaturalDivision BinaryAdditionMachine
open AdditiveDichotomyReconstruction.AlgebraicBisectionBits
set_option backward.isDefEq.respectTransparency false

theorem afterInteger_length_le (bits : Binary) : (afterInteger bits).length ≤ bits.length :=
  (afterFirstBlock_length_le _).trans (afterFirstBlock_length_le bits)

theorem fits_mono {a b : ℕ} {z : ℤ} (hab : a ≤ b) (hz : fits a z) : fits b z := by
  have hp : (2 : ℤ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
  exact ⟨(neg_le_neg hp).trans hz.1,hz.2.trans_le hp⟩

/-- Each total decoded signed value fits a number of magnitude bits linear
in the physical input length, without any well-formedness assumption. -/
theorem partsValue_fits (bits : Binary) : fits (2 * bits.length + 3) (partsValue bits) := by
  let q := 2 ^ (bits.length + 1)
  have hm : decodeNat (secondPayload bits) < q :=
    (decodeNat_lt_word_bound _).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (secondPayload_length_le bits) 1))
  have hs : decodeNat (firstPayload bits) < q :=
    (decodeNat_lt_word_bound _).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (firstPayload_length_le bits) 1))
  have htwo : 2 ≤ q := by
    change (2 : ℕ) ^ 1 ≤ 2 ^ (bits.length + 1)
    exact Nat.pow_le_pow_right (by decide) (show 1 ≤ bits.length + 1 by omega)
  have hp : decodeNat (positivePayload bits) ≤ q*q := by
    rw [positivePayload_formula,decode_encodeNat]
    exact Nat.mul_le_mul hm.le ((Nat.sub_le _ _).trans hs.le)
  have hn : decodeNat (negativePayload bits) ≤ q*q := by
    rw [negativePayload_formula,decode_encodeNat]
    exact Nat.mul_le_mul hm.le ((Nat.sub_le _ _).trans htwo)
  have hbound : q*q < 2 ^ (2 * bits.length + 3) := by
    dsimp [q]
    rw [← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have hp' : (decodeNat (positivePayload bits) : ℤ) < (2 : ℤ) ^ (2 * bits.length + 3) := by
    exact_mod_cast hp.trans_lt hbound
  have hn' : (decodeNat (negativePayload bits) : ℤ) < (2 : ℤ) ^ (2 * bits.length + 3) := by
    exact_mod_cast hn.trans_lt hbound
  unfold fits partsValue
  constructor <;> omega

theorem encodeNat_natAbs_length_of_fits {b : ℕ} {z : ℤ} (hz : fits b z) :
    (encodeNat z.natAbs).length ≤ b + 1 := by
  apply canonical_length_le _ (canonical_encodeNat _)
  rw [valueBits_encodeNat]
  have hpow : (0 : ℤ) < 2 ^ b := pow_pos (by norm_num) _
  have ha : (z.natAbs : ℤ) < (2 : ℤ) ^ (b+1) := by
    rw [Int.natCast_natAbs,abs_lt]
    rcases hz with ⟨hl,hr⟩
    rw [pow_succ]
    constructor <;> omega
  exact_mod_cast ha

/-- The escaped sign/magnitude encoding has a fixed additive overhead and
at most twice the bounded magnitude-bit length. -/
theorem integerCodec_length_of_fits {b : ℕ} {z : ℤ} (hz : fits b z) :
    (integerCodec.put z).length ≤ 2 * b + 6 := by
  have hlen := encodeNat_natAbs_length_of_fits hz
  simp only [integerCodec_put,pack,List.length_append,length_block,List.length_singleton]
  omega

end AdditiveDichotomyRebuild.BinaryAlgebraicBisection
