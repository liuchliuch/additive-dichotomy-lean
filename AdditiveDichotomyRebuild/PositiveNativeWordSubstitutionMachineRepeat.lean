import AdditiveDichotomyRebuild.PositiveNativeWordCodecDispatch
import AdditiveDichotomyRebuild.BinaryCappedFold
import AdditiveDichotomyRebuild.BinaryProductStateSizeClock

/-! Physically clocked repetition of an actual original native application.
The loop appends one fixed complete letter code per input symbol. -/
namespace AdditiveDichotomyRebuild.PositiveNativeWordSubstitutionMachine

open GateSemantics PositiveWordSubstitution PositiveNativeWordCodec ComputationalBitModel
open Computability BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)

/-- A fixed finite machine appends one original native application. -/
noncomputable def appendApplication {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (bits : Binary) : Binary :=
  bits ++ (applicationCodec G n).put a

theorem bitPolyTime_appendApplication {G : GateLibrary} {n : ℕ} (a : GateApplication G n) :
    BitPolyTime (appendApplication a) :=
  bitPolyTime_id.append (bitPolyTime_const _)

theorem appendApplication_iterate_length {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (bits : Binary) (count : ℕ) :
    ((appendApplication a)^[count] bits).length =
      bits.length + count * ((applicationCodec G n).put a).length := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply']
    simp only [appendApplication, List.length_append, ih, Nat.succ_mul]
    omega

theorem appendApplication_intermediateSize {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) :
    PolynomialIntermediateSize (appendApplication a)
      (Polynomial.C (((applicationCodec G n).put a).length + 1) * Polynomial.X) := by
  intro bits count stage hs
  rw [appendApplication_iterate_length]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hm := Nat.mul_le_mul_right (((applicationCodec G n).put a).length) hs
  nlinarith

noncomputable def repeatApplicationStream {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (clock : Binary) : Binary :=
  unaryIteration (appendApplication a) (pack [] clock)

theorem bitPolyTime_repeatApplicationStream {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) : BitPolyTime (repeatApplicationStream a) := by
  have h := (bitPolyTime_appendApplication a).unaryIteration _ (appendApplication_intermediateSize a)
  unfold repeatApplicationStream
  simpa only [Function.comp_def, pack, binaryCodec, id_eq] using
    h.comp ((bitPolyTime_const []).pair bitPolyTime_id)

theorem appendApplication_iterate {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (count : ℕ) (acc : Binary) :
    (appendApplication a)^[count] acc =
      acc ++ (List.replicate count a).flatMap (applicationCodec G n).put := by
  induction count generalizing acc with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply, appendApplication, ih]
    simp only [List.replicate_succ, List.flatMap_cons, List.append_assoc]

@[simp] theorem repeatApplicationStream_formula {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (clock : Binary) :
    repeatApplicationStream a clock =
      (List.replicate clock.length a).flatMap (applicationCodec G n).put := by
  simp only [repeatApplicationStream, unaryIteration, firstPayload_pack, secondPayload_pack,
    appendApplication_iterate, List.nil_append]

/-- The length header is computed by the existing physical unary-to-binary
machine, then followed by the repetitions of the original application. -/
noncomputable def repeatApplicationOutput {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (clock : Binary) : Binary :=
  block (RationalToDyadic.lengthPayload clock) ++ repeatApplicationStream a clock

theorem bitPolyTime_repeatApplicationOutput {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) : BitPolyTime (repeatApplicationOutput a) :=
  (BinaryCodecMachine.bitPolyTime_block.comp RationalToDyadic.bitPolyTime_lengthPayload).append
    (bitPolyTime_repeatApplicationStream a)

@[simp] theorem repeatApplicationOutput_encoded {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (clock : Binary) :
    repeatApplicationOutput a clock = encodeCircuit (List.replicate clock.length a) := by
  simp only [repeatApplicationOutput, RationalToDyadic.lengthPayload_formula,
    repeatApplicationStream_formula, encodeCircuit, circuitCodec, Codec.list, natCodec,
    List.length_replicate]

/-- One actual signed input occurrence becomes a positive native block.
The only variable repetition bound is the physical output clock of q. -/
noncomputable def replacementOutput (G : GateLibrary) (n : ℕ)
    (q : Fin G.size → Binary → Binary) : Binary → Binary :=
  signedDispatch G n secondPayload (fun _ => encodeCircuit ([] : Circuit G n))
    (fun a bits => if a.inverse then
      repeatApplicationOutput a.application (q a.application.gate (firstPayload bits))
      else encodeCircuit [a.application])

theorem bitPolyTime_replacementOutput (G : GateLibrary) (n : ℕ)
    (q : Fin G.size → Binary → Binary) (hq : ∀ g, BitPolyTime (q g)) :
    BitPolyTime (replacementOutput G n q) := by
  apply bitPolyTime_signedDispatch G n bitPolyTime_secondPayload (bitPolyTime_const _)
  intro a
  cases h : a.inverse
  · simpa only [h, Bool.false_eq_true, ite_false] using
      bitPolyTime_const (encodeCircuit [a.application])
  · simpa only [h, ite_true, Function.comp_def] using
      (bitPolyTime_repeatApplicationOutput a.application).comp
        ((hq a.application.gate).comp bitPolyTime_firstPayload)

@[simp] theorem replacementOutput_encoded {G : GateLibrary} {n : ℕ}
    (q : Fin G.size → Binary → Binary) (parameters : Binary) (a : SignedApplication G n) :
    replacementOutput G n q (pack parameters (signedApplicationPayload a)) =
      encodeCircuit (replacement (fun g => (q g parameters).length) a) := by
  unfold replacementOutput
  rw [signedDispatch_exact G n _ _ _ _ a (secondPayload_pack _ _)]
  simp only [firstPayload_pack]
  cases h : a.inverse <;>
    simp only [h, Bool.false_eq_true, ite_false, ite_true, repeatApplicationOutput_encoded,
      replacement]

end AdditiveDichotomyRebuild.PositiveNativeWordSubstitutionMachine
