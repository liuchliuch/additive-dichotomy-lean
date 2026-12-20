import AdditiveDichotomyRebuild.BinaryFiniteCoinSamplingMachine
import AdditiveDichotomyRebuild.BinaryFiniteCoinSamplingCount

/-!
# Bounded fair-coin modulo sampling with actual runtime and error bounds

The deterministic machine is specified on all seed lengths. Its exact
`m`-coin distribution is the pushforward of the proved positional-binary
bijection, and every event differs from uniform `Fin N` by at most `N/2^m`.
A constructed `RandomizedBitAlgorithm` supports every polynomial coin
budget. The uniform request interface charges unary precision explicitly.
-/
namespace AdditiveDichotomyRebuild.BinaryFiniteCoinSampling

open ComputationalBitModel Computability BinaryAdditionMachine
open BinaryNaturalPower (pack)
open BinaryBlockDecoderMachine
attribute [local irreducible] sampleBlocks

/-- Membership of a machine output in a finite event is stated using the
actual canonical natural-code output, not a hidden random variable. -/
def outputEvent {N : ℕ} (E : Fin N → Prop) (bits : Binary) : Prop :=
  ∃ y : Fin N, E y ∧ bits = natCodec.put y.val

theorem outputEvent_put {N : ℕ} (E : Fin N → Prop) (x : Fin N) :
    outputEvent E (natCodec.put x.val) ↔ E x := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hd := congrArg natCodec.decode he
    simp only [Codec.decode_put, Option.some.injEq] at hd
    have hxy : x = y := Fin.ext hd
    simpa only [hxy] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Exact output formula for every seed, before any counting argument. -/
theorem sample_seed_exact (m N : ℕ) (request : Binary) (hN : 0 < N)
    (hrequest : decodeNat (firstPayload request) = N) (seed : Seed m) :
    sampleBlocks (pack request (seedBits seed)) =
      natCodec.put (moduloResidue hN (seedValue seed)).val := by
  rw [sampleBlocks_formula request (seedBits seed) (by rw [hrequest]; exact hN), hrequest]
  rfl

/-- Exact `m` fair coins, arbitrary event, and the actual encoded machine
output. The proof transports finite counting through the actual seed-value
bijection and applies the independently proved quotient/residue count bound. -/
theorem seed_modulo_event_error (m N : ℕ) (request : Binary) (hN : 0 < N)
    (hrequest : decodeNat (firstPayload request) = N) (E : Fin N → Prop) :
    |fairProbability m (fun seed => outputEvent E (sampleBlocks (pack request (seedBits seed)))) -
      (uniformEventCard E : ℝ) / N| ≤ (N : ℝ) / (2 : ℝ) ^ m := by
  classical
  have hevent : (fun seed : Seed m => outputEvent E (sampleBlocks (pack request (seedBits seed)))) =
      (fun seed : Seed m => E (moduloResidue hN (seedValue seed))) := by
    funext seed
    apply propext
    rw [sample_seed_exact m N request hN hrequest seed]
    exact outputEvent_put E _
  rw [hevent, fairProbability_seedValue m (fun x => E (moduloResidue hN x))]
  simpa only [moduloEventCard, Nat.cast_pow, Nat.cast_ofNat] using
    modulo_event_error (2 ^ m) N (by positivity) hN E

/-- Every polynomial coin budget is realized by the constructed bounded
randomized machine, with the same event bound at its actual seed length. -/
theorem samplingAlgorithm_event_error (coins : Polynomial ℕ) (N : ℕ)
    (request : Binary) (hN : 0 < N)
    (hrequest : decodeNat (firstPayload request) = N) (E : Fin N → Prop) :
    |fairProbability ((samplingAlgorithm coins).coins.eval request.length)
        (fun seed => outputEvent E ((samplingAlgorithm coins).output request seed)) -
      (uniformEventCard E : ℝ) / N| ≤
        (N : ℝ) / (2 : ℝ) ^ (coins.eval request.length) := by
  change |fairProbability (coins.eval request.length)
      (fun seed => outputEvent E (sampleBlocks (pack request (seedBits seed)))) -
    (uniformEventCard E : ℝ) / N| ≤ (N : ℝ) / (2 : ℝ) ^ (coins.eval request.length)
  exact seed_modulo_event_error (coins.eval request.length) N request hN hrequest E

/-- The exact requested-coin instance of the same deterministic finite
machine. This is a constructed algorithm, not a runtime assumption. -/
theorem precisionSampler_event_error (m N : ℕ) (request : Binary) (hN : 0 < N)
    (hrequest : decodeNat (firstPayload request) = N) (E : Fin N → Prop) :
    |fairProbability ((precisionSampler m).coins.eval request.length)
        (fun seed => outputEvent E ((precisionSampler m).output request seed)) -
      (uniformEventCard E : ℝ) / N| ≤ (N : ℝ) / (2 : ℝ) ^ m := by
  have h := samplingAlgorithm_event_error (Polynomial.C m) N request hN hrequest E
  simpa only [precisionSampler, Polynomial.eval_C] using h

/-- A single uniform randomized algorithm accepts a positive natural
modulus together with unary precision. It uses one fair coin per request
bit; since this is at least the requested precision, the advertised
`N/2^precision` error follows from the stronger actual-seed bound. -/
theorem uniformSampler_request_error (N precision : ℕ) (hN : 0 < N) (E : Fin N → Prop) :
    |fairProbability ((uniformSampler).coins.eval (samplingRequest N precision).length)
        (fun seed => outputEvent E ((uniformSampler).output (samplingRequest N precision) seed)) -
      (uniformEventCard E : ℝ) / N| ≤ (N : ℝ) / (2 : ℝ) ^ precision := by
  have h := samplingAlgorithm_event_error Polynomial.X N (samplingRequest N precision)
    hN (request_modulus N precision) E
  have hcoin : precision ≤ Polynomial.X.eval (samplingRequest N precision).length := by
    simpa using request_precision_le_length N precision
  have hpow : (2 : ℝ) ^ precision ≤ (2 : ℝ) ^
      (Polynomial.X.eval (samplingRequest N precision).length) := by
    gcongr
    norm_num
  have hden : (N : ℝ) / (2 : ℝ) ^ (Polynomial.X.eval (samplingRequest N precision).length) ≤
      (N : ℝ) / (2 : ℝ) ^ precision :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hpow
  exact h.trans hden

end AdditiveDichotomyRebuild.BinaryFiniteCoinSampling
