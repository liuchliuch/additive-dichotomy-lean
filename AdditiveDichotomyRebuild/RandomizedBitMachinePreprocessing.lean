import AdditiveDichotomyRebuild.RandomizedBitMachineComposition
import AdditiveDichotomyRebuild.BitMachineFanout
import AdditiveDichotomyRebuild.BinarySecondBlockDecoder

/-! Actual randomized input preprocessing under an exact polynomial length
formula. A real framed-pair machine transforms the request and retains every
seed bit. The coin polynomial is composed with the exact request-size map. -/
namespace AdditiveDichotomyRebuild.ComputationalBitModel
open BitMachineComposition BitMachineCompositionTransfer
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Canonical bijection for exactly equal seed lengths. -/
def seedCastEquiv {m n : ℕ} (h : m = n) : Seed m ≃ Seed n :=
  Equiv.cast (congrArg Seed h)

@[simp] theorem seedBits_seedCastEquiv {m n : ℕ} (h : m = n) (seed : Seed m) :
    seedBits (seedCastEquiv h seed) = seedBits seed := by
  subst n
  rfl

/-- Fair finite counting is preserved by the canonical seed-length bijection. -/
theorem fairProbability_seedCast {m n : ℕ} (h : m = n) (event : Seed n → Prop) :
    fairProbability m (fun seed => event (seedCastEquiv h seed)) = fairProbability n event := by
  subst n
  exact fairProbability_reindex m (Equiv.refl _) event

/-- Total framed-pair processing, including malformed inputs. Only the first
payload is transformed; the second payload is copied through the real parsers. -/
def preprocessPair (f : Binary → Binary) (bits : Binary) : Binary :=
  (binaryCodec.pair binaryCodec).put (f (firstPayload bits), secondPayload bits)

theorem bitPolyTime_preprocessPair {f : Binary → Binary} (hf : BitPolyTime f) :
    BitPolyTime (preprocessPair f) := by
  have h := (hf.comp bitPolyTime_firstPayload).pair bitPolyTime_secondPayload
  change BitPolyTime (fun bits => binaryCodec.put (f (firstPayload bits)) ++
    binaryCodec.put (secondPayload bits))
  exact h

@[simp] theorem preprocessPair_framed (f : Binary → Binary) (x seed : Binary) :
    preprocessPair f ((binaryCodec.pair binaryCodec).put (x, seed)) =
      (binaryCodec.pair binaryCodec).put (f x, seed) := by
  have hs : secondPayload (block x ++ block seed) = seed := by
    simpa using secondPayload_blocks x seed []
  simp only [preprocessPair, Codec.pair, binaryCodec, firstPayload_block_append, hs]

@[simp] theorem framed_seed_length (x : Binary) {m : ℕ} (seed : Seed m) :
    ((binaryCodec.pair binaryCodec).put (x, seedBits seed)).length = 2 * x.length + 2 * m + 2 := by
  simp only [Codec.pair, binaryCodec, List.length_append, length_block,
    seedBits, List.length_ofFn]
  omega

attribute [local irreducible] fairProbability

namespace RandomizedBitAlgorithm

/-- The exact source seed count after the deterministic request transform. -/
theorem preprocess_seed_length (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (p : Polynomial ℕ) (hlen : ∀ x, (f x).length = p.eval x.length) (x : Binary) :
    (A.coins.comp p).eval x.length = A.coins.eval (f x).length := by
  rw [Polynomial.eval_comp, hlen]

def preprocessSeed (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (p : Polynomial ℕ) (hlen : ∀ x, (f x).length = p.eval x.length) (x : Binary) :
    Seed ((A.coins.comp p).eval x.length) ≃ Seed (A.coins.eval (f x).length) :=
  seedCastEquiv (A.preprocess_seed_length p hlen x)

@[simp] theorem seedBits_preprocessSeed (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (p : Polynomial ℕ) (hlen : ∀ x, (f x).length = p.eval x.length) (x : Binary)
    (seed : Seed ((A.coins.comp p).eval x.length)) :
    seedBits (A.preprocessSeed p hlen x seed) = seedBits seed :=
  seedBits_seedCastEquiv _ _

/-- Length of the actual original framed input to the composed machine. -/
def preprocessInputSize (A : RandomizedBitAlgorithm) (p : Polynomial ℕ) : Polynomial ℕ :=
  2 * Polynomial.X + 2 * A.coins.comp p + 2

/-- Exact length of the intermediate framed request and retained seed. -/
def preprocessMiddleSize (A : RandomizedBitAlgorithm) (p : Polynomial ℕ) : Polynomial ℕ :=
  2 * p + 2 * A.coins.comp p + 2

/-- Runtime is the actual pair-preparation time, the two transfer passes,
and the original randomized machine time at the transformed request size. -/
def preprocessTime (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (p : Polynomial ℕ) : Polynomial ℕ :=
  (bitPolyTime_preprocessPair hf).choose_spec.choose.comp (preprocessInputSize A p) +
    2 * preprocessMiddleSize A p + 2 + A.time.comp p

/-- Genuine finite-machine randomized preprocessing. The only length input
is an exact formula for the already polynomial-time deterministic transform. -/
def preprocess (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (p : Polynomial ℕ) (hlen : ∀ x, (f x).length = p.eval x.length) :
    RandomizedBitAlgorithm where
  machine := combinedMachine (bitPolyTime_preprocessPair hf).choose A.machine
  time := preprocessTime A hf p
  coins := A.coins.comp p
  output x seed := A.output (f x) (A.preprocessSeed p hlen x seed)
  runs x seed := by
    let seed' := A.preprocessSeed p hlen x seed
    obtain ⟨first⟩ := (bitPolyTime_preprocessPair hf).choose_spec.choose_spec
      ((binaryCodec.pair binaryCodec).put (x, seedBits seed))
    have hprep : preprocessPair f ((binaryCodec.pair binaryCodec).put (x, seedBits seed)) =
        (binaryCodec.pair binaryCodec).put (f x, seedBits seed') := by
      rw [preprocessPair_framed, seedBits_preprocessSeed]
    rw [hprep] at first
    obtain ⟨second⟩ := A.runs (f x) seed'
    let run := BitMachineComposition.outputsWithin
      (bitPolyTime_preprocessPair hf).choose A.machine first second
    refine ⟨{ run with steps_le_m := ?_ }⟩
    have hsteps := run.steps_le_m
    have hi : ((binaryCodec.pair binaryCodec).put (x, seedBits seed)).length =
        (preprocessInputSize A p).eval x.length := by
      simp [preprocessInputSize, framed_seed_length]
    have hm : ((binaryCodec.pair binaryCodec).put (f x, seedBits seed')).length =
        (preprocessMiddleSize A p).eval x.length := by
      simp [preprocessMiddleSize, framed_seed_length, hlen]
    calc
      run.steps ≤ (bitPolyTime_preprocessPair hf).choose_spec.choose.eval
          ((binaryCodec.pair binaryCodec).put (x, seedBits seed)).length +
          (2 * ((binaryCodec.pair binaryCodec).put (f x, seedBits seed')).length + 2) +
          A.time.eval (f x).length := hsteps
      _ = (preprocessTime A hf p).eval x.length := by
        simp only [hi, hm, hlen x, preprocessTime, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_comp]
        omega

@[simp] theorem preprocess_coins (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (p : Polynomial ℕ) (hlen : ∀ x, (f x).length = p.eval x.length) :
    (A.preprocess hf p hlen).coins = A.coins.comp p := rfl

@[simp] theorem preprocess_output (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (p : Polynomial ℕ) (hlen : ∀ x, (f x).length = p.eval x.length)
    (x : Binary) (seed : Seed ((A.coins.comp p).eval x.length)) :
    (A.preprocess hf p hlen).output x seed =
      A.output (f x) (A.preprocessSeed p hlen x seed) := rfl

@[simp] theorem preprocess_machine (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (p : Polynomial ℕ) (hlen : ∀ x, (f x).length = p.eval x.length) :
    (A.preprocess hf p hlen).machine =
      combinedMachine (bitPolyTime_preprocessPair hf).choose A.machine := rfl

/-- The complete concrete composite execution for every original fair seed. -/
theorem preprocess_runs (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (p : Polynomial ℕ) (hlen : ∀ x, (f x).length = p.eval x.length)
    (x : Binary) (seed : Seed ((A.coins.comp p).eval x.length)) :
    Nonempty ((combinedMachine (bitPolyTime_preprocessPair hf).choose A.machine).OutputsWithin
      ((binaryCodec.pair binaryCodec).put (x, seedBits seed))
      (A.output (f x) (A.preprocessSeed p hlen x seed))
      ((preprocessTime A hf p).eval x.length)) :=
  (A.preprocess hf p hlen).runs x seed

/-- Exact finite output-event pullback to the source algorithm on the
transformed request; seed casting changes neither bits nor probability. -/
theorem preprocess_fairProbability (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (p : Polynomial ℕ) (hlen : ∀ x, (f x).length = p.eval x.length)
    (x : Binary) (event : Binary → Prop) :
    fairProbability ((A.preprocess hf p hlen).coins.eval x.length)
        (fun seed => event ((A.preprocess hf p hlen).output x seed)) =
      fairProbability (A.coins.eval (f x).length) (fun seed => event (A.output (f x) seed)) := by
  change fairProbability ((A.coins.comp p).eval x.length)
      (fun seed => event (A.output (f x)
        (seedCastEquiv (A.preprocess_seed_length p hlen x) seed))) = _
  exact fairProbability_seedCast (A.preprocess_seed_length p hlen x)
    (fun seed : Seed (A.coins.eval (f x).length) => event (A.output (f x) seed))

/-- Any source success probability lower bound transfers without loss. -/
theorem preprocess_success_probability (A : RandomizedBitAlgorithm) {f : Binary → Binary}
    (hf : BitPolyTime f) (p : Polynomial ℕ) (hlen : ∀ x, (f x).length = p.eval x.length)
    (x : Binary) (event : Binary → Prop) (q : ℝ)
    (hq : q ≤ fairProbability (A.coins.eval (f x).length)
      (fun seed => event (A.output (f x) seed))) :
    q ≤ fairProbability ((A.preprocess hf p hlen).coins.eval x.length)
      (fun seed => event ((A.preprocess hf p hlen).output x seed)) := by
  rw [preprocess_fairProbability]
  exact hq

end RandomizedBitAlgorithm
end
end AdditiveDichotomyRebuild.ComputationalBitModel
