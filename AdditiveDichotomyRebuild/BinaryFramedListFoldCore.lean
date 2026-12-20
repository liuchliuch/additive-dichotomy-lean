import AdditiveDichotomyRebuild.BinaryUnaryLengthMachine
import AdditiveDichotomyRebuild.RationalToDyadicFlatten

/-! A physically charged fold of an escaped-block stream. The list counter
is never interpreted as an iteration budget. A finite unary clock is charged
to the actual stream word, and an exhausted stream is a stuttering state.
The size proof accounts for malformed streams and arbitrary initial words. -/
namespace AdditiveDichotomyRebuild.BinaryFramedListFold

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BitMachineComposition
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)

def stream (items : List Binary) : Binary := items.flatMap block

@[simp] theorem stream_nil : stream [] = [] := rfl
@[simp] theorem stream_cons (item : Binary) (items : List Binary) :
    stream (item :: items) = block item ++ stream items := rfl

theorem length_le_stream_length (items : List Binary) : items.length ≤ (stream items).length := by
  induction items with
  | nil => simp
  | cons item items ih =>
    simp only [stream_cons, List.length_cons, List.length_append, length_block]
    omega

def step (f : Binary → Binary) (bits : Binary) : Binary :=
  let acc := firstPayload bits
  let rest := secondPayload bits
  if rest = [] then pack acc []
  else pack (f (pack acc (firstPayload rest))) (afterFirstBlock rest)

@[simp] theorem step_pack_nil (f : Binary → Binary) (acc : Binary) :
    step f (pack acc []) = pack acc [] := by
  simp [step]

@[simp] theorem step_pack_cons (f : Binary → Binary) (acc item : Binary) (items : List Binary) :
    step f (pack acc (stream (item :: items))) =
      pack (f (pack acc item)) (stream items) := by
  have hn : block item ++ stream items ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_append, length_block, List.length_nil] at hl
    omega
  simp only [step, firstPayload_pack, secondPayload_pack, stream_cons, hn, ite_false,
    firstPayload_block_append, afterFirstBlock_block_append]

theorem iterate_step_pack (f : Binary → Binary) (items : List Binary) (acc : Binary)
    (count : ℕ) :
    (step f)^[count] (pack acc (stream items)) =
      pack ((items.take count).foldl (fun a item => f (pack a item)) acc)
        (stream (items.drop count)) := by
  induction count generalizing items acc with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply]
    cases items with
    | nil => simpa using ih [] acc
    | cons item items =>
      rw [step_pack_cons, ih]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.foldl_cons]

/-- Total parsing never creates payload or suffix bits. -/
theorem payload_suffix_length (bits : Binary) :
    (firstPayload bits).length + (afterFirstBlock bits).length ≤ bits.length := by
  induction bits using List.twoStepInduction with
  | nil => simp [firstPayload, readBlock]
  | singleton b => cases b <;> simp [firstPayload, readBlock, afterFirstBlock]
  | cons_cons b c xs ih _ =>
    cases b
    · cases hr : readBlock xs with
      | none => simp [firstPayload, afterFirstBlock, readBlock, hr]
      | some p =>
        rcases p with ⟨payload, rest⟩
        simp only [firstPayload, afterFirstBlock, hr, Option.map_some,
          Option.getD_some] at ih
        simp only [firstPayload, afterFirstBlock, readBlock, hr, Option.map_some,
          Option.getD_some, List.length_cons]
        omega
    · simp [firstPayload, readBlock, afterFirstBlock]

/-- A local, purely numerical accumulator bound. No iteration-time oracle
is assumed; this will discharge the existing actual unary-machine theorem. -/
def LinearAccumulatorGrowth (f : Binary → Binary) (C : ℕ) : Prop :=
  ∀ acc item, (f (pack acc item)).length ≤ acc.length + C * (item.length + 1)

def potential (C : ℕ) (bits : Binary) : ℕ :=
  (firstPayload bits).length + C * (secondPayload bits).length

theorem potential_le_input (C : ℕ) (bits : Binary) :
    potential C bits ≤ (C + 1) * bits.length := by
  have ha := BinaryNaturalPower.firstPayload_length_le bits
  have hr := BinaryNaturalPower.secondPayload_length_le bits
  unfold potential
  nlinarith

theorem potential_step_le {f : Binary → Binary} {C : ℕ}
    (hf : LinearAccumulatorGrowth f C) (bits : Binary) :
    potential C (step f bits) ≤ potential C bits + C := by
  dsimp only [step]
  split_ifs with he
  · simp only [potential, firstPayload_pack, secondPayload_pack, List.length_nil,
      mul_zero]
    omega
  · simp only [potential, firstPayload_pack, secondPayload_pack]
    have hg := hf (firstPayload bits) (firstPayload (secondPayload bits))
    have ht := Nat.mul_le_mul_left C (payload_suffix_length (secondPayload bits))
    nlinarith

theorem potential_iterate_le {f : Binary → Binary} {C : ℕ}
    (hf : LinearAccumulatorGrowth f C) (bits : Binary) (count : ℕ) :
    potential C ((step f)^[count] bits) ≤ potential C bits + C * count := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply']
    have h := potential_step_le hf ((step f)^[count] bits)
    nlinarith

theorem step_length_le {f : Binary → Binary} {C : ℕ}
    (hC : 1 ≤ C) (bits : Binary) :
    (step f bits).length ≤ 2 * potential C (step f bits) + 2 := by
  have hpack (a b : Binary) : (pack a b).length = 2*a.length + 2*b.length + 2 := by
    simp only [pack, List.length_append, length_block]
    omega
  dsimp only [step]
  split_ifs <;>
    simp only [potential, firstPayload_pack, secondPayload_pack, hpack,
      List.length_nil, mul_zero, add_zero]
  · omega
  · nlinarith

theorem iterate_length_le {f : Binary → Binary} {C : ℕ}
    (hf : LinearAccumulatorGrowth f C) (hC : 1 ≤ C) (bits : Binary) (count : ℕ) :
    ((step f)^[count] bits).length ≤
      2 * (C + 1) * bits.length + 2 * C * count + 2 := by
  cases count with
  | zero => simp; nlinarith
  | succ count =>
    rw [Function.iterate_succ_apply']
    have hl := step_length_le (f := f) hC ((step f)^[count] bits)
    have hp := potential_iterate_le hf bits (count + 1)
    rw [Function.iterate_succ_apply'] at hp
    have hi := potential_le_input C bits
    nlinarith

noncomputable def sizePolynomial (C : ℕ) : Polynomial ℕ :=
  Polynomial.C (2 * (C + 1)) * Polynomial.X + 2

theorem intermediateSize {f : Binary → Binary} {C : ℕ}
    (hf : LinearAccumulatorGrowth f C) (hC : 1 ≤ C) :
    PolynomialIntermediateSize (step f) (sizePolynomial C) := by
  intro bits count stage hs
  have hl := iterate_length_le hf hC bits stage
  simp only [sizePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  nlinarith

/-- More generally, the growth contributed by one item can be any fixed
natural-coefficient polynomial of that item's size. -/
def PolynomialAccumulatorGrowth (f : Binary → Binary) (p : Polynomial ℕ) : Prop :=
  ∀ acc item, (f (pack acc item)).length ≤ acc.length + p.eval item.length

theorem remainder_step_le (f : Binary → Binary) (bits : Binary) :
    (secondPayload (step f bits)).length ≤ (secondPayload bits).length := by
  dsimp only [step]
  split_ifs <;> simp only [secondPayload_pack, List.length_nil]
  · omega
  · exact BinaryNaturalPower.afterFirstBlock_length_le _

theorem accumulator_step_le {f : Binary → Binary} {p : Polynomial ℕ}
    (hf : PolynomialAccumulatorGrowth f p) (bits : Binary) :
    (firstPayload (step f bits)).length ≤
      (firstPayload bits).length + p.eval (secondPayload bits).length := by
  dsimp only [step]
  split_ifs <;> simp only [firstPayload_pack]
  · omega
  · exact (hf _ _).trans (Nat.add_le_add_left
      (natPolynomial_eval_mono p (BinaryNaturalPower.firstPayload_length_le _)) _)

theorem iterate_payload_lengths {f : Binary → Binary} {p : Polynomial ℕ}
    (hf : PolynomialAccumulatorGrowth f p) (bits : Binary) (count : ℕ) :
    (secondPayload ((step f)^[count] bits)).length ≤ (secondPayload bits).length ∧
    (firstPayload ((step f)^[count] bits)).length ≤
      (firstPayload bits).length + count * p.eval (secondPayload bits).length := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · exact (remainder_step_le f _).trans ih.1
    · have h := accumulator_step_le hf ((step f)^[count] bits)
      have hp := natPolynomial_eval_mono p ih.1
      nlinarith [ih.2]

theorem step_length_exact (f : Binary → Binary) (bits : Binary) :
    (step f bits).length = 2 * (firstPayload (step f bits)).length +
      2 * (secondPayload (step f bits)).length + 2 := by
  have hpack (a b : Binary) : (pack a b).length = 2*a.length + 2*b.length + 2 := by
    simp only [pack, List.length_append, length_block]
    omega
  dsimp only [step]
  split_ifs <;> simp only [firstPayload_pack, secondPayload_pack, hpack]

theorem iterate_length_le_polynomial_growth {f : Binary → Binary} {p : Polynomial ℕ}
    (hf : PolynomialAccumulatorGrowth f p) (bits : Binary) (count : ℕ) :
    ((step f)^[count] bits).length ≤
      4 * bits.length + 2 * count * p.eval bits.length + 2 := by
  cases count with
  | zero => simp; omega
  | succ count =>
    have hl := iterate_payload_lengths hf bits (count + 1)
    have hi := BinaryNaturalPower.firstPayload_length_le bits
    have hr := BinaryNaturalPower.secondPayload_length_le bits
    have hp := natPolynomial_eval_mono p hr
    rw [Function.iterate_succ_apply', step_length_exact]
    rw [Function.iterate_succ_apply'] at hl
    nlinarith [hl.1, hl.2]

noncomputable def polynomialGrowthSize (p : Polynomial ℕ) : Polynomial ℕ :=
  4 * Polynomial.X + 2 * Polynomial.X * p + 2

theorem intermediateSize_polynomialGrowth {f : Binary → Binary} {p : Polynomial ℕ}
    (hf : PolynomialAccumulatorGrowth f p) :
    PolynomialIntermediateSize (step f) (polynomialGrowthSize p) := by
  intro bits count stage hs
  have hl := iterate_length_le_polynomial_growth hf bits stage
  have hp := natPolynomial_eval_mono p (Nat.le_add_right bits.length count)
  simp only [polynomialGrowthSize, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  nlinarith

def foldStream (f : Binary → Binary) (bits : Binary) : Binary :=
  firstPayload (unaryIteration (step f)
    (pack bits (BinaryUnaryLengthMachine.lengthClock (secondPayload bits))))

/-- Exactly the list fold; the physical stream, including all block
terminators, pays for the clock. No decoded binary counter controls work. -/
theorem foldStream_pack (f : Binary → Binary) (acc : Binary) (items : List Binary) :
    foldStream f (pack acc (stream items)) =
      items.foldl (fun a item => f (pack a item)) acc := by
  unfold foldStream
  simp only [unaryIteration, firstPayload_pack, secondPayload_pack,
    BinaryUnaryLengthMachine.lengthClock_length, iterate_step_pack]
  rw [List.take_of_length_le (length_le_stream_length items)]

end AdditiveDichotomyRebuild.BinaryFramedListFold
