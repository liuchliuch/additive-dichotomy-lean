import AdditiveDichotomyRebuild.BinaryAlgebraicBernoulliCount
import AdditiveDichotomyRebuild.BinaryAlgebraicBernoulliMachine

/-! An actual bounded-coin Bernoulli algorithm for every fixed real algebraic
probability. The precision is the physical length of the request. A request
of length `m` uses exactly `m+1` fair bits, with no random-length loop. Its
singleton Boolean output has error at most `2^(-m)` by finite counting. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicBernoulli

open ComputationalBitModel BinaryFiniteCoinSampling
open BinaryNaturalPower (pack)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- The clipping in the implemented threshold cannot increase approximation
error for a target probability in the closed unit interval. -/
theorem threshold_error (p : ℝ) (hp : IsAlgebraic ℚ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) :
    |((min (threshold p hp m) (2^(m+1)) : ℕ):ℝ)/(2:ℝ)^(m+1)-p| ≤
      (2:ℝ)^(-(m:ℤ)) := by
  classical
  by_cases h0 : p = 0
  · subst p
    simp
  by_cases h1 : p = 1
  · subst p
    simp [Nat.cast_pow]
  have he : |(if (approximation p hp m).1 then (-1:ℝ) else 1)*
      ((approximation p hp m).2.1:ℝ)/(2^(m+1):ℕ)-p| ≤ (2:ℝ)^(-(m:ℤ)) := by
    simpa only [ComputationalBitModel.Dyadic.value,approximation_exponent,
      Nat.cast_pow,Nat.cast_ofNat] using approximation_error p hp m
  have h := (clipping_error (approximation p hp m).1 (approximation p hp m).2.1
    (2^(m+1)) (by positivity) p hp0 hp1).trans he
  simpa only [threshold,h0,h1,ite_false,ComputationalBitModel.Dyadic.value,
    approximation_exponent,Nat.cast_pow,Nat.cast_ofNat] using h

/-- Exact probability, obtained from the bijection between fair bitstrings
and the integers below their power-of-two bound. -/
theorem fairProbability_sampleBit_true (p : ℝ) (hp : IsAlgebraic ℚ p) (clock : Binary) :
    fairProbability (clock.length+1)
      (fun seed => sampleBit p hp clock (seedBits seed) = true) =
      ((min (threshold p hp clock.length) (2^(clock.length+1)) : ℕ):ℝ)/
        (2:ℝ)^(clock.length+1) := by
  simpa only [sampleBit,decide_eq_true_eq] using
    fairProbability_threshold (clock.length+1) (threshold p hp clock.length)

theorem fairProbability_sampleBit_true_error (p : ℝ) (hp : IsAlgebraic ℚ p)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (clock : Binary) :
    |fairProbability (clock.length+1)
      (fun seed => sampleBit p hp clock (seedBits seed) = true)-p| ≤
        (2:ℝ)^(-(clock.length:ℤ)) := by
  rw [fairProbability_sampleBit_true]
  exact threshold_error p hp hp0 hp1 clock.length

/-- Complement probabilities are proved by finite subtype counting. -/
theorem fairProbability_complement (m : ℕ) (event : Seed m → Prop) :
    fairProbability m (fun s => ¬event s) = 1-fairProbability m event := by
  classical
  have hc : Fintype.card {s : Seed m // event s} ≤ Fintype.card (Seed m) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  unfold fairProbability
  rw [Fintype.card_subtype_compl, Nat.cast_sub hc, sub_div]
  simp [Seed]

theorem fairProbability_sampleBit_false (p : ℝ) (hp : IsAlgebraic ℚ p) (clock : Binary) :
    fairProbability (clock.length+1)
      (fun seed => sampleBit p hp clock (seedBits seed) = false) =
      1-fairProbability (clock.length+1)
        (fun seed => sampleBit p hp clock (seedBits seed) = true) := by
  have he : (fun seed : Seed (clock.length+1) => sampleBit p hp clock (seedBits seed) = false) =
      (fun seed => ¬sampleBit p hp clock (seedBits seed) = true) := by
    funext seed
    cases sampleBit p hp clock (seedBits seed) <;> simp
  rw [he]
  exact fairProbability_complement _ _

/-- Both Boolean point events have the same quantitative error bound. -/
theorem fairProbability_sampleBit_error (p : ℝ) (hp : IsAlgebraic ℚ p)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (clock : Binary) (b : Bool) :
    |fairProbability (clock.length+1)
      (fun seed => sampleBit p hp clock (seedBits seed) = b)-(if b then p else 1-p)| ≤
        (2:ℝ)^(-(clock.length:ℤ)) := by
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    rw [fairProbability_sampleBit_false]
    have he : 1-fairProbability (clock.length+1)
        (fun seed => sampleBit p hp clock (seedBits seed) = true)-(1-p) =
        -(fairProbability (clock.length+1)
          (fun seed => sampleBit p hp clock (seedBits seed) = true)-p) := by ring
    rw [he,abs_neg]
    exact fairProbability_sampleBit_true_error p hp hp0 hp1 clock
  · exact fairProbability_sampleBit_true_error p hp hp0 hp1 clock

attribute [local irreducible] sampleOutput

/-- One finite machine and one polynomial runtime handle every raw input.
The seed budget is exactly `X+1`, so the requested precision cannot hide a
superpolynomial number of random bits. -/
def bernoulliAlgorithm (p : ℝ) (hp : IsAlgebraic ℚ p) : RandomizedBitAlgorithm := by
  classical
  let M := Classical.choose (bitPolyTime_sampleOutput p hp)
  let q := Classical.choose (Classical.choose_spec (bitPolyTime_sampleOutput p hp))
  have hM : ∀ bits, Nonempty (M.OutputsWithin bits (sampleOutput p hp bits)
      (q.eval bits.length)) :=
    Classical.choose_spec (Classical.choose_spec (bitPolyTime_sampleOutput p hp))
  refine
    { machine := M
      time := q.comp (2*Polynomial.X+2*(Polynomial.X+1)+2)
      coins := Polynomial.X+1
      output := fun clock seed => sampleOutput p hp (pack clock (seedBits seed))
      runs := ?_ }
  intro clock seed
  have h := hM (pack clock (seedBits seed))
  have hlength : (pack clock (seedBits seed)).length =
      2*clock.length+2*(clock.length+1)+2 := by
    simp only [pack,List.length_append,length_block,seedBits,List.length_ofFn,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    omega
  rw [hlength] at h
  simpa only [Codec.pair,binaryCodec,pack,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one] using h

@[simp] theorem bernoulliAlgorithm_coins (p : ℝ) (hp : IsAlgebraic ℚ p) :
    (bernoulliAlgorithm p hp).coins = Polynomial.X+1 := rfl

@[simp] theorem bernoulliAlgorithm_output (p : ℝ) (hp : IsAlgebraic ℚ p) (clock : Binary)
    (seed : Seed ((bernoulliAlgorithm p hp).coins.eval clock.length)) :
    (bernoulliAlgorithm p hp).output clock seed = [sampleBit p hp clock (seedBits seed)] :=
  sampleOutput_pack p hp clock (seedBits seed)

theorem bernoulliAlgorithm_zero (hp : IsAlgebraic ℚ (0:ℝ)) (clock : Binary)
    (seed : Seed ((bernoulliAlgorithm 0 hp).coins.eval clock.length)) :
    (bernoulliAlgorithm 0 hp).output clock seed = [false] :=
  sampleOutput_zero hp clock (seedBits seed)

theorem bernoulliAlgorithm_one (hp : IsAlgebraic ℚ (1:ℝ)) (clock : Binary)
    (seed : Seed ((bernoulliAlgorithm 1 hp).coins.eval clock.length)) :
    (bernoulliAlgorithm 1 hp).output clock seed = [true] := by
  have hseed : (seedBits seed).length = clock.length+1 := by
    simp only [seedBits,List.length_ofFn,bernoulliAlgorithm_coins,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
  exact sampleOutput_one hp clock (seedBits seed) hseed

/-- The actual randomized algorithm satisfies the Bernoulli specification
for either singleton output, including probabilities zero and one. -/
theorem bernoulliAlgorithm_probability_error (p : ℝ) (hp : IsAlgebraic ℚ p)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (clock : Binary) (b : Bool) :
    |fairProbability ((bernoulliAlgorithm p hp).coins.eval clock.length)
      (fun seed => (bernoulliAlgorithm p hp).output clock seed = [b])-
        (if b then p else 1-p)| ≤ (2:ℝ)^(-(clock.length:ℤ)) := by
  change |fairProbability ((Polynomial.X+1 : Polynomial ℕ).eval clock.length)
    (fun seed => sampleOutput p hp (pack clock (seedBits seed)) = [b])-
      (if b then p else 1-p)| ≤ (2:ℝ)^(-(clock.length:ℤ))
  simp only [sampleOutput_pack,List.cons.injEq,and_true]
  have hcoins : (Polynomial.X+1 : Polynomial ℕ).eval clock.length = clock.length+1 := by
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  let probability (n : ℕ) : ℝ := fairProbability n
    (fun seed => sampleBit p hp clock (seedBits seed) = b)
  change |probability ((Polynomial.X+1 : Polynomial ℕ).eval clock.length)-
    (if b then p else 1-p)| ≤ (2:ℝ)^(-(clock.length:ℤ))
  rw [hcoins]
  exact fairProbability_sampleBit_error p hp hp0 hp1 clock b

end
end AdditiveDichotomyRebuild.BinaryAlgebraicBernoulli
