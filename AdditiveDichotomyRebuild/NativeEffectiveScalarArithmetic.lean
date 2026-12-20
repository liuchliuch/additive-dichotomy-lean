import AdditiveDichotomyRebuild.NativeEffectiveCleanControlScalar
import AdditiveDichotomyRebuild.BinaryDyadicFixedPrecisionMachine

/-! The finite programs for a fixed real scalar are closed under the
arithmetic used to compute coefficients of native control recipes. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open ComputationalBitModel Computability BinaryDyadicFixedPrecision
open BinaryIntegerArithmetic BinaryIntegerPolynomial
open BinaryNaturalDivision (bitPolyTime_const)
open FixedMatrixLogPrecision (δ)
noncomputable section
set_option backward.isDefEq.respectTransparency false

def padPrecision (k : ℕ) (bits : Binary) : Binary := bits ++ List.replicate k true

theorem bitPolyTime_padPrecision (k : ℕ) : BitPolyTime (padPrecision k) :=
  bitPolyTime_id.append (bitPolyTime_const _)

@[simp] theorem padPrecision_length (k : ℕ) (bits : Binary) :
    (padPrecision k bits).length = bits.length + k := by
  simp [padPrecision]

theorem delta_add (m k : ℕ) : δ (m+k) = δ m / (2:ℝ)^k := by
  simp only [δ, pow_add, div_div]

theorem delta_succ (m : ℕ) : δ (m+1) = δ m/2 := by
  rw [delta_add, pow_one]

theorem delta_antitone : Antitone δ := by
  intro a b h
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) h

theorem delta_le_one (m : ℕ) : δ m ≤ 1 := by
  have h := delta_antitone (Nat.zero_le m)
  simpa [δ] using h

theorem fixedValue_add (a b : ℤ) (p : ℕ) :
    fixedValue (a+b) p = fixedValue a p + fixedValue b p := by
  simp [fixedValue,add_div]

theorem fixedValue_neg (a : ℤ) (p : ℕ) :
    fixedValue (-a) p = -fixedValue a p := by
  simp [fixedValue,neg_div]

theorem fixedValue_truncate_error (z : ℤ) (p drop : ℕ) :
    |fixedValue (truncateValue z drop) p - fixedValue z (p+drop)| < δ p := by
  have he : fixedValue (truncateValue z drop) p - fixedValue z (p+drop) =
      ((truncateValue z drop : ℝ) - (z:ℝ)/2^drop)/(2:ℝ)^p := by
    simp only [fixedValue,pow_add]
    ring
  rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^p),δ]
  exact div_lt_div_of_pos_right (truncateValue_error z drop) (by positivity)

def ScalarProgram.neg {s : ℝ} (p : ScalarProgram s) : ScalarProgram (-s) where
  guard := p.guard
  output := multiplyFunctions p.output (fun _ => integerCodec.put (-1))
  bitPolyTime := bitPolyTime_multiplyFunctions p.bitPolyTime (bitPolyTime_const _)
  correct := by
    intro bits
    obtain ⟨a,ha,he⟩ := p.correct bits
    refine ⟨-a,?_,?_⟩
    · simp only [multiplyFunctions_formula,ha,partsValue_integerCodec_put,mul_neg, mul_one]
    · rw [fixedValue_neg, show -fixedValue a (bits.length+p.guard) - -s =
          -(fixedValue a (bits.length+p.guard)-s) by ring, abs_neg]
      exact he

def ScalarProgram.add {s t : ℝ} (p : ScalarProgram s) (q : ScalarProgram t) : ScalarProgram (s+t) where
  guard := p.guard+q.guard+1
  output := addFunctions (p.output ∘ padPrecision (q.guard+1))
    (q.output ∘ padPrecision (p.guard+1))
  bitPolyTime := bitPolyTime_addFunctions (p.bitPolyTime.comp (bitPolyTime_padPrecision _))
    (q.bitPolyTime.comp (bitPolyTime_padPrecision _))
  correct := by
    intro bits
    obtain ⟨a,ha,haError⟩ := p.correct (padPrecision (q.guard+1) bits)
    obtain ⟨b,hb,hbError⟩ := q.correct (padPrecision (p.guard+1) bits)
    let precision := bits.length+(p.guard+q.guard+1)
    rw [padPrecision_length,show bits.length+(q.guard+1)+p.guard=precision by
      simp only [precision]; omega] at haError
    rw [padPrecision_length,show bits.length+(p.guard+1)+q.guard=precision by
      simp only [precision]; omega] at hbError
    refine ⟨a+b, ?_, ?_⟩
    · simp only [addFunctions_formula,Function.comp_apply,ha,hb,partsValue_integerCodec_put]
    · change |fixedValue (a+b) precision - (s+t)| ≤ δ bits.length
      rw [fixedValue_add,show fixedValue a precision + fixedValue b precision - (s+t) =
        (fixedValue a precision-s)+(fixedValue b precision-t) by ring]
      have h := abs_add_le (fixedValue a precision-s) (fixedValue b precision-t)
      calc
        _ ≤ δ (bits.length+(q.guard+1)) + δ (bits.length+(p.guard+1)) :=
          h.trans (add_le_add haError hbError)
        _ ≤ δ (bits.length+1) + δ (bits.length+1) := by
          exact add_le_add (delta_antitone (by omega)) (delta_antitone (by omega))
        _ = _ := by rw [delta_succ]; ring

def ScalarProgram.sub {s t : ℝ} (p : ScalarProgram s) (q : ScalarProgram t) : ScalarProgram (s-t) :=
  sub_eq_add_neg s t ▸ p.add q.neg

private theorem product_error (x y s t ε : ℝ) (hx : |x-s| ≤ ε) (hy : |y-t| ≤ ε)
    (hε : ε ≤ 1) :
    |x*y-s*t| ≤ ε*(|s|+|t|+1) := by
  have hyBound : |y| ≤ |t|+1 := by
    have h := abs_add_le (y-t) t
    rw [sub_add_cancel] at h
    linarith
  rw [show x*y-s*t = (x-s)*y+s*(y-t) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  calc
    _ ≤ ε*(|t|+1) + |s| * ε := add_le_add
      (mul_le_mul hx hyBound (abs_nonneg _) ((abs_nonneg _).trans hx))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    _ = _ := by ring

private def productExtra (s t : ℝ) : ℕ :=
  Classical.choose (pow_unbounded_of_one_lt (|s|+|t|+1) (by norm_num : (1:ℝ)<2)) + 2

private theorem productExtra_bounds (s t : ℝ) :
    2 ≤ productExtra s t ∧ 2*(|s|+|t|+1) ≤ (2:ℝ)^productExtra s t := by
  let c := Classical.choose (pow_unbounded_of_one_lt (|s|+|t|+1) (by norm_num : (1:ℝ)<2))
  have h : |s|+|t|+1 < (2:ℝ)^c := Classical.choose_spec
    (pow_unbounded_of_one_lt (|s|+|t|+1) (by norm_num : (1:ℝ)<2))
  change 2 ≤ c+2 ∧ 2*(|s|+|t|+1) ≤ (2:ℝ)^(c+2)
  refine ⟨by omega,?_⟩
  rw [pow_add]
  norm_num
  linarith [show 0 ≤ (2:ℝ)^c by positivity]

private def scalarProductOutput {s t : ℝ} (p : ScalarProgram s) (q : ScalarProgram t) :
    Binary → Binary :=
  truncateOutput ∘ fun bits =>
    multiplyFunctions (p.output ∘ padPrecision (productExtra s t))
      (q.output ∘ padPrecision (productExtra s t)) bits ++ block bits

private theorem bitPolyTime_scalarProductOutput {s t : ℝ}
    (p : ScalarProgram s) (q : ScalarProgram t) : BitPolyTime (scalarProductOutput p q) := by
  unfold scalarProductOutput
  let hp := bitPolyTime_padPrecision (productExtra s t)
  exact bitPolyTime_truncateOutput.comp ((bitPolyTime_multiplyFunctions (p.bitPolyTime.comp hp)
    (q.bitPolyTime.comp hp)).append BinaryCodecMachine.bitPolyTime_block)

def ScalarProgram.mul {s t : ℝ} (p : ScalarProgram s) (q : ScalarProgram t) : ScalarProgram (s*t) where
  guard := 2*productExtra s t+p.guard+q.guard
  output := scalarProductOutput p q
  bitPolyTime := bitPolyTime_scalarProductOutput p q
  correct := by
    intro bits
    let c := productExtra s t
    let L := bits.length
    let K := L+2*c+p.guard+q.guard
    obtain ⟨a,ha,haError⟩ := p.correct (padPrecision c bits)
    obtain ⟨b,hb,hbError⟩ := q.correct (padPrecision c bits)
    simp only [padPrecision_length] at haError hbError
    let x := fixedValue a (L+c+p.guard)
    let y := fixedValue b (L+c+q.guard)
    have hxy : fixedValue (a*b) (K+L) = x*y := by
      unfold x y
      rw [← fixedValue_mul_exponent]
      congr 1
      simp only [K]; omega
    have hc := productExtra_bounds s t
    have hprod := product_error x y s t (δ (L+c)) haError hbError (delta_le_one _)
    have hbnd : δ (L+c)*(|s|+|t|+1) ≤ δ L/2 := by
      rw [delta_add, div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      have hd := mul_le_mul_of_nonneg_left hc.2 (show 0 ≤ δ L/2 by unfold δ; positivity)
      linarith
    refine ⟨truncateValue (a*b) L, ?_, ?_⟩
    · simp only [scalarProductOutput,Function.comp_apply,multiplyFunctions_formula,
        show productExtra s t = c from rfl,ha,hb,partsValue_integerCodec_put,
        truncateOutput_on_encoded,L]
    · have hround := (fixedValue_truncate_error (a*b) K L).le
      rw [hxy] at hround
      have hk : δ K ≤ δ L/2 := by
        rw [← delta_succ]
        apply delta_antitone
        simp only [K]
        omega
      have h := (abs_sub_le (fixedValue (truncateValue (a*b) L) K) (x*y) (s*t)).trans
        (add_le_add (hround.trans hk) (hprod.trans hbnd))
      have hK : L+(2*c+p.guard+q.guard)=K := by simp only [K]; omega
      change |fixedValue (truncateValue (a*b) L) (L+(2*c+p.guard+q.guard))-s*t| ≤ δ L
      rw [hK]
      linarith

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
