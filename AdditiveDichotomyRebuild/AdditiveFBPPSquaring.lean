import AdditiveDichotomyRebuild.DyadicSquareEstimation
import AdditiveDichotomyRebuild.EstimationRequestPadding
import AdditiveDichotomyRebuild.RandomizedBitMachinePreprocessing
import AdditiveDichotomyRebuild.PlacementUnitary

/-! Squaring a bounded additive estimator in the actual finite bit model.
Precision requests are transformed by a polynomial-time machine with exact
affine output length, so the fair-coin count remains a polynomial of the
original request length. The output is squared by the actual dyadic machine.
-/
namespace AdditiveDichotomyRebuild.AdditiveFBPPSquaring

open ComputationalBitModel EstimationRequestPadding DyadicSquareEstimation
  BinaryDyadicArithmetic GateSemantics
noncomputable section
set_option backward.isDefEq.respectTransparency false

def squareEstimator (A : RandomizedBitAlgorithm) : RandomizedBitAlgorithm :=
  (A.preprocess bitPolyTime_paddedRequest paddingLength paddedRequest_length_polynomial).postprocess
    bitPolyTime_squareOutput

/-- This is closure of the actual randomized finite-machine estimation
predicate, including its encoded output and failure probability. -/
theorem additiveFBPP_square {S : Signature} {f : Instance S → ℝ}
    (h : AdditiveFBPP f) (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    AdditiveFBPP (fun i => (f i)^2) := by
  obtain ⟨A,hA⟩ := h
  refine ⟨squareEstimator A,?_⟩
  intro i a s
  let req := estimationRequest (encodeInstance i) a s
  let L := req.length
  let a' := 4*L+3
  let s' := L-(encodeInstance i).length
  let C := A.preprocess bitPolyTime_paddedRequest paddingLength paddedRequest_length_polynomial
  have hreq : paddedRequest req = estimationRequest (encodeInstance i) a' s' :=
    paddedRequest_estimationRequest (encodeInstance i) a s
  have hacc : a ≤ L := request_accuracy_le_length (encodeInstance i) a s
  have hfailure : s ≤ s' := request_failure_le_padding (encodeInstance i) a s
  have htol : (1:ℝ)/((a':ℝ)+1) ≤ 1/(4*((a:ℝ)+1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have haccR : (a:ℝ) ≤ (L:ℝ) := by exact_mod_cast hacc
    dsimp [a']
    push_cast
    nlinarith
  have hsource : 1-(1:ℝ)/2^(s'+1) ≤
      fairProbability (A.coins.eval (paddedRequest req).length)
        (fun seed => Approximates (f i) (1/((a':ℝ)+1)) (A.output (paddedRequest req) seed)) := by
    rw [hreq]
    exact hA i a' s'
  have hpre : 1-(1:ℝ)/2^(s'+1) ≤
      fairProbability (C.coins.eval req.length)
        (fun seed => Approximates (f i) (1/((a':ℝ)+1)) (C.output req seed)) :=
    A.preprocess_success_probability bitPolyTime_paddedRequest paddingLength
      paddedRequest_length_polynomial req _ _ hsource
  have hpost := C.postprocess_success_probability bitPolyTime_squareOutput req
    (Approximates (f i) (1/((a':ℝ)+1)))
    (Approximates ((f i)^2) (1/((a:ℝ)+1))) (by
      intro bits hbits
      apply approximates_square (hf0 i) (hf1 i) a bits
      obtain ⟨d,hd,he⟩ := hbits
      exact ⟨d,hd,he.trans htol⟩)
  have hfailureR : (1:ℝ)/2^(s'+1) ≤ 1/2^(s+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.add_le_add_right hfailure 1)
  have hlower : 1-(1:ℝ)/2^(s+1) ≤ 1-1/2^(s'+1) := by linarith
  exact hlower.trans (hpre.trans hpost)

/-- Only one estimator need be implemented for native amplitudes: its
actual dyadic square supplies the probability estimator in the same model. -/
theorem modulus_estimator_gives_probability {G : GateLibrary}
    (h : AdditiveFBPP (S := nativeSignature G) Instance.modulus) :
    AdditiveFBPP (S := nativeSignature G) Instance.probability := by
  change AdditiveFBPP (S := nativeSignature G) (fun i => i.modulus^2)
  apply additiveFBPP_square h
  · intro i
    exact norm_nonneg _
  · intro i
    exact modulus_le_one i.circuit i.input i.output

end
end AdditiveDichotomyRebuild.AdditiveFBPPSquaring
