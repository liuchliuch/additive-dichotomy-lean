import AdditiveDichotomyRebuild.NativeSignedCompiler
import AdditiveDichotomyRebuild.NativeCompilerBaseCorrectness
import AdditiveDichotomyRebuild.NativeCompilerChildren

/-! Correctness of the actual signed compiler. The physical cap admits each
computed target and each returned word, so the stack interpreter computes
the same refinement on valid inputs. -/
namespace AdditiveDichotomyRebuild.NativeSignedCompiler

open GateSemantics ComputationalBitModel PositiveWordSubstitution PositiveNativeWordCodec
open NativeCompilerStages NativeCompilerClocks NativeCompilerAccuracy NativeCompilerSize
open NativeCompilerChildren NativeCompilerOutput NativeLocalMatrixLog CommutatorRefinementSchedule
open BinaryBranchingRecursion BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryFixedComplexMatrix BinaryFiniteAlgebraicMatrixLog SignedWordPerfectCorrection
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryProductStateSize (repeatFixed_length)
open FixedMatrixLogPrecision (δ)
open NativeWordCoordinateComputation (delta_mono delta_le_one delta_nonneg)
open scoped Matrix.Norms.L2Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

attribute [local irreducible] precision accuracySchedule initialNet

variable {G : GateLibrary} {n : ℕ} {H : Submonoid (QubitMatrix n)}
  {hclosed : IsClosed (H : Set (QubitMatrix n))}
variable (p : Configuration G n H hclosed)

private theorem precision_length_mono (ctx small large : Binary)
    (hsmall : small.length ≤ large.length)
    (hlarge : large.length ≤ refinementDepth ctx.length) :
    (precision p ctx small).length ≤ (precision p ctx large).length := by
  rw [precision_length_of_le p ctx _ (hsmall.trans hlarge),
    precision_length_of_le p ctx _ hlarge]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hsmall)

private theorem indexed_target_norm_le_two (p : Configuration G n H hclosed)
    (clock : Binary) (A : Data (dimension n))
    (U : QubitMatrix n) (hU : U ∈ H) {q : ℕ}
    (herror : operatorNorm (targetValue n (pack clock ((matrixCodec (dimension n)).put A))-U) ≤ δ q) :
    operatorNorm (matrixValue A clock.length) ≤ 2 := by
  let X := unindexedValue (Bits n) A clock.length
  simp only [targetValue, firstPayload_pack, secondPayload_pack, rawMatrix_put] at herror
  change operatorNorm (X-U) ≤ δ q at herror
  have hU' : ‖U‖ = 1 := CStarRing.norm_of_mem_unitary (p.unitary_mem hU)
  have herr := (show ‖X-U‖ ≤ δ q from herror).trans (delta_le_one q)
  have hX : ‖X‖ ≤ 2 := by
    rw [show X = (X-U)+U from (sub_add_cancel X U).symm]
    exact (norm_add_le _ _).trans (by rw [hU']; linarith)
  have hin := StarAlgEquiv.norm_map (indexEquiv (Bits n)) X
  change ‖indexEquiv (Bits n) (unindexedValue (Bits n) A clock.length)‖ = ‖X‖ at hin
  rw [indexEquiv_unindexedValue] at hin
  rw [operatorNorm_eq, hin]
  exact hX

private theorem child_le_matrixCap (ctx depth target first clock : Binary)
    (hdepth : depth.length ≤ (depthClock ctx).length)
    (i : Fin (p.flow.size+p.flow.size)) (A : Data (dimension n))
    (hencoded : child p i (childRequest ctx depth target first) =
      pack clock ((matrixCodec (dimension n)).put A))
    (hnorm : operatorNorm (matrixValue A clock.length) ≤ 2) :
    (child p i (childRequest ctx depth target first)).length ≤ (matrixCap p ctx).length := by
  have hprec := precision_length_mono p ctx depth (depthClock ctx) hdepth (depthClock_length ctx).le
  have hl := child_clock_length p ctx depth target first i
  rw [hencoded, firstPayload_pack] at hl
  have hclock : clock.length ≤ 12*(precision p ctx (depthClock ctx)).length+factorClockOverhead n := by
    rw [hl, factorClockOverhead]
    omega
  rw [hencoded]
  calc
    _ ≤ (8*dimension n*dimension n+2)*clock.length+40*dimension n*dimension n+4 :=
      packedMatrix_length_of_operatorNorm clock A hnorm
    _ = packedMatrixSlope n * clock.length + packedMatrixOverhead n := by
      unfold packedMatrixSlope packedMatrixOverhead
      ring
    _ ≤ packedMatrixSlope n * (12*(precision p ctx (depthClock ctx)).length+factorClockOverhead n)
        + packedMatrixOverhead n :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hclock) _
    _ = (matrixCap p ctx).length := by
      simp only [matrixCap, List.length_append, repeatFixed_length, List.length_replicate]
      ring

/-- At any permitted depth the actual output word reaches the exact target
within the geometric error schedule. The encoded target may be inexact. -/
theorem solve_correct (cap ctx depth target : Binary)
    (hwordCap : (wordCap p ctx).length ≤ cap.length)
    (hmatrixCap : (matrixCap p ctx).length ≤ cap.length)
    (hdepth : depth.length ≤ (depthClock ctx).length)
    (U : QubitMatrix n) (hU : U ∈ H)
    (herr : operatorNorm (targetValue n target-U) ≤ δ (precision p ctx depth).length) :
    ∃ w : SignedWord G n, solve (calls p) cap ctx depth target = encodeSignedWord w ∧
      evaluateSigned w ∈ H ∧ operatorNorm (evaluateSigned w-U) ≤ δ (startBits p+depth.length) ∧
      w.length ≤ wordBound p depth.length := by
  induction depth generalizing target U with
  | nil =>
    obtain ⟨w, hw, hwMem, hwErr, hwLen⟩ := base_correct p ctx target U hU herr
    have hlen : w.length ≤ wordBound p 0 := by simpa [wordBound] using hwLen
    have hwCap := (encodedWord_le_wordCap p ctx [] hdepth w hlen).trans hwordCap
    refine ⟨w, ?_, hwMem, ?_, hlen⟩
    · rw [solve_nil]
      change clip cap (base p (pack ctx target)) = _
      rw [hw, clip_eq_of_length_le hwCap]
    · simpa only [startingError, List.length_nil, Nat.add_zero] using hwErr
  | cons token depth ih =>
    have htail : depth.length ≤ (depthClock ctx).length := (Nat.le_succ _).trans hdepth
    have hdepth' : (token :: depth).length ≤ refinementDepth ctx.length := by
      simpa only [depthClock_length] using hdepth
    have hfalse : (false :: depth).length ≤ refinementDepth ctx.length := hdepth'
    have hprecision := precision_length_mono p ctx depth (token::depth) (Nat.le_succ _) hdepth'
    have htailErr := herr.trans (delta_mono _ _ hprecision)
    obtain ⟨w, hw, hwMem, hwErr, hwLen⟩ := ih target htail U hU htailErr
    have htwice : δ (startBits p+depth.length) ≤ 2*δ (startBits p+depth.length) := by
      linarith [delta_nonneg (startBits p+depth.length)]
    have hwErr' := hwErr.trans htwice
    have hsamePrecision : (precision p ctx (false::depth)).length =
        (precision p ctx (token::depth)).length := by
      rw [precision_length_of_le p ctx _ hfalse, precision_length_of_le p ctx _ hdepth']
      rfl
    have hFalseErr : operatorNorm (targetValue n target-U) ≤ δ (precision p ctx (false::depth)).length := by
      rw [hsamePrecision]
      exact herr
    let req := childRequest ctx depth target (encodeSignedWord w)
    have hchildren (i : Fin (p.flow.size+p.flow.size)) :
        ∃ v : SignedWord G n, solve (calls p) cap ctx depth (clip cap (child p i req)) = encodeSignedWord v ∧
          evaluateSigned v ∈ H ∧
          operatorNorm (evaluateSigned v-childSource p U w i) ≤ δ (startBits p+depth.length) ∧
          v.length ≤ wordBound p depth.length := by
      obtain ⟨A, hpacked, hchildErr⟩ := child_correct p ctx depth target U hU w hwMem hwErr'
        hFalseErr hfalse i
      change child p i req = _ at hpacked
      change operatorNorm (targetValue n (child p i req)-childSource p U w i) ≤ _ at hchildErr
      have hchildMem := childSource_mem p U w i
      have hnorm := indexed_target_norm_le_two p _ A _ hchildMem
        (q := (precision p ctx depth).length) (by rw [← hpacked]; exact hchildErr)
      have hcap := (child_le_matrixCap p ctx depth target (encodeSignedWord w) _ htail i A
        hpacked hnorm).trans hmatrixCap
      rw [clip_eq_of_length_le hcap]
      exact ih _ htail _ hchildMem hchildErr
    choose v hv hvMem hvErr hvLen using hchildren
    let u₁ (i : Fin p.flow.size) := v (leftSlot p.flow.size i)
    let u₂ (i : Fin p.flow.size) := v (rightSlot p.flow.size i)
    let X := matrixLog (NativeFlowWordCorrection.residual U w)
    have hu₁ (i : Fin p.flow.size) :
        ‖evaluateSigned (u₁ i)-NativeFlowWordCorrection.leftFactor p.flow X i‖ ≤
          2*δ (startBits p+depth.length) := by
      simpa only [u₁, leftSlot, childSource, Fin.addCases_left, X, operatorNorm_eq] using
        (hvErr (leftSlot p.flow.size i)).trans htwice
    have hu₂ (i : Fin p.flow.size) :
        ‖evaluateSigned (u₂ i)-NativeFlowWordCorrection.rightFactor p.flow X i‖ ≤
          2*δ (startBits p+depth.length) := by
      simpa only [u₂, rightSlot, childSource, Fin.addCases_right, X, operatorNorm_eq] using
        (hvErr (rightSlot p.flow.size i)).trans htwice
    have hr : 2*δ (startBits p+depth.length) ≤
        NativeFlowWordCorrection.radius p.unitary_mem p.star_mem p.flow := by
      simpa only [startBits] using twice_error_le_radius (accuracySchedule p) depth.length
    obtain ⟨hjoinMem, hjoinErr, hjoinLen⟩ := NativeFlowWordCorrection.refine_correct
      p.unitary_mem p.star_mem p.flow U w hU hwMem hr
      (by simpa only [operatorNorm_eq] using hwErr') u₁ u₂
      (fun i => hvMem (leftSlot p.flow.size i)) (fun i => hvMem (rightSlot p.flow.size i))
      hu₁ hu₂ hwLen (fun i => hvLen (leftSlot p.flow.size i)) (fun i => hvLen (rightSlot p.flow.size i))
    let result := w ++ finiteCorrectionWord u₁ u₂
    have hlen : result.length ≤ wordBound p (token::depth).length := by
      refine hjoinLen.trans ?_
      simp only [wordBound, wordFactor, List.length_cons, pow_succ]
      exact le_of_eq (by ring)
    have hcap := (encodedWord_le_wordCap p ctx (token::depth) hdepth result hlen).trans hwordCap
    have hrefined : NativeFlowWordCorrection.constant p.flow * (2*δ (startBits p+depth.length)) *
        Real.sqrt (2*δ (startBits p+depth.length)) ≤ δ (startBits p+(token::depth).length) := by
      simpa only [startBits, List.length_cons] using refinement_error (accuracySchedule p)
        (NativeFlowWordCorrection.constant_nonneg p.flow) depth.length
    refine ⟨result, ?_, hjoinMem, ?_, hlen⟩
    · rw [solve_cons, hw]
      change clip cap (finish G n p.flow.size (pack ctx (BinaryFramedListFold.stream
        ((List.ofFn (fun i => solve (calls p) cap ctx depth (clip cap (child p i req)))).reverse ++
          [encodeSignedWord w])))) = encodeSignedWord result
      simp_rw [hv]
      rw [finish_encoded]
      exact clip_eq_of_length_le hcap
    · rw [operatorNorm_eq]
      exact hjoinErr.trans hrefined

theorem wordBound_at_depth_le (k : ℕ) :
    wordBound p (refinementDepth k) ≤
      ((initialNet p).lengthBound * 2 ^ wordFactor p) * (k+1) ^ wordFactor p := by
  calc
    _ ≤ (initialNet p).lengthBound * (2 * (k+1)) ^ wordFactor p :=
      Nat.mul_le_mul_left _ (multiplicative_power_at_depth (wordFactor p) k)
    _ = _ := by rw [mul_pow]; ring

/-- The bit-time compiler meets a reciprocal accuracy request, with the
literal original signed alphabet and a fixed polynomial word bound. -/
theorem compileOutput_correct (ctx target : Binary) (U : QubitMatrix n) (hU : U ∈ H)
    (herr : operatorNorm (targetValue n target-U) ≤ δ (precision p ctx (depthClock ctx)).length) :
    ∃ w : SignedWord G n, compileOutput p (pack ctx target) = encodeSignedWord w ∧
      evaluateSigned w ∈ H ∧ operatorNorm (evaluateSigned w-U) ≤ 1/(ctx.length+1:ℝ) ∧
      w.length ≤ wordBound p (refinementDepth ctx.length) := by
  obtain ⟨w, hw, hwMem, hwErr, hwLen⟩ := solve_correct p (memoryCap p (pack ctx target)) ctx
    (depthClock ctx) target (wordCap_le_memoryCap p ctx target) (matrixCap_le_memoryCap p ctx target)
    le_rfl U hU herr
  refine ⟨w, (compileOutput_eq_solve p ctx target).trans hw, hwMem, ?_, ?_⟩
  · rw [depthClock_length] at hwErr
    exact hwErr.trans (error_at_depth _ _)
  · simpa only [depthClock_length] using hwLen

end
end AdditiveDichotomyRebuild.NativeSignedCompiler
