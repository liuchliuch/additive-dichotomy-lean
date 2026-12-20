import AdditiveDichotomyRebuild.NativeRealifiedAcceptanceMachine
import AdditiveDichotomyRebuild.NativeEffectiveRealifiedCompilerSemantics

/-! The realified acceptance circuit, certified six-rail synthesis programs
and the fresh-block compiler give one literal native instance. Its
modulus approximates quantum acceptance with the margin of both fixed
promise problems in the paper. -/
namespace AdditiveDichotomyRebuild.NativeRealifiedHardness

open GateSemantics ComputationalBitModel MainDichotomySpecification
open NativeRealifiedAcceptance
open NativeEncodedCleanComposition (encodeBlock nativeBlockInstance)
open NativeFreshAncillaComposition (NativeBlock)
open NativeCleanBlockPlacement (operatorPlacement operatorPlacement_norm)
open NativeEffectiveCleanControl (tolerance)
open NativeEffectiveRealifiedCompiler
open WeakCompressionBounds (Operator)
open EncodedInvariantCore (Represents)
open EncodedNativeLieControls (sixRailCode)
open BinaryNaturalPower (pack)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryProductStateSize (repeatFixed bitPolyTime_repeatFixed repeatFixed_length)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

/-- The true encoded schedule pays for the precision of each local call. -/
def accuracyClock (bits : Binary) : Binary := repeatFixed 100 (realScheduleOutput bits)

theorem bitPolyTime_accuracyClock : BitPolyTime accuracyClock :=
  (bitPolyTime_repeatFixed 100).comp bitPolyTime_realScheduleOutput

private theorem scaled_length_tolerance {k m : ℕ} (h : k ≤ m) :
    (k : ℝ) * (1 / (((100*m : ℕ) : ℝ)+1)) ≤ 1/100 := by
  have hreal : (k : ℝ) ≤ m := by exact_mod_cast h
  rw [mul_one_div]
  apply (div_le_iff₀ (by positivity)).mpr
  push_cast
  linarith

theorem schedule_tolerance (q : QuantumInstance) :
    ((realSchedule q).length : ℝ) * tolerance (accuracyClock (encodeInstance q.val)) ≤ 1/100 := by
  rw [tolerance,accuracyClock,repeatFixed_length]
  exact scaled_length_tolerance (realSchedule_length_le q)

def output (G : GateLibrary) (compiler : Fin 3 → Binary → Binary) (bits : Binary) : Binary :=
  NativeCleanCircuitCompiler.output realLibrary G 6 compiler
    (realCompileRequest (pack (accuracyClock bits) bits))

theorem bitPolyTime_output (G : GateLibrary) (compiler : Fin 3 → Binary → Binary)
    (hc : ∀ g, BitPolyTime (compiler g)) : BitPolyTime (output G compiler) := by
  have hr := bitPolyTime_realCompileRequest.comp (bitPolyTime_pack bitPolyTime_accuracyClock bitPolyTime_id)
  unfold output
  simpa only [Function.comp_def,id_eq] using
    (NativeCleanCircuitCompiler.bitPolyTime_output realLibrary G 6 compiler hc).comp hr

private theorem idealOperator_norm_le {S : GateLibrary} {k n : ℕ}
    (A : Fin S.size → Operator (Bits k)) (hA : ∀ g, ‖A g‖ ≤ 1)
    (sites : List (NativeCleanCircuitCompiler.GateSite S k n)) :
    ‖NativeCleanCircuitCompiler.idealOperator A sites‖ ≤ 1 := by
  induction sites with
  | nil => simp only [NativeCleanCircuitCompiler.idealOperator_nil,norm_one,le_refl]
  | cons s ss ih =>
    rw [NativeCleanCircuitCompiler.idealOperator_cons]
    apply (norm_mul_le _ _).trans
    rw [operatorPlacement_norm]
    simpa only [one_mul] using mul_le_mul ih (hA s.1) (norm_nonneg _) zero_le_one

theorem output_correct (G : GateLibrary) (compiler : Fin 3 → Binary → Binary)
    (U : Fin 3 → QubitMatrix 6)
    (hrepr : ∀ g, Represents sixRailCode (U g) (realGate g))
    (hnorm : ∀ g, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U g)‖ ≤ 1)
    (hlocal : ∀ (g : Fin 3) (acc : Binary), ∃ u : NativeBlock G 6,
      compiler g acc = encodeBlock u ∧
        u.Approximates (Matrix.toEuclideanCLM (𝕜 := ℂ) (U g)) (tolerance acc))
    (q : QuantumInstance) :
    ∃ i : Instance (nativeSignature G), output G compiler (encodeInstance q.val) = encodeInstance i ∧
      |i.modulus - acceptance q| ≤ 1/100 := by
  let acc := accuracyClock (encodeInstance q.val)
  let x := railCode (realWidth q) (realInput q)
  let y := railCode (realWidth q) (realOutput q)
  let A : Fin 3 → Operator (Bits 6) := fun g => Matrix.toEuclideanCLM (𝕜 := ℂ) (U g)
  have hcalls : ∀ g, ∃ u : NativeBlock G 6, compiler g acc = encodeBlock u ∧
      u.Approximates (A g) (tolerance acc) := fun g => hlocal g acc
  choose u hu happ using hcalls
  let b := NativeCleanCircuitCompiler.assembled u (realSchedule q)
  refine ⟨nativeBlockInstance b x y,?_,?_⟩
  · change NativeCleanCircuitCompiler.output realLibrary G 6 compiler
      (realCompileRequest (pack acc (encodeInstance q.val))) = encodeInstance (nativeBlockInstance b x y)
    have hh := congrArg (NativeCleanCircuitCompiler.output realLibrary G 6 compiler)
      (realCompileRequest_encoded q acc)
    exact hh.trans (@NativeCleanCircuitCompiler.output_encoded G realLibrary 6
      (realWidth q + realWidth q) compiler acc x y u hu (realSchedule q))
  · have hassembly := @NativeCleanCircuitCompiler.assembled_approximates G realLibrary 6
      (realWidth q + realWidth q) u A (tolerance acc) happ hnorm (realSchedule q)
    have htarget : @NativeCleanCircuitCompiler.idealOperator realLibrary 6
        (realWidth q + realWidth q) A (realSchedule q) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (liftedCompleteMatrix q U) := idealOperator_realSchedule q U
    rw [htarget] at hassembly
    have hidealNorm := @idealOperator_norm_le realLibrary 6
      (realWidth q + realWidth q) A hnorm (realSchedule q)
    have hM : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftedCompleteMatrix q U)‖ ≤ 1 := by
      rw [← htarget]
      exact hidealNorm
    have h := (@NativeCleanCircuitCompiler.nativeBlockInstance_endpoint_error G
      (realWidth q + realWidth q) b (liftedCompleteMatrix q U) hM
      ((realSchedule q).length * tolerance acc) hassembly x y).1
    have hval : ‖liftedCompleteMatrix q U y x‖ = acceptance q := by
      change ‖liftedCompleteMatrix q U (railCode (realWidth q) (realOutput q))
        (railCode (realWidth q) (realInput q))‖ = acceptance q
      rw [liftedCompleteMatrix_acceptance q U hrepr,Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (acceptance_nonneg q)]
    rw [hval] at h
    exact h.trans (schedule_tolerance q)

/-- The actual target matrices and bit programs arise from the hopping
generator. Each gate witness is selected only to identify the output of
the already certified machine. -/
theorem hopping_output_correct {G : GateLibrary} (hD : HoppingGenerator G) (q : QuantumInstance) :
    ∃ i : Instance (nativeSignature G),
      output G (gateCompiler hD) (encodeInstance q.val) = encodeInstance i ∧
        |i.modulus - acceptance q| ≤ 1/100 := by
  apply output_correct G (gateCompiler hD) (gateTargetMatrix hD) (gateTarget_represents hD) _ _ q
  · intro g
    have hop : Matrix.toEuclideanCLM (𝕜 := ℂ) (gateTargetMatrix hD g) = gateTarget hD g :=
      gateTarget_operator hD g
    rw [hop]
    exact gateTarget_norm hD g
  · intro g acc
    have hop : Matrix.toEuclideanCLM (𝕜 := ℂ) (gateTargetMatrix hD g) = gateTarget hD g :=
      gateTarget_operator hD g
    rw [hop]
    exact gateCompiler_correct hD g acc

def compiledInstance {G : GateLibrary} (hD : HoppingGenerator G) (q : QuantumInstance) :
    Instance (nativeSignature G) :=
  Classical.choose (hopping_output_correct hD q)

theorem compiledInstance_encoded {G : GateLibrary} (hD : HoppingGenerator G) (q : QuantumInstance) :
    output G (gateCompiler hD) (encodeInstance q.val) = encodeInstance (compiledInstance hD q) :=
  (Classical.choose_spec (hopping_output_correct hD q)).1

theorem compiledInstance_error {G : GateLibrary} (hD : HoppingGenerator G) (q : QuantumInstance) :
    |(compiledInstance hD q).modulus - acceptance q| ≤ 1/100 :=
  (Classical.choose_spec (hopping_output_correct hD q)).2

theorem reductions {G : GateLibrary} (hD : HoppingGenerator G)
    (P : PromiseProblem) (hP : InBQP P) :
    ManyOneReduction P (nativeModulusGap G) ∧ ManyOneReduction P (nativeProbabilityGap G) := by
  obtain ⟨Q,hno,hyes⟩ := hP
  have hr := (bitPolyTime_output G (gateCompiler hD) (bitPolyTime_gateCompiler hD)).comp Q.uniform
  have hcomp : BitPolyTime (fun xs => encodeInstance (compiledInstance hD (Q.circuit xs))) := by
    simpa only [Function.comp_def,compiledInstance_encoded] using hr
  exact native_reductions_of_acceptance_approximation P Q hno hyes
    (fun xs => compiledInstance hD (Q.circuit xs)) hcomp (fun xs => compiledInstance_error hD (Q.circuit xs))

theorem fixed_BQPHard {G : GateLibrary} (hD : HoppingGenerator G) :
    BQPHard (nativeModulusGap G) ∧ BQPHard (nativeProbabilityGap G) :=
  ⟨fun P hP => (reductions hD P hP).1,fun P hP => (reductions hD P hP).2⟩

theorem modulus_BQPHard {G : GateLibrary} (hD : HoppingGenerator G) :
    BQPHard (nativeModulusGap G) := (fixed_BQPHard hD).1

theorem probability_BQPHard {G : GateLibrary} (hD : HoppingGenerator G) :
    BQPHard (nativeProbabilityGap G) := (fixed_BQPHard hD).2

end
end AdditiveDichotomyRebuild.NativeRealifiedHardness
