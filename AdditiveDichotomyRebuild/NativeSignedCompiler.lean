import AdditiveDichotomyRebuild.NativeCompilerStages
import AdditiveDichotomyRebuild.NativeCompilerSize
import AdditiveDichotomyRebuild.BinaryBranchingRecursionRuntime

/-! The native signed compiler runs the staged recursion with physical
fuel and a polynomial cap derived from the original request. -/
namespace AdditiveDichotomyRebuild.NativeSignedCompiler
open GateSemantics ComputationalBitModel PositiveWordSubstitution PositiveNativeWordCodec
open NativeCompilerStages NativeCompilerSize NativeCompilerClocks CommutatorRefinementSchedule
open BinaryBranchingRecursion BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryProductStateSize (repeatFixed bitPolyTime_repeatFixed repeatFixed_length)
open BinaryNaturalDivision (bitPolyTime_const)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G : GateLibrary} {n : ℕ} {H : Submonoid (QubitMatrix n)}
  {hclosed : IsClosed (H : Set (QubitMatrix n))}
  (p : Configuration G n H hclosed)

def wordFactor : ℕ := 4*p.flow.size+1
def wordBound (level : ℕ) : ℕ := (initialNet p).lengthBound * wordFactor p ^ level

def wordCap (ctx : Binary) : Binary :=
  repeatFixed ((letterSize G n+2)*(initialNet p).lengthBound) (fuelClock (wordFactor p) ctx)
    ++ [false,false]

def factorClockOverhead (n : ℕ) : ℕ :=
  3*BinaryNativeWordFlow.flowGuard (dimension n)+FixedMatrixLogPrecision.coefficientExponent (dimension n)+60

def packedMatrixSlope (n : ℕ) : ℕ := 8*dimension n*dimension n+2
def packedMatrixOverhead (n : ℕ) : ℕ := 40*dimension n*dimension n+4

def matrixCap (ctx : Binary) : Binary :=
  repeatFixed (packedMatrixSlope n*12) (precision p ctx (depthClock ctx))
    ++ List.replicate (packedMatrixSlope n*factorClockOverhead n+packedMatrixOverhead n) false

theorem bitPolyTime_wordCap : BitPolyTime (wordCap p) :=
  ((bitPolyTime_repeatFixed _).comp (bitPolyTime_fuelClock _)).append (bitPolyTime_const _)

theorem bitPolyTime_matrixCap : BitPolyTime (matrixCap p) :=
  ((bitPolyTime_repeatFixed _).comp (bitPolyTime_precision p bitPolyTime_id bitPolyTime_depthClock)).append
    (bitPolyTime_const _)

def memoryCap (bits : Binary) : Binary :=
  secondPayload bits ++ depthClock (firstPayload bits) ++ wordCap p (firstPayload bits)
    ++ matrixCap p (firstPayload bits)

theorem bitPolyTime_memoryCap : BitPolyTime (memoryCap p) :=
  ((bitPolyTime_secondPayload.append (bitPolyTime_depthClock.comp bitPolyTime_firstPayload)).append
    ((bitPolyTime_wordCap p).comp bitPolyTime_firstPayload)).append
    ((bitPolyTime_matrixCap p).comp bitPolyTime_firstPayload)

def runtimeInput (bits : Binary) : Binary :=
  BinaryBranchingRecursion.request (memoryCap p bits)
    (fuelClock (p.flow.size+p.flow.size) (firstPayload bits))
    (firstPayload bits) (depthClock (firstPayload bits)) (secondPayload bits)

theorem bitPolyTime_runtimeInput : BitPolyTime (runtimeInput p) := by
  unfold runtimeInput BinaryBranchingRecursion.request
  have hFuel := (bitPolyTime_fuelClock (p.flow.size+p.flow.size)).comp bitPolyTime_firstPayload
  have hDepth := bitPolyTime_depthClock.comp bitPolyTime_firstPayload
  simpa only [Function.comp_def] using bitPolyTime_pack (bitPolyTime_memoryCap p)
    (bitPolyTime_pack hFuel (bitPolyTime_pack bitPolyTime_firstPayload
      (bitPolyTime_pack hDepth bitPolyTime_secondPayload)))

def compileOutput : Binary → Binary := BinaryBranchingRecursion.output (calls p) ∘ runtimeInput p

theorem bitPolyTime_compileOutput : BitPolyTime (compileOutput p) :=
  (bitPolyTime_output (bitPolyTime_calls p)).comp (bitPolyTime_runtimeInput p)

theorem compileOutput_eq_solve (ctx target : Binary) :
    compileOutput p (pack ctx target) =
      solve (calls p) (memoryCap p (pack ctx target)) ctx (depthClock ctx) target := by
  unfold compileOutput runtimeInput
  simp only [Function.comp_apply, firstPayload_pack, secondPayload_pack]
  apply output_correct
  · simp only [memoryCap, firstPayload_pack, secondPayload_pack, List.length_append]
    omega
  · simp only [memoryCap, firstPayload_pack, secondPayload_pack, List.length_append]
    omega
  · exact fuelClock_sufficient _ _ (by rfl) (fun _ => le_refl _) ctx

theorem wordCap_le_memoryCap (ctx target : Binary) :
    (wordCap p ctx).length ≤ (memoryCap p (pack ctx target)).length := by
  simp only [memoryCap, firstPayload_pack, secondPayload_pack, List.length_append]
  omega

theorem matrixCap_le_memoryCap (ctx target : Binary) :
    (matrixCap p ctx).length ≤ (memoryCap p (pack ctx target)).length := by
  simp only [memoryCap, firstPayload_pack, secondPayload_pack, List.length_append]
  omega

theorem encodedWord_le_wordCap (ctx depth : Binary) (hdepth : depth.length ≤ (depthClock ctx).length)
    (w : SignedWord G n) (hword : w.length ≤ wordBound p depth.length) :
    (encodeSignedWord w).length ≤ (wordCap p ctx).length := by
  have hf : 1 ≤ wordFactor p := by unfold wordFactor; omega
  have hpow : wordFactor p ^ (depthClock ctx).length ≤ (fuelClock (wordFactor p) ctx).length := by
    apply fuelClock_sufficient
    · simp
    · intro j
      rw [pow_succ']
      exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_add_right _ _)
  have hd := (Nat.pow_le_pow_right (show 0 < wordFactor p by omega) hdepth).trans hpow
  have hlen := (encodedWord_length_le w).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left (letterSize G n+2) hword) 2)
  simp only [wordBound] at hlen
  simp only [wordCap, List.length_append, repeatFixed_length, List.length_cons, List.length_nil]
  rw [← Nat.mul_assoc] at hlen
  exact hlen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) 2)

end
end AdditiveDichotomyRebuild.NativeSignedCompiler
