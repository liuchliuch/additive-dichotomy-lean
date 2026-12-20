import AdditiveDichotomyRebuild.NativeEffectiveRealifiedCompilerTime
import AdditiveDichotomyRebuild.NativeEffectiveDualRail
import AdditiveDichotomyRebuild.NativeRealifiedAcceptance

/-! Certified finite products of the effective six-rail plane rotations. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveRealifiedCompiler

open GateSemantics ComputationalBitModel WeakCompressionBounds
open NativeEffectiveCleanControl NativeFreshAncillaComposition NativeEncodedCleanComposition
open NativeEffectiveDualRail EncodedNativeLieControls RealifiedGateRotations
open EncodedInvariantCore NativeRealifiedAcceptance PauliRealSkewCore PlaneRotationCore
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryBranchingRecursion (bitPolyTime_pack)
open BinaryNaturalPower (pack)
open scoped Matrix.Norms.L2Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

abbrev HoppingGenerator (G : GateLibrary) :=
  Generator G (skewOperator DualRailHopping.hopping)

def logicalPlane (s : RationalPlaneStep) : RealQubitMatrix 3 :=
  (generator s.first s.second).submatrix gateIndex gateIndex

theorem logicalPlane_skew (s : RationalPlaneStep) : logicalPlane s ∈ realSkew 3 := by
  rw [mem_realSkew]
  ext y x
  change generator s.first s.second (gateIndex x) (gateIndex y) =
    -generator s.first s.second (gateIndex y) (gateIndex x)
  exact congrArg (fun A : Matrix (Fin 8) (Fin 8) ℝ => A (gateIndex y) (gateIndex x))
    (generator_transpose s.first s.second)

theorem logicalPlane_algebraic (s : RationalPlaneStep) (y x : Bits 3) :
    IsAlgebraic ℚ (logicalPlane s y x) := by
  unfold logicalPlane generator
  change IsAlgebraic ℚ
    ((if gateIndex y = s.first ∧ gateIndex x = s.second then 1 else 0) -
      (if gateIndex y = s.second ∧ gateIndex x = s.first then 1 else 0) : ℝ)
  apply IsAlgebraic.sub <;> split <;> first | exact isAlgebraic_one | exact isAlgebraic_zero

variable {G : GateLibrary}

def stepMatrix (hD : HoppingGenerator G) (s : RationalPlaneStep) : QubitMatrix 6 :=
  Classical.choose (algebraicRealSkew_realization hD (logicalPlane s)
    (logicalPlane_skew s) (logicalPlane_algebraic s))

theorem stepMatrix_represents (hD : HoppingGenerator G) (s : RationalPlaneStep) :
    Represents sixRailCode (stepMatrix hD s) (complexify (logicalPlane s)) :=
  (Classical.choose_spec (algebraicRealSkew_realization hD (logicalPlane s)
    (logicalPlane_skew s) (logicalPlane_algebraic s))).1

def stepGenerator (hD : HoppingGenerator G) (s : RationalPlaneStep) : Operator (Bits 6) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (stepMatrix hD s)

theorem effective_stepGenerator (hD : HoppingGenerator G) (s : RationalPlaneStep) :
    Generator G (stepGenerator hD s) :=
  (Classical.choose_spec (algebraicRealSkew_realization hD (logicalPlane s)
    (logicalPlane_skew s) (logicalPlane_algebraic s))).2

def stepTarget (hD : HoppingGenerator G) (s : RationalPlaneStep) : Operator (Bits 6) :=
  NormedSpace.exp (angleTime s • stepGenerator hD s)

theorem stepTarget_norm (hD : HoppingGenerator G) (s : RationalPlaneStep) :
    ‖stepTarget hD s‖ ≤ 1 :=
  skew_exp_norm_le_one _ (real_smul_skewAdjoint _ (effective_stepGenerator hD s).1 _)

def stepCompiler (hD : HoppingGenerator G) (s : RationalPlaneStep) (hs : SupportedAngle s) :
    FixedCompiler G (stepTarget hD s) :=
  fixedRotationCompiler (stepGenerator hD s) (effective_stepGenerator hD s).1
    (Classical.choice ((effective_stepGenerator hD s).2 4 (by norm_num))) s hs

def gateProgram (g : Fin 3) : List RationalPlaneStep := ![hProgram,tProgram,cnotProgram] g

theorem gateProgram_supported (g : Fin 3) : ∀ s ∈ gateProgram g, SupportedAngle s := by
  fin_cases g
  · change ∀ s ∈ hProgram, SupportedAngle s
    norm_num [hProgram, List.forall_mem_cons, SupportedAngle]
  · change ∀ s ∈ tProgram, SupportedAngle s
    norm_num [tProgram, List.forall_mem_cons, SupportedAngle]
  · change ∀ s ∈ cnotProgram, SupportedAngle s
    norm_num [cnotProgram, List.forall_mem_cons, SupportedAngle]

theorem gateProgram_length_le (g : Fin 3) : (gateProgram g).length ≤ 6 := by
  fin_cases g <;> decide

def programTarget (hD : HoppingGenerator G) : List RationalPlaneStep → Operator (Bits 6)
  | [] => 1
  | s::ss => programTarget hD ss * stepTarget hD s

def programOutput (hD : HoppingGenerator G) :
    (steps : List RationalPlaneStep) → (∀ s ∈ steps, SupportedAngle s) → Binary → Binary
  | [], _ => fun _ => encodeBlock (NativeBlock.identity G 6)
  | s::ss, hs => fun bits =>
    thenFreshOutput 6 (pack
      ((stepCompiler hD s (hs s (List.mem_cons_self ..))).output bits)
      (programOutput hD ss (fun a ha => hs a (List.mem_cons_of_mem _ ha)) bits))

theorem bitPolyTime_programOutput (hD : HoppingGenerator G) (ss : List RationalPlaneStep)
    (hs : ∀ s ∈ ss, SupportedAngle s) : BitPolyTime (programOutput hD ss hs) := by
  induction ss with
  | nil => exact bitPolyTime_const _
  | cons s ss ih =>
    exact (bitPolyTime_thenFreshOutput 6).comp (bitPolyTime_pack
      (stepCompiler hD s (hs s (List.mem_cons_self ..))).bitPolyTime
      (ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))))

theorem programOutput_correct (hD : HoppingGenerator G) (ss : List RationalPlaneStep)
    (hs : ∀ s ∈ ss, SupportedAngle s) (bits : Binary) :
    ∃ u : NativeBlock G 6, programOutput hD ss hs bits = encodeBlock u ∧
      u.Approximates (programTarget hD ss) ((ss.length:ℝ)*tolerance bits) := by
  induction ss with
  | nil =>
    refine ⟨NativeBlock.identity G 6, rfl, 1, norm_one, ?_⟩
    simp [programTarget, NativeBlock.operator]
  | cons s ss ih =>
    obtain ⟨u,hu,he⟩ := (stepCompiler hD s (hs s (List.mem_cons_self ..))).correct bits
    obtain ⟨v,hv,hf⟩ := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    refine ⟨v.mul u, ?_, ?_⟩
    · simp only [programOutput, hu, hv, thenFreshOutput_encoded, NativeBlock.mul]
    · have hε : ((s::ss).length:ℝ)*tolerance bits =
          (ss.length:ℝ)*tolerance bits+tolerance bits := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      rw [hε]
      exact hf.mul he (stepTarget_norm hD s)

def gateTarget (hD : HoppingGenerator G) (g : Fin 3) : Operator (Bits 6) :=
  programTarget hD (gateProgram g)

def gateCompiler (hD : HoppingGenerator G) (g : Fin 3) : Binary → Binary :=
  programOutput hD (gateProgram g) (gateProgram_supported g) ∘ accuracyPad 6

theorem bitPolyTime_gateCompiler (hD : HoppingGenerator G) (g : Fin 3) :
    BitPolyTime (gateCompiler hD g) :=
  (bitPolyTime_programOutput hD _ _).comp (bitPolyTime_accuracyPad 6)

theorem gateCompiler_correct (hD : HoppingGenerator G) (g : Fin 3) (accuracy : Binary) :
    ∃ u : NativeBlock G 6,
      gateCompiler hD g accuracy = encodeBlock u ∧
      u.Approximates (gateTarget hD g) (tolerance accuracy) := by
  obtain ⟨u,hu,ζ,hζ,he⟩ := programOutput_correct hD (gateProgram g)
    (gateProgram_supported g) (accuracyPad 6 accuracy)
  refine ⟨u, hu, ζ, hζ, he.trans ?_⟩
  have hlen : ((gateProgram g).length:ℝ) ≤ 6 := by exact_mod_cast gateProgram_length_le g
  have htol : 0 ≤ tolerance (accuracyPad 6 accuracy) := by unfold tolerance; positivity
  calc
    _ ≤ 6 * tolerance (accuracyPad 6 accuracy) := mul_le_mul_of_nonneg_right hlen htol
    _ ≤ 6 * (tolerance accuracy / (6:ℕ)) :=
      mul_le_mul_of_nonneg_left (tolerance_accuracyPad_le 6 (by decide) accuracy) (by norm_num)
    _ = _ := by norm_num; ring

end
end AdditiveDichotomyRebuild.NativeEffectiveRealifiedCompiler
