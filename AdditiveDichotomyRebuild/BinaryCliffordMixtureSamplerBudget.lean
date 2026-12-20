import AdditiveDichotomyRebuild.BinaryCliffordMixtureSampler

/-! An estimator may use a larger fair seed bank. The physically unused
suffix has no effect, and the original canonical mixture law is retained
by an explicit finite seed bijection. -/
namespace AdditiveDichotomyRebuild.BinaryCliffordMixtureSampler
open GateSemantics ComputationalBitModel CommonUnaryFrame NativeFrameTowerTransport
open PauliSamplingCoordinates CliffordCircuitEstimator DyadicSamplingApproximation
open BinaryProductBernoulliSampler BinaryFiniteLocalPauliCircuit
open BinaryNaturalPower (pack)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem mixtureOutput_ignores_tail (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock tail : Binary)
    (seed : Seed ((i.width*3)*(clock.length+1)+1)) :
    mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed ++ tail))) =
      mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed))) := by
  rw [mixtureOutput_encoded_tail,mixtureOutput_encoded]

theorem mixtureOutput_eq_tuple_of_enoughSeed (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary) (total : ℕ)
    (hbudget : (i.width*3)*(clock.length+1)+1 ≤ total) (seed : Seed total) :
    mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed))) =
      tupleCode (outputConfiguration (n := i.width)
        (mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed))))) := by
  rw [seedBits_bankSplit _ _ hbudget seed,mixtureOutput_ignores_tail,
    mixtureOutput_encoded,outputConfiguration_tupleCode]

theorem outputLaw_mixtureOutput_of_enoughSeed (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary) (total : ℕ)
    (hbudget : (i.width*3)*(clock.length+1)+1 ≤ total) :
    outputLaw total (fun seed => outputConfiguration (n := i.width)
      (mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed))))) =
        samplerLaw G V h hV i clock := by
  have he (seed : Seed total) :
      mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed))) =
      mixtureOutput G V h hV (pack clock (pack (encodeInstance i)
        (seedBits ((bankSplitEquiv _ _ hbudget seed).1)))) := by
    rw [seedBits_bankSplit _ _ hbudget seed,mixtureOutput_ignores_tail]
  simp_rw [he]
  exact outputLaw_bankSplit ((i.width*3)*(clock.length+1)+1) total hbudget
    (fun seed : Seed ((i.width*3)*(clock.length+1)+1) => outputConfiguration (n := i.width)
      (mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed)))))

theorem outputLaw_mixtureOutput_tv_le_of_enoughSeed (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (hV : AlgebraicFrame V)
    (i : Instance (nativeSignature G)) (clock : Binary) (total : ℕ)
    (hbudget : (i.width*3)*(clock.length+1)+1 ≤ total) :
    (outputLaw total (fun seed => outputConfiguration (n := i.width)
      (mixtureOutput G V h hV (pack clock (pack (encodeInstance i) (seedBits seed)))))).tv
        (targetLaw G V h i) ≤ 3*(i.width:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  rw [outputLaw_mixtureOutput_of_enoughSeed G V h hV i clock total hbudget]
  exact samplerLaw_tv_le G V h hV i clock

end
end AdditiveDichotomyRebuild.BinaryCliffordMixtureSampler
