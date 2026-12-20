import AdditiveDichotomyRebuild.BinaryUnaryFixedPrecisionUpdateMachine

/-! Accepted-prefix and precision-error specifications for the actual unary
fixed-precision update machine. The canonical input consists of four matrix
numerator pairs, two state numerator pairs, then an escaped unary clock. -/
namespace AdditiveDichotomyRebuild.BinaryUnaryFixedPrecisionUpdate
noncomputable section
open ComputationalBitModel BinaryComplexFixedPrecision BinaryBlockDecoderMachine
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem pair_get_split {α β : Type} (ca : Codec α) (cb : Codec β)
    (bits tail : Binary) (a : α) (b : β)
    (h : (ca.pair cb).get bits = some ((a,b),tail)) :
    ∃ rest, ca.get bits = some (a,rest) ∧ cb.get rest = some (b,tail) := by
  cases h₀ : ca.get bits with
  | none => simp [Codec.pair,h₀] at h
  | some ar =>
    rcases ar with ⟨a',rest⟩
    cases h₁ : cb.get rest with
    | none => simp [Codec.pair,h₀,h₁] at h
    | some bt =>
      rcases bt with ⟨b',tail'⟩
      have he : ((a',b'),tail') = ((a,b),tail) := by
        simpa [Codec.pair,h₀,h₁] using h
      cases he
      exact ⟨rest,rfl,h₁⟩

/-- Accepted prefixes may be noncanonical and may have arbitrary suffixes.
The output nevertheless is the canonical pair of updated numerators. -/
theorem updateOutput_accepted_exact (bits stateTail clockTail suffix clock : Binary)
    (a : MatrixData) (v : VectorData)
    (ha : matrixCodec.get bits = some (a,stateTail))
    (hv : vectorCodec.get stateTail = some (v,clockTail))
    (hc : readBlock clockTail = some (clock,suffix)) :
    updateOutput bits = vectorCodec.put (update a v clock.length) := by
  obtain ⟨rowTail,hr₀,hr₁⟩ := pair_get_split vectorCodec vectorCodec bits stateTail a.1 a.2 ha
  obtain ⟨t₁,ha₀₀,ha₀₁⟩ := pair_get_split pairCodec pairCodec bits rowTail a.1.1 a.1.2 hr₀
  obtain ⟨t₃,ha₁₀,ha₁₁⟩ := pair_get_split pairCodec pairCodec rowTail stateTail a.2.1 a.2.2 hr₁
  obtain ⟨t₅,hv₀,hv₁⟩ := pair_get_split pairCodec pairCodec stateTail clockTail v.1 v.2 hv
  have h₀₀ := pairCodec_get_components bits t₁ a.1.1 ha₀₀
  have h₀₁ := pairCodec_get_components t₁ rowTail a.1.2 ha₀₁
  have h₁₀ := pairCodec_get_components rowTail t₃ a.2.1 ha₁₀
  have h₁₁ := pairCodec_get_components t₃ stateTail a.2.2 ha₁₁
  have hs₀ := pairCodec_get_components stateTail t₅ v.1 hv₀
  have hs₁ := pairCodec_get_components t₅ clockTail v.2 hv₁
  have hmat : rawMatrix bits = a := by
    simp only [rawMatrix,skipPairs,Function.comp_apply,id_eq,h₀₀.1,h₀₀.2,
      h₀₁.1,h₀₁.2,h₁₀.1,h₁₀.2,h₁₁.1,Prod.mk.eta]
  have hvec : rawVector bits = v := by
    simp only [rawVector,skipPairs,Function.comp_apply,id_eq,h₀₀.2,
      h₀₁.2,h₁₀.2,h₁₁.2,hs₀.1,hs₀.2,hs₁.1,Prod.mk.eta]
  have hclock : unaryClock bits = clock := by
    simp only [unaryClock,skipPairs,Function.comp_apply,id_eq,h₀₀.2,
      h₀₁.2,h₁₀.2,h₁₁.2,hs₀.2,hs₁.2,firstPayload,hc,
      Option.map_some,Option.getD_some]
  rw [updateOutput_formula,hmat,hvec,hclock]

theorem updateOutput_on_encoded (a : MatrixData) (v : VectorData) (clock suffix : Binary) :
    updateOutput (matrixCodec.put a ++ (vectorCodec.put v ++ (block clock ++ suffix))) =
      vectorCodec.put (update a v clock.length) :=
  updateOutput_accepted_exact _ (vectorCodec.put v ++ (block clock ++ suffix))
    (block clock ++ suffix) suffix clock a v (matrixCodec.get_put _ _)
      (vectorCodec.get_put _ _) (readBlock_block_append _ _)

/-- The concrete polynomial-time update decodes to its computed numerator
pair and obeys the genuine Euclidean error bound, with no supplied runtime
or numerical-error certificate. -/
theorem updateOutput_correct (bits stateTail clockTail suffix clock : Binary)
    (a : MatrixData) (v : VectorData)
    (ha : matrixCodec.get bits = some (a,stateTail))
    (hv : vectorCodec.get stateTail = some (v,clockTail))
    (hc : readBlock clockTail = some (clock,suffix)) :
    ∃ out : VectorData, vectorCodec.decode (updateOutput bits) = some out ∧
      ‖vectorValue out clock.length -
        Matrix.toEuclideanLin (matrixValue a clock.length) (vectorValue v clock.length)‖ <
          8/(2:ℝ)^clock.length := by
  refine ⟨update a v clock.length,?_,update_error a v clock.length⟩
  rw [updateOutput_accepted_exact bits stateTail clockTail suffix clock a v ha hv hc]
  exact vectorCodec.decode_put _

/-- An end-to-end canonical-input specification of the actual machine. -/
theorem unary_update_machine (a : MatrixData) (v : VectorData) (clock : Binary) :
    BitPolyTime updateOutput ∧
      vectorCodec.decode (updateOutput
        (matrixCodec.put a ++ (vectorCodec.put v ++ block clock))) =
          some (update a v clock.length) ∧
      ‖vectorValue (update a v clock.length) clock.length -
        Matrix.toEuclideanLin (matrixValue a clock.length) (vectorValue v clock.length)‖ ≤
          8/(2:ℝ)^clock.length := by
  refine ⟨bitPolyTime_updateOutput,?_,(update_error a v clock.length).le⟩
  have he := updateOutput_on_encoded a v clock []
  simp only [List.append_nil] at he
  rw [he]
  exact vectorCodec.decode_put _


/-- Canonical unary-precision input, in the declared four-pair/two-pair order. -/
def inputCode (a : MatrixData) (v : VectorData) (m : ℕ) : Binary :=
  matrixCodec.put a ++ (vectorCodec.put v ++ block (List.replicate m false))

@[simp] theorem updateOutput_inputCode (a : MatrixData) (v : VectorData) (m : ℕ) :
    updateOutput (inputCode a v m) = vectorCodec.put (update a v m) := by
  simpa only [inputCode,List.append_nil,List.length_replicate] using
    updateOutput_on_encoded a v (List.replicate m false) []

theorem updateOutput_inputCode_correct (a : MatrixData) (v : VectorData) (m : ℕ) :
    vectorCodec.decode (updateOutput (inputCode a v m)) = some (update a v m) ∧
      ‖vectorValue (update a v m) m -
        Matrix.toEuclideanLin (matrixValue a m) (vectorValue v m)‖ ≤ 8/(2:ℝ)^m := by
  rw [updateOutput_inputCode,vectorCodec.decode_put]
  exact ⟨rfl,(update_error a v m).le⟩

end
end AdditiveDichotomyRebuild.BinaryUnaryFixedPrecisionUpdate
