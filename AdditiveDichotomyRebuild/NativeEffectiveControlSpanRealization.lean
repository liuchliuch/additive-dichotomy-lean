import AdditiveDichotomyRebuild.NativeEffectiveControlSpan
import AdditiveDichotomyRebuild.NativeEffectiveRealSpanCoordinates
import AdditiveDichotomyRebuild.NativeEffectiveTransverseSource
import AdditiveDichotomyRebuild.NativeEffectiveTransverseCoefficients

/-! A matrix with computable entries in the real span can itself be
generated. The fixed spanning vectors and their computable coefficients
are selected inside the proof and compiled by the scalar interface. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveControlSpan

open GateSemantics NativeEffectiveCleanControl NativeEffectiveTransverse
open NativeEffectiveRealSpanCoordinates EncodedNativeLieControls
open ProjectiveTower
open NativeFreshAncillaComposition NativeEncodedCleanComposition
open WeakCompressionBounds (Operator)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryDyadicFixedPrecision (fixedValue)
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev Coordinate (n : ℕ) := (Bits n × Bits n) × Bool

private def coordinateEntry {n : ℕ} (A : QubitMatrix n) (k : Coordinate n) : ℝ :=
  if k.2 then (A k.1.1 k.1.2).im else (A k.1.1 k.1.2).re

private def coordinateMap (n : ℕ) :
    QubitMatrix n →ₗ[ℝ] (Fin (Fintype.card (Coordinate n)) → ℝ) where
  toFun A j := coordinateEntry A ((Fintype.equivFin (Coordinate n)).symm j)
  map_add' A B := by
    funext j
    let k := (Fintype.equivFin (Coordinate n)).symm j
    change coordinateEntry (A+B) k = coordinateEntry A k+coordinateEntry B k
    cases h : k.2 <;> simp [coordinateEntry,h]
  map_smul' r A := by
    funext j
    let k := (Fintype.equivFin (Coordinate n)).symm j
    change coordinateEntry (r • A) k = r*coordinateEntry A k
    cases h : k.2 <;> simp [coordinateEntry,h,Matrix.smul_apply,Complex.real_smul,
      Complex.mul_re,Complex.mul_im]

private theorem coordinateMap_injective (n : ℕ) : Function.Injective (coordinateMap n) := by
  intro A B h
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · have he := congrFun h (Fintype.equivFin (Coordinate n) ((i,j),false))
    simpa [coordinateMap,coordinateEntry] using he
  · have he := congrFun h (Fintype.equivFin (Coordinate n) ((i,j),true))
    simpa [coordinateMap,coordinateEntry] using he

private theorem coordinatePrograms {n : ℕ} {A : QubitMatrix n} (h : MatrixPrograms A) :
    ∀ j, Nonempty (ScalarProgram (coordinateMap n A j)) := by
  intro j
  let k := (Fintype.equivFin (Coordinate n)).symm j
  change Nonempty (ScalarProgram (coordinateEntry A k))
  cases he : k.2
  · simpa [coordinateEntry,he] using
      (show Nonempty (ScalarProgram (A k.1.1 k.1.2).re) from ⟨(h _ _).re⟩)
  · simpa [coordinateEntry,he] using
      (show Nonempty (ScalarProgram (A k.1.1 k.1.2).im) from ⟨(h _ _).im⟩)

private theorem zero_generator (G : GateLibrary) (n : ℕ) :
    Generator G (0 : Operator (Bits n)) := by
  refine ⟨zero_mem _,?_⟩
  intro T _
  refine ⟨{
    output := fun _ => encodeBlock (NativeBlock.identity G n)
    bitPolyTime := bitPolyTime_const _
    correct := ?_ }⟩
  intro accuracy timeClock z _
  refine ⟨NativeBlock.identity G n,rfl,1,norm_one,?_⟩
  have hs : fixedValue z timeClock.length • (0 : Operator (Bits n)) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  have htarget : NormedSpace.exp (fixedValue z timeClock.length • (0 : Operator (Bits n))) = 1 := by
    rw [hs, NormedSpace.exp_zero]
  have hidentity : NativeBlock.operator (NativeBlock.identity G n) = 1 := by
    rw [NativeBlock.operator, NativeBlock.block_identity, map_one]
  rw [htarget, hidentity, one_smul, sub_self, norm_zero]
  exact by unfold tolerance; positivity

private theorem sum_generator {ι : Type*} {G : GateLibrary} {n : ℕ}
    (t : Finset ι) (A : ι → QubitMatrix n) (h : ∀ i ∈ t, Generator G (skewOperator (A i))) :
    Generator G (skewOperator (∑ i ∈ t, A i)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty,skewOperator,smul_zero,map_zero] using zero_generator G n
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,skewOperator_add]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem generator_of_mem_controlSpan {G : GateLibrary} {n : ℕ} {A : QubitMatrix n}
    (hA : A ∈ controlSpan G n) (hprog : MatrixPrograms A) :
    Generator G (skewOperator A) := by
  classical
  obtain ⟨t,ht,ha⟩ := Submodule.mem_span_finite_of_mem_span hA
  let e := (Fintype.equivFin {B : QubitMatrix n // B ∈ t}).symm
  let v := fun i => (e i).val
  have hrange : Set.range v = (t : Set (QubitMatrix n)) := by
    ext B
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hB
      obtain ⟨i,hi⟩ := e.surjective ⟨B,hB⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  have hc (i : Fin (Fintype.card {B : QubitMatrix n // B ∈ t})) : Programmed G (v i) :=
    ht (e i).property
  let f := coordinateMap n ∘ v
  have hImage : (coordinateMap n) '' (t : Set (QubitMatrix n)) = Set.range f := by
    rw [← hrange,Set.range_comp]
  have hs : coordinateMap n A ∈ Submodule.span ℝ (Set.range f) := by
    rw [← hImage]
    exact Submodule.apply_mem_span_image_of_mem_span (coordinateMap n) ha
  obtain ⟨c,hcProgram,heq⟩ := exists_computable_combination f
    (fun i => coordinatePrograms (hc i).2.some) _ (coordinatePrograms hprog) hs
  have he : ∑ i, c i • v i = A := by
    apply coordinateMap_injective n
    simpa only [map_sum,map_smul,f,Function.comp_apply] using heq
  rw [← he]
  apply sum_generator Finset.univ
  intro i _
  rw [skewOperator_real_smul]
  exact (hc i).1.scaleApprox (hcProgram i).some

theorem infinite_effective_hopping (G : GateLibrary) (hP : ¬ SatisfiesProductCondition G)
    (hM : ¬ SatisfiesMonomialCondition G) (hinf : HasInfiniteProjectiveWidth G) :
    Generator G (skewOperator DualRailHopping.hopping) := by
  obtain ⟨n,A,hH,_,_,hNS,hA,hprogram⟩ := exists_word_generator_with_programs G hM hinf
  rcases controlSpan_alternatives ⟨hA,hprogram⟩ hH hNS with hP' | hM' | hD
  · exact (hP hP').elim
  · exact (hM hM').elim
  · exact generator_of_mem_controlSpan hD hoppingPrograms

end
end AdditiveDichotomyRebuild.NativeEffectiveControlSpan
