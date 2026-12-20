import AdditiveDichotomyRebuild.NativeEffectiveTransverseProgrammed
import AdditiveDichotomyRebuild.UnaryControlClassification
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! The geometric recipes are sound in the real span of fixed matrices
whose entries and native control programs are available. Abstract real
scaling in the geometric proof is interpreted by span membership. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveControlSpan

open GateSemantics ComputationalSlicing HomogeneousPowerActivation
open NativeEffectiveCleanControl NativeEffectiveTransverse
open TransverseControlReduction NativeOrderedCompressionCoordinates
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

def controlSpan (G : GateLibrary) (n : ℕ) : Submodule ℝ (QubitMatrix n) :=
  Submodule.span ℝ {A | Programmed G A}

theorem mem_controlSpan {G : GateLibrary} {n : ℕ} {A : QubitMatrix n}
    (hA : Programmed G A) : A ∈ controlSpan G n :=
  Submodule.subset_span hA

private theorem map_controlSpan {G : GateLibrary} {k n : ℕ}
    (f : QubitMatrix k →ₗ[ℝ] QubitMatrix n)
    (hf : ∀ A, Programmed G A → f A ∈ controlSpan G n)
    {A : QubitMatrix k} (hA : A ∈ controlSpan G k) : f A ∈ controlSpan G n := by
  change A ∈ Submodule.span ℝ {A | Programmed G A} at hA
  induction hA using Submodule.span_induction with
  | mem A hA => exact hf A hA
  | zero => rw [map_zero]; exact (controlSpan G n).zero_mem
  | add A B _ _ hA hB => rw [map_add]; exact (controlSpan G n).add_mem hA hB
  | smul c A _ hA => rw [map_smul]; exact (controlSpan G n).smul_mem c hA

private def placeLinear {k n : ℕ} (p : Placement k n) : QubitMatrix k →ₗ[ℂ] QubitMatrix n where
  toFun := place p
  map_add' := place_add p
  map_smul' := NativeInversePlacement.place_smul p

private def compressLinear {k n : ℕ} (p : Placement k n) (z : Bits n) :
    QubitMatrix n →ₗ[ℂ] QubitMatrix k where
  toFun := orderedCompression p z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def leftMultiply {n : ℕ} (A : QubitMatrix n) : QubitMatrix n →ₗ[ℂ] QubitMatrix n where
  toFun B := A*B
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

private def rightMultiply {n : ℕ} (A : QubitMatrix n) : QubitMatrix n →ₗ[ℂ] QubitMatrix n where
  toFun B := B*A
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

private theorem place_mem {G : GateLibrary} {k n : ℕ} (p : Placement k n) {A : QubitMatrix k}
    (hA : A ∈ controlSpan G k) : place p A ∈ controlSpan G n :=
  map_controlSpan ((placeLinear p).restrictScalars ℝ) (fun _ h => mem_controlSpan (h.place p)) hA

private theorem orderedCompression_mem {G : GateLibrary} {k n : ℕ} (p : Placement k n)
    (z : Bits n) {A : QubitMatrix n} (hA : A ∈ controlSpan G n) :
    orderedCompression p z A ∈ controlSpan G k :=
  map_controlSpan ((compressLinear p z).restrictScalars ℝ)
    (fun _ h => mem_controlSpan (h.orderedCompression p z)) hA

private theorem nativeConjugate_mem {G : GateLibrary} {n : ℕ} (a : GateApplication G n)
    {A : QubitMatrix n} (hA : A ∈ controlSpan G n) :
    a.matrix * A * a.matrix.conjTranspose ∈ controlSpan G n :=
  map_controlSpan (((rightMultiply a.matrix.conjTranspose).comp
    (leftMultiply a.matrix)).restrictScalars ℝ)
    (fun _ h => mem_controlSpan (h.nativeConjugate a)) hA

private theorem bracket_mem {G : GateLibrary} {n : ℕ} {A B : QubitMatrix n}
    (hA : A ∈ controlSpan G n) (hB : B ∈ controlSpan G n) :
    hermitianBracket A B ∈ controlSpan G n := by
  let f := (Complex.I • (rightMultiply B - leftMultiply B)).restrictScalars ℝ
  change f A ∈ controlSpan G n
  apply map_controlSpan f _ hA
  intro X hX
  let g := (Complex.I • (leftMultiply X - rightMultiply X)).restrictScalars ℝ
  change g B ∈ controlSpan G n
  exact map_controlSpan g (fun _ hY => mem_controlSpan (hX.hermitianBracket hY)) hB

/-- Every operation in the original geometric recipes preserves this span. -/
theorem seededRecipe_mem {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s} {A : QubitMatrix n}
    (hS : S ∈ controlSpan G s) (r : SeededControlRecipe G S A) : A ∈ controlSpan G n := by
  induction r with
  | seed => exact hS
  | identity n => exact mem_controlSpan (Programmed.identity G n)
  | add _ _ hA hB => exact (controlSpan G _).add_mem hA hB
  | scale c _ hA => exact (controlSpan G _).smul_mem c hA
  | bracket _ _ hA hB => exact bracket_mem hA hB
  | place p _ hA => exact place_mem p hA
  | nativeConjugate a _ hA => exact nativeConjugate_mem a hA
  | compress t z _ hA =>
    rw [NativeOrderedCompressionCoordinates.computationalSlice_eq_orderedCompression]
    exact orderedCompression_mem (slicePlacement t) z hA
  | orderedCompress p z _ hA => exact orderedCompression_mem p z hA

theorem controlSpan_alternatives {G : GateLibrary} {n : ℕ}
    {A : QubitMatrix n} (hA : Programmed G A) (hH : A.conjTranspose = A) (hNS : ¬ IsScalar A) :
    SatisfiesProductCondition G ∨ SatisfiesMonomialCondition G ∨
      DualRailHopping.hopping ∈ controlSpan G 2 := by
  rcases UnaryControlClassification.nonscalar_control_classification hH hNS
      (SeededControlRecipe.seed (G := G)) with hP | hM | hD
  · exact Or.inl hP
  · exact Or.inr (Or.inl hM)
  · exact Or.inr (Or.inr (seededRecipe_mem (mem_controlSpan hA) hD.some))

end
end AdditiveDichotomyRebuild.NativeEffectiveControlSpan
