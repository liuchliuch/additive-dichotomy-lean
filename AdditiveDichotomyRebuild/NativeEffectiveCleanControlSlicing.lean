import AdditiveDichotomyRebuild.NativeEffectiveCleanControlPlacement
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlCompression
import AdditiveDichotomyRebuild.NativeOrderedCompressionCoordinates
import AdditiveDichotomyRebuild.ComputationalAxisRecipes
import AdditiveDichotomyRebuild.NoncommutingUnaryNativeControl

/-! Computational slices carry actual native clean programs. Regrouping is
an ordered relabeling of wires, and scalar diagonal subtraction changes only
the comparison phase in the approximation theorem. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveCleanControl

open GateSemantics WeakCompressionBounds NativeFreshAncillaComposition
open NativeCleanBlockPlacement NativePolynomialCleanCompression
open NativeLocalMatrixLog (matrixOperator)
open NativeOrderedCompressionCoordinates (coordinateWires completeEndpoint orderedCompression_eq_computationalBlock)
open ComputationalSlicing (slicePlacement)
open EncodedNativeLieControls GlobalCommonDiagonal
open BinaryDyadicFixedPrecision (fixedValue)
open scoped Matrix.Norms.L2Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {G : GateLibrary} {k n : ℕ}

/-- The same encoded placement and complete-endpoint compression programs
apply after regrouping an arbitrary ordered choice of retained wires. -/
theorem Generator.orderedCompression (p : Placement k n) (z : Bits n) {A : QubitMatrix n}
    (hA : Generator G (matrixOperator A)) :
    Generator G (matrixOperator (HomogeneousPowerActivation.orderedCompression p z A)) := by
  have hp := Generator.place (coordinateWires p).toEmbedding hA
  rw [operatorPlacement_matrix] at hp
  have hc := Generator.compress (completeEndpoint p z) hp
  rw [operatorSplitEquiv_toEuclideanCLM, compression_eq_computationalBlock] at hc
  rw [orderedCompression_eq_computationalBlock]
  exact hc

theorem Generator.computationalSlice (s : Finset (Fin n)) (z : Bits n) {A : QubitMatrix n}
    (hA : Generator G (matrixOperator A)) :
    Generator G (matrixOperator (ComputationalSlicing.computationalSlice A s z)) := by
  rw [NativeOrderedCompressionCoordinates.computationalSlice_eq_orderedCompression]
  exact hA.orderedCompression (slicePlacement s) z

theorem Generator.skewOrderedCompression (p : Placement k n) (z : Bits n) {A : QubitMatrix n}
    (hA : Generator G (skewOperator A)) :
    Generator G (skewOperator (HomogeneousPowerActivation.orderedCompression p z A)) :=
  hA.orderedCompression p z

theorem Generator.skewComputationalSlice (s : Finset (Fin n)) (z : Bits n) {A : QubitMatrix n}
    (hA : Generator G (skewOperator A)) :
    Generator G (skewOperator (ComputationalSlicing.computationalSlice A s z)) :=
  hA.computationalSlice s z

theorem Generator.unarySlice (i : Fin n) (z : Bits n) {A : QubitMatrix n}
    (hA : Generator G (skewOperator A)) :
    Generator G (skewOperator (unaryQubitMatrix (ComputationalSlicing.unarySlice A i z))) := by
  rw [← ComputationalAxisControl.unarySlice_orderedCompression A i z]
  exact hA.skewOrderedCompression (singlePort i) z

private theorem skewScalar_eq_real_smul (c : ℝ) :
    skewOperator ((c : ℂ) • (1 : QubitMatrix n)) = c • skewOperator (1 : QubitMatrix n) :=
  skewOperator_real_smul c _

private theorem scalarShift_exp (A : Operator (Bits n)) (c t : ℝ) :
    NormedSpace.exp (t • (A + skewOperator ((c : ℂ) • (1 : QubitMatrix n)))) =
      Complex.exp (((t*c : ℝ) : ℂ)*Complex.I) • NormedSpace.exp (t • A) := by
  let : NormedAlgebra ℚ (Operator (Bits n)) := .restrictScalars ℚ ℂ _
  have hi : skewOperator (1 : QubitMatrix n) = Complex.I • (1 : Operator (Bits n)) := by
    simp only [skewOperator, map_smul, map_one]
  have hs : (t*c) • skewOperator (1 : QubitMatrix n) =
      (((t*c : ℝ) : ℂ)*Complex.I) • (1 : Operator (Bits n)) := by
    rw [hi, ← smul_assoc, Complex.real_smul]
  have hcomm : Commute (t • A) ((t*c) • skewOperator (1 : QubitMatrix n)) := by
    rw [hs]
    exact (Commute.one_right (t • A)).smul_right _
  rw [skewScalar_eq_real_smul, smul_add, smul_smul, NormedSpace.exp_add_of_commute hcomm,
    NoncommutingUnaryNativeControl.scalar_identity_flow, mul_smul_comm, mul_one]

/-- The new comparison phase is used only in the proof. In particular the
scalar may be an arbitrary real constant, since the program never computes it. -/
def Family.scalarShift {A : Operator (Bits n)} {T : ℝ} (f : Family G A T) (c : ℝ) :
    Family G (A + skewOperator ((c : ℂ) • (1 : QubitMatrix n))) T where
  output := f.output
  bitPolyTime := f.bitPolyTime
  correct := by
    intro accuracy timeClock z ht
    obtain ⟨u, hu, ζ, hζ, he⟩ := f.correct accuracy timeClock z ht
    let t := fixedValue z timeClock.length
    let φ := Complex.exp (((t*c : ℝ) : ℂ)*Complex.I)
    have hφ : ‖φ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hn : φ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hφ
      norm_num at hφ
    refine ⟨u, hu, ζ*φ⁻¹, by simp [norm_inv, hζ, hφ], ?_⟩
    rw [scalarShift_exp A c t]
    change ‖u.operator - (ζ*φ⁻¹) • (φ • NormedSpace.exp (t • A))‖ ≤ _
    rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hn, mul_one]

@[simp] theorem Family.scalarShift_output {A : Operator (Bits n)} {T : ℝ}
    (f : Family G A T) (c : ℝ) : (f.scalarShift c).output = f.output := rfl

theorem Generator.scalarShift {A : Operator (Bits n)} (hA : Generator G A) (c : ℝ) :
    Generator G (A + skewOperator ((c : ℂ) • (1 : QubitMatrix n))) := by
  have hs := (NoncommutingUnaryNativeControl.scalar_hermitian_native G n c).1
  refine ⟨add_mem hA.1 hs, ?_⟩
  intro T hT
  obtain ⟨f⟩ := hA.2 T hT
  exact ⟨f.scalarShift c⟩

theorem Generator.skewSubScalar {A : QubitMatrix n} (hA : Generator G (skewOperator A)) (c : ℝ) :
    Generator G (skewOperator (A - (c : ℂ) • (1 : QubitMatrix n))) := by
  rw [show A - (c : ℂ) • (1 : QubitMatrix n) = A + ((-c : ℝ) : ℂ) • 1 by
    simp only [sub_eq_add_neg, Complex.ofReal_neg, neg_smul], skewOperator_add]
  exact hA.scalarShift (-c)

/-- The source's nonscalar slicing alternatives now retain effective
control of the actual unary slice or the literal transverse matrix. -/
theorem effective_computational_slicing {A : QubitMatrix n}
    (hA : Generator G (skewOperator A)) (hH : A.conjTranspose = A)
    (hn : ¬ ComputationalSlicing.IsScalar A) :
    (∃ (i : Fin n) (z : Bits n),
      ¬ ComputationalSlicing.IsScalar (ComputationalSlicing.unarySlice A i z) ∧
      (ComputationalSlicing.unarySlice A i z).conjTranspose = ComputationalSlicing.unarySlice A i z ∧
      ((∀ x, A x x = 0) → ∃ a b : ℝ, ComputationalSlicing.unarySlice A i z =
        (a : ℂ) • OneSitePauliAlgebra.pauliX + (b : ℂ) • OneSitePauliAlgebra.pauliY) ∧
      Generator G (skewOperator (unaryQubitMatrix (ComputationalSlicing.unarySlice A i z)))) ∨
    (∃ (c : ℝ) (s : Finset (Fin n)) (z : Bits n), 2 ≤ s.card ∧
      let B := ComputationalSlicing.computationalSlice (A - (c : ℂ) • (1 : QubitMatrix n)) s z
      B ≠ 0 ∧ B.conjTranspose = B ∧ ComputationalSlicing.IsTransverse B ∧ Generator G (skewOperator B)) := by
  rcases ComputationalSlicing.computational_slicing hH hn with ⟨i,z,hs,hh,hxy⟩ | ⟨c,s,z,hs,hnz,hh,ht⟩
  · exact Or.inl ⟨i,z,hs,hh,hxy,hA.unarySlice i z⟩
  · exact Or.inr ⟨c,s,z,hs,hnz,hh,ht,(hA.skewSubScalar c).skewComputationalSlice s z⟩

end
end AdditiveDichotomyRebuild.NativeEffectiveCleanControl
