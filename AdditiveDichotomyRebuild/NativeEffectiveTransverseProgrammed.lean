import AdditiveDichotomyRebuild.NativeEffectiveTransverseEntries
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlConjugation

/-! Effective Hermitian controls with actual numerical matrix entries.
These are the literal generators of the real span used by the source
control recipes. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveTransverse

open GateSemantics NativeEffectiveCleanControl EncodedNativeLieControls
open NativeFreshAncillaComposition NativeEncodedCleanComposition NativePolynomialCleanControl
open ComputationalSlicing HomogeneousPowerActivation TransverseControlReduction
open NoncommutingUnaryNativeControl
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryDyadicFixedPrecision (fixedValue)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def Programmed (G : GateLibrary) {n : ℕ} (A : QubitMatrix n) : Prop :=
  Generator G (skewOperator A) ∧ Nonempty (MatrixPrograms A)

variable {G : GateLibrary} {k n : ℕ} {A B : QubitMatrix n}

theorem skewIdentity (G : GateLibrary) (n : ℕ) :
    Generator G (skewOperator (1 : QubitMatrix n)) := by
  refine ⟨(identity_native G n).1,?_⟩
  intro T hT
  refine ⟨{
    output := fun _ => encodeBlock (NativeBlock.identity G n)
    bitPolyTime := bitPolyTime_const _
    correct := ?_ }⟩
  intro accuracy timeClock z _
  exact ⟨NativeBlock.identity G n,rfl,approximates_mono
    (empty_scalar_identity_approximates G n (fixedValue z timeClock.length))
    (by unfold tolerance; positivity)⟩

theorem Programmed.identity (G : GateLibrary) (n : ℕ) : Programmed G (1 : QubitMatrix n) :=
  ⟨skewIdentity G n,⟨matrixPrograms_one⟩⟩

theorem Programmed.add (hA : Programmed G A) (hB : Programmed G B) : Programmed G (A+B) := by
  obtain ⟨hGA,⟨p⟩⟩ := hA
  obtain ⟨hGB,⟨q⟩⟩ := hB
  refine ⟨?_,⟨matrixPrograms_add p q⟩⟩
  rw [skewOperator_add]
  exact hGA.add hGB

theorem Programmed.hermitianBracket (hA : Programmed G A) (hB : Programmed G B) :
    Programmed G (hermitianBracket A B) := by
  obtain ⟨hGA,⟨p⟩⟩ := hA
  obtain ⟨hGB,⟨q⟩⟩ := hB
  exact ⟨skewHermitianBracket hGA hGB,⟨matrixPrograms_hermitianBracket p q⟩⟩

theorem Programmed.place {X : QubitMatrix k} (hA : Programmed G X) (p : Placement k n) :
    Programmed G (GateSemantics.place p X) := by
  obtain ⟨h,⟨f⟩⟩ := hA
  exact ⟨skewPlace p h,⟨matrixPrograms_place f p⟩⟩

theorem Programmed.computationalSlice (hA : Programmed G A) (s : Finset (Fin n)) (z : Bits n) :
    Programmed G (computationalSlice A s z) := by
  obtain ⟨h,⟨f⟩⟩ := hA
  exact ⟨h.skewComputationalSlice s z,⟨matrixPrograms_computationalSlice f s z⟩⟩

theorem Programmed.orderedCompression (hA : Programmed G A) (p : Placement k n) (z : Bits n) :
    Programmed G (orderedCompression p z A) := by
  obtain ⟨h,⟨f⟩⟩ := hA
  exact ⟨h.skewOrderedCompression p z,⟨matrixPrograms_orderedCompression f p z⟩⟩

theorem Programmed.nativeConjugate (hA : Programmed G A) (a : GateApplication G n) :
    Programmed G (a.matrix*A*a.matrix.conjTranspose) := by
  obtain ⟨h,⟨f⟩⟩ := hA
  refine ⟨?_,⟨matrixPrograms_nativeConjugate f a⟩⟩
  rw [NativeConjugationOperator.skewOperator_conjugate]
  exact Generator.conjugate a h

theorem Programmed.scaleApprox (hA : Programmed G A) {r : ℝ} (scalar : ScalarProgram r) :
    Programmed G ((r:ℂ) • A) := by
  obtain ⟨h,⟨f⟩⟩ := hA
  refine ⟨?_,⟨matrixPrograms_smul (EntryProgram.ofReal scalar) f⟩⟩
  change Generator G (skewOperator (r • A))
  rw [skewOperator_real_smul]
  exact h.scaleApprox scalar

end
end AdditiveDichotomyRebuild.NativeEffectiveTransverse
