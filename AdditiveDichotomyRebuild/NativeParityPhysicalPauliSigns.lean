import AdditiveDichotomyRebuild.NativeParityProperSupport
import AdditiveDichotomyRebuild.NativeExtraspecialPauliFrameBilinear
import AdditiveDichotomyRebuild.NativeParityPrimeCoreRecognition

/-! Pauli relations on one original parity sector determine signed
relations of the physical operators whenever their supports have a spectator. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics NativeParityTranspositionTrace
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p * p = 1)]

/-- A proper support union lets one lift the sign of the commutator of
two actual rays in the represented Pauli group to the physical matrices. -/
theorem physical_signed_commutation_of_sectorPaulis {n : ℕ} {e : Bit}
    [Nonempty (parityLabels n e)]
    (s : System P (parityLabels n e)) (S T : Finset (Fin n))
    {i : Fin n} (hi : i ∉ S ∪ T)
    {A B : QubitMatrix n} (hA : A ∈ localSpace (S : Set (Fin n)))
    (hB : B ∈ localSpace (T : Set (Fin n)))
    (hAp : PreservesPhysicalParity A) (hBp : PreservesPhysicalParity B)
    (U V : MatUnit (parityLabels n e))
    (hU : (U : Mat (parityLabels n e)) = tensorZParityRestriction e A)
    (hV : (V : Mat (parityLabels n e)) = tensorZParityRestriction e B)
    (hu : project U ∈ representedPauli s) (hv : project V ∈ representedPauli s) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ A * B = c • (B * A) := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨q,hq⟩ := hv
  obtain ⟨a,ha⟩ := (project_eq_iff U (s.representative p)).mp hp.symm
  obtain ⟨b,hb⟩ := (project_eq_iff V (s.representative q)).mp hq.symm
  have hcomm : ⁅U,V⁆ = scalarHom (s.pairing q p) := by
    rw [ha,hb,NativeParityPrimeCore.commutator_scalar_mul,
      commutatorElement_def,s.conjugation,mul_inv_cancel_right]
  have hUV : U * V = scalarHom (s.pairing q p) * (V * U) := by
    rw [← hcomm]
    simp [commutatorElement_def,mul_assoc]
  have hval := congrArg Units.val hUV
  simp only [Units.val_mul,scalarHom_val,smul_mul_assoc,one_mul,hU,hV] at hval
  let c : ℂ := (s.pairing q p : ℂ)
  refine ⟨c,?_,mul_eq_smul_mul_of_parityRestriction S T hi e c hA hB hAp hBp hval⟩
  rw [show c = sign (binaryValue s q p) from (sign_binaryValue s q p).symm]
  unfold sign
  split <;> simp

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
