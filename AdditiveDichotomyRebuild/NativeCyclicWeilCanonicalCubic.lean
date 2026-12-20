import AdditiveDichotomyRebuild.NativeCyclicWeilPauliLabels
import AdditiveDichotomyRebuild.NativeCanonicalWeilTypesCollective
import AdditiveDichotomyRebuild.NativeCyclicWeilCanonicalLift

/-! A cubic unary Clifford with its exact ordinary phase and actual
wirewise scalar action on the four-field Pauli labels. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix NativeCanonicalWeilTypes NativeCanonicalWeilTrace ProjectiveTower
open NativeCanonicalWeilCentralizer
open NativeCanonicalPauliFrame NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace PauliSamplingCoordinates PauliNormalForm
open OneSitePauliAlgebra NativeCanonicalWeilOrbits
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped MatrixGroups
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def canonicalCubicUnary : GateSemantics.UnaryMatrix :=
  !![(-1-Complex.I)/2,(-1-Complex.I)/2;(1-Complex.I)/2,(-1+Complex.I)/2]

private theorem starRingEnd_two : (starRingEnd ℂ) (2 : ℂ) = 2 := by
  simpa only [map_one,one_add_one_eq_two] using (map_add (starRingEnd ℂ) (1 : ℂ) 1)

theorem canonicalCubicUnary_unitary : GateSemantics.IsUnitary canonicalCubicUnary := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [canonicalCubicUnary,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      Fin.sum_univ_two,Complex.star_def,Complex.conj_I,Complex.I_mul_I,starRingEnd_two] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem canonicalCubicUnary_cube : canonicalCubicUnary^3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ,canonicalCubicUnary,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,
      Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_mul_I,Complex.I_sq] <;> ring

theorem canonicalCubicUnary_trace : Matrix.trace canonicalCubicUnary = -1 := by
  norm_num [canonicalCubicUnary,Matrix.trace,Fin.sum_univ_two]
  ring

theorem canonicalCubicUnary_det : canonicalCubicUnary.det = 1 := by
  rw [Matrix.det_fin_two]
  norm_num [canonicalCubicUnary,Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]

private def cubicSymbol (a b : Bit) : Fin 4 :=
  if a = 0 then if b = 0 then 0 else 3 else if b = 0 then 1 else 2

private theorem canonicalCubicUnary_conjugates_symbol (a b : Bit) :
    canonicalCubicUnary * unaryPauli (cubicSymbol a b) * canonicalCubicUnary.conjTranspose =
      unaryPauli (cubicSymbol b (xorBit a b)) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [canonicalCubicUnary,cubicSymbol,unaryPauli,pauliX,pauliY,pauliZ,xorBit,flipBit,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Fin.sum_univ_two,
      Complex.star_def,Complex.conj_I,Complex.I_mul_I,starRingEnd_two] <;>
    ring_nf <;> norm_num [Complex.I_mul_I,Complex.I_sq] <;> ring

theorem labelProjective_eq_maskPauli {n : ℕ} (p : BinaryLabel n) :
    labelProjective (standardSystem n) p = project (pauliUnit (maskLabel p.1.bits p.2.bits)) := by
  let q := maskLabel p.1.bits p.2.bits
  let c := Units.mk0 (pauliPhase q) (pauliPhase_ne_zero q)
  change project (standardRepresentative p) = project (pauliUnit q)
  apply (project_eq_iff _ _).mpr
  refine ⟨c⁻¹,Units.ext ?_⟩
  have he := normalMatrix_eq_scalar_pauli 1 p.1.bits p.2.bits
  change (standardRepresentative p : QubitMatrix n) =
    (scalarHom c⁻¹ * pauliUnit q : (QubitMatrix n)ˣ).val
  rw [standardRepresentative_val,he,Units.val_mul,scalarHom_val,smul_mul_assoc,Matrix.one_mul]
  simp only [c,q,one_div,Units.val_inv_eq_inv_val,Units.val_mk0,pauliUnit]
  rfl

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

def canonicalCubicBinaryAction (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) (n : ℕ) :
    MulAut (BinaryLabel n) :=
  MulAut.congr (binaryFieldLabelEquiv hF w hw n).symm (linearLabelAction (scalarLinearAction w))

theorem canonicalCubicBinaryAction_bits (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1)
    (p : BinaryLabel n) (i : Fin n) :
    ((canonicalCubicBinaryAction hF w hw n p).1.bits i,
      (canonicalCubicBinaryAction hF w hw n p).2.bits i) =
      (p.2.bits i,xorBit (p.1.bits i) (p.2.bits i)) := by
  let e := binaryFieldLabelEquiv hF w hw n
  let σ := canonicalCubicBinaryAction hF w hw n
  have hσ : e (σ p) = linearLabelAction (scalarLinearAction w) (e p) := by
    change e (e.symm (linearLabelAction (scalarLinearAction w) (e p))) = _
    rw [e.apply_symm_apply]
  have he := congrFun (congrArg Multiplicative.toAdd hσ) i
  change binaryFieldValue (w : F) ((σ p).1.bits i) ((σ p).2.bits i) =
    (w : F) * binaryFieldValue (w : F) (p.1.bits i) (p.2.bits i) at he
  have he' := he.trans (binaryFieldValue_mul_scalar hF w hw (p.1.bits i) (p.2.bits i))
  exact binaryFieldValue_injective (w : F) w.ne_zero (fun h => hw (Units.ext h)) he'

/-- Conjugation sends each Hermitian Pauli representative to its
literal cycled representative, with its scalar sign retained. -/
theorem canonicalCubicBinaryAction_conjugates_pauli_unit
    (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) (p : BinaryLabel n) :
    let σ := canonicalCubicBinaryAction hF w hw n
    conjugationHom (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)
      (pauliUnit (maskLabel p.1.bits p.2.bits)) = pauliUnit (maskLabel (σ p).1.bits (σ p).2.bits) := by
  intro σ
  apply Units.ext
  change tensorPower canonicalCubicUnary n * pauli (maskLabel p.1.bits p.2.bits) *
    (tensorPower canonicalCubicUnary n).conjTranspose =
    pauli (maskLabel (σ p).1.bits (σ p).2.bits)
  change PauliSamplingCoordinates.tensor (fun _ => canonicalCubicUnary) *
    PauliSamplingCoordinates.tensor (fun i => unaryPauli (cubicSymbol (p.1.bits i) (p.2.bits i))) *
    (PauliSamplingCoordinates.tensor (fun _ => canonicalCubicUnary)).conjTranspose =
    PauliSamplingCoordinates.tensor (fun i => unaryPauli (cubicSymbol ((σ p).1.bits i) ((σ p).2.bits i)))
  rw [PauliSamplingCoordinates.tensor_conjTranspose,← PauliSamplingCoordinates.tensor_mul,
    ← PauliSamplingCoordinates.tensor_mul]
  congr 1
  funext i
  have hi := canonicalCubicBinaryAction_bits hF w hw p i
  have hi₁ : (σ p).1.bits i = p.2.bits i := congrArg Prod.fst hi
  have hi₂ : (σ p).2.bits i = xorBit (p.1.bits i) (p.2.bits i) := congrArg Prod.snd hi
  rw [hi₁,hi₂]
  exact canonicalCubicUnary_conjugates_symbol (p.1.bits i) (p.2.bits i)

theorem canonicalCubicBinaryAction_realized (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) :
    RealizesAction (standardSystem n) (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)
      (canonicalCubicBinaryAction hF w hw n) := by
  apply (realizesAction_iff (standardSystem n) _ _).mpr
  intro p
  rw [labelProjective_eq_maskPauli,labelProjective_eq_maskPauli,MulAut.conj_apply,
    ← map_mul,← map_inv,← map_mul]
  exact congrArg project (canonicalCubicBinaryAction_conjugates_pauli_unit hF w hw p)

private def linearLabelActionHom :
    ((Fin n → F) ≃ₗ[F] (Fin n → F)) →* MulAut (Labels F n) where
  toFun := linearLabelAction
  map_one' := by ext x; rfl
  map_mul' A B := by ext x; rfl

private def matrixNaturalAction : GL (Fin n) F →* ((Fin n → F) ≃ₗ[F] (Fin n → F)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin n → F)).toMonoidHom.comp
    Matrix.GeneralLinearGroup.toLin.toMonoidHom

private def coordinateNaturalAction :
    SUid (unitaryInvolution F 2 1) n →* ((Fin n → F) ≃ₗ[F] (Fin n → F)) :=
  matrixNaturalAction.comp (SUid (unitaryInvolution F 2 1) n).subtype

def generalLinearWeilBinaryAction (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1) (n : ℕ) :
    GL (Fin n) F →* MulAut (BinaryLabel n) :=
  (MulAut.congr (binaryFieldLabelEquiv hF w hw n).symm).toMonoidHom.comp
    (linearLabelActionHom.comp matrixNaturalAction)

def canonicalWeilBinaryAction (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1)
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n) :
    StandardSU F n →* MulAut (BinaryLabel n) :=
  (MulAut.congr (binaryFieldLabelEquiv hF w hw n).symm).toMonoidHom.comp
    (linearLabelActionHom.comp (coordinateNaturalAction.comp T.toMonoidHom))

theorem canonicalWeilBinaryAction_eq_generalLinear (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1)
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n) (g : StandardSU F n) :
    canonicalWeilBinaryAction hF w hw T g = generalLinearWeilBinaryAction hF w hw n (T g).val := rfl

theorem canonicalWeilBinaryAction_field_apply (hF : Nat.card F = 4) (w : Fˣ) (hw : w ≠ 1)
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n) (g : StandardSU F n) (p : BinaryLabel n) :
    let e := binaryFieldLabelEquiv hF w hw n
    (e (canonicalWeilBinaryAction hF w hw T g p)).toAdd = (T g).val.val *ᵥ (e p).toAdd := by
  intro e
  change (e (e.symm (linearLabelAction (coordinateNaturalAction (T g)) (e p)))).toAdd = _
  rw [e.apply_symm_apply,linearLabelAction_toAdd]
  rfl

private theorem coordinateNaturalAction_preserves_hermitian (hF : Nat.card F = 4)
    (g : SUid (unitaryInvolution F 2 1) n) (x y : Fin n → F) :
    gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F)
      (coordinateNaturalAction g x) (coordinateNaturalAction g y) =
        gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F) x y := by
  let A := g.val.val
  change gramForm (fourField hF) (1 : Matrix (Fin n) (Fin n) F) (A *ᵥ x) (A *ᵥ y) = _
  apply (gramForm_isometry_iff (fourField hF) (1 : Matrix (Fin n) (Fin n) F) A).mpr ?_ x y
  have hbar : A.map (fourField hF).bar = A.map (unitaryInvolution F 2 1) := by
    ext i j
    exact ((fourField hF).bar_apply (A i j)).trans (unitaryInvolution_apply F 2 1 (A i j)).symm
  rw [hbar,Matrix.mul_one]
  exact g.property.2

/-- The canonical complex Weil lift is an actual ordinary unitary
representation of standard SU on the qubits. Its action uses the literal
binary coordinate identification and the displayed cubic Clifford. -/
theorem exists_canonical_cubic_Weil_representation (hF : Nat.card F = 4) (he : Even n) (hn : 8 ≤ n)
    (w : Fˣ) (hw : w ≠ 1)
    (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n) :
    ∃ ρ : StandardSU F n →* AmbientGroup n, FiniteMomentCommutant.IsUnitary ρ ∧
      (∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hF w hw T g)) ∧
      ∀ g, Commute (project (ρ g))
        (project (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)) := by
  let e := binaryFieldLabelEquiv hF w hw n
  let τ := canonicalCubicBinaryAction hF w hw n
  let α := canonicalWeilBinaryAction hF w hw T
  have hcongr (γ : MulAut (Labels F n)) (p : BinaryLabel n) :
      e ((MulAut.congr e.symm γ) p) = γ (e p) := by
    change e (e.symm (γ (e p))) = γ (e p)
    rw [e.apply_symm_apply]
  have hτ (p : BinaryLabel n) : e (τ p) = linearLabelAction (scalarLinearAction w) (e p) :=
    hcongr _ _
  have hα (g : StandardSU F n) (p : BinaryLabel n) :
      e (α g p) = linearLabelAction (coordinateNaturalAction (T g)) (e p) := hcongr _ _
  refine exists_ordinary_cubic_Weil_lift hF he hn canonicalCubicUnary canonicalCubicUnary_unitary τ
    (canonicalCubicBinaryAction_realized hF w hw) ?_ α ?_ ?_
  · intro p hp
    apply e.injective
    rw [map_one]
    apply scalarLabel_fixedFree w hw
    rw [← hτ,hp]
  · intro g p q
    exact preserves_binary_pauli_pairing_of_preserves_hermitian hF w hw
      (coordinateNaturalAction (T g)) (coordinateNaturalAction_preserves_hermitian hF (T g)) p q
  · intro g p
    apply e.injective
    rw [hα,hτ,hτ,hα]
    exact linearLabel_commute_scalar (coordinateNaturalAction (T g)) w (e p)

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
