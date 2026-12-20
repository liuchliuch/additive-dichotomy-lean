import AdditiveDichotomyRebuild.NativeTetrahedralOddHermitianFrame
import AdditiveDichotomyRebuild.NativeTetrahedralCanonicalOddCore
import AdditiveDichotomyRebuild.NativeCyclicWeilCoordinateClifford

/-! The natural frame of the odd tetrahedral core is realized on its
original physical wires by one Clifford commuting with the cubic. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics Matrix ProjectiveTower PauliNormalForm PauliSamplingCoordinates
open NativeCanonicalPauliFrame NativePauliNormalizerTrace NativeCanonicalWeilCenter
open NativeCanonicalWeilTrace NativeCanonicalWeilCentralizer NativeCyclicChargeNormalizer
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective NativeExtraspecialPauliFrameBilinear
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial CFSG.LieType.BorelTits
open scoped Matrix BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000

private theorem basis_bit_coefficient {F : Type} [Field F] {n : ℕ} (i j : Fin n) :
    bitCoefficient F (basisBits i j)=(Pi.single i (1:F) : Fin n → F) j := by
  by_cases hij : j=i
  · subst j
    simp [basisBits,Pi.single_apply]
  · simp [basisBits,Pi.single_apply,hij,Ne.symm hij,zeroBits]

private theorem binary_field_loc_axes {F : Type} [Field F] [Finite F] [CharP F 2]
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) {n : ℕ} (i : Fin n) :
    let e := binaryFieldLabelEquiv hF w hw n
    (e (⟨basisBits i⟩,1)).toAdd=Pi.single i 1 ∧
    (e (1,⟨basisBits i⟩)).toAdd=(w:F)•Pi.single i 1 := by
  intro e
  constructor
  · funext j
    change binaryFieldValue (w:F) (basisBits i j) 0=(Pi.single i (1:F) : Fin n → F) j
    simp [binaryFieldValue,basis_bit_coefficient]
  · funext j
    change binaryFieldValue (w:F) 0 (basisBits i j)=((w:F)•Pi.single i (1:F)) j
    simp [binaryFieldValue,basis_bit_coefficient,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem binary_field_global_axes {F : Type} [Field F] [Finite F] [CharP F 2]
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) (n : ℕ) :
    let e := binaryFieldLabelEquiv hF w hw n
    (e (⟨fun _ => 1⟩,1)).toAdd=(fun _ => (1:F)) ∧
    (e (1,⟨fun _ => 1⟩)).toAdd=(w:F)•(fun _ => (1:F)) := by
  intro e
  constructor <;> funext j
  · change binaryFieldValue (w:F) 1 0=1
    simp [binaryFieldValue]
  · change binaryFieldValue (w:F) 0 1=(w:F)*1
    simp [binaryFieldValue]

theorem standard_axis_labels {n : ℕ} (i : Fin n) :
    labelProjective (standardSystem n) (⟨basisBits i⟩,1)=project (xPauliUnit i) ∧
    labelProjective (standardSystem n) (1,⟨basisBits i⟩)=project (zPauliUnit i) ∧
    labelProjective (standardSystem n) (⟨fun _ => 1⟩,1)=project (collectiveAxisUnit n 1) ∧
    labelProjective (standardSystem n) (1,⟨fun _ => 1⟩)=project (collectiveAxisUnit n 3) := by
  refine ⟨?_,?_,?_,?_⟩
  · change project (standardRepresentative (⟨basisBits i⟩,1))=project (xPauliUnit i)
    apply congrArg project
    apply Units.ext
    exact normalMatrix_xPauli i
  · change project (standardRepresentative (1,⟨basisBits i⟩))=project (zPauliUnit i)
    apply congrArg project
    apply Units.ext
    exact normalMatrix_zPauli i
  · rw [labelProjective_eq_maskPauli]
    apply congrArg project
    apply Units.ext
    change pauli (maskLabel (fun _ => 1) (zeroBits n))=tensorPower (unaryPauli 1) n
    rw [show maskLabel (fun _ : Fin n => 1) (zeroBits n)=(fun _ => 1) by
      funext j; simp [maskLabel,zeroBits]] <;> rfl
  · rw [labelProjective_eq_maskPauli]
    apply congrArg project
    apply Units.ext
    change pauli (maskLabel (zeroBits n) (fun _ => 1))=tensorPower (unaryPauli 3) n
    rw [show maskLabel (zeroBits n) (fun _ : Fin n => 1)=(fun _ => 3) by
      funext j; simp [maskLabel,zeroBits]] <;> rfl

/-- The last wire's ordinary Pauli generators go to the original global
Pauli axes, while the order-three physical operator commutes exactly. -/
theorem exists_odd_tetrahedral_frame_clifford
    {F : Type} [Field F] [Finite F] [CharP F 2]
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) {m : ℕ} (hn : Odd (m+1)) :
    let n := m+1
    let e := binaryFieldLabelEquiv hF w hw n
    ∃ (Q : (Fin n→F)≃ₗ[F](Fin n→F)) (W : Matrix.unitaryGroup (Bits n) ℂ),
      Q (Pi.single (Fin.last m) 1)=(fun _ => 1) ∧
      (∀ x, wireSum (Q x)=x (Fin.last m)) ∧
      (∀ x y, gramForm (fourField hF) (1:Matrix (Fin n) (Fin n) F) (Q x) (Q y)=
        gramForm (fourField hF) (1:Matrix (Fin n) (Fin n) F) x y) ∧
      IsCliffordUnitary W.val ∧
      RealizesAction (standardSystem n) (Unitary.toUnits W) (MulAut.congr e.symm (linearLabelAction Q)) ∧
      Commute (Unitary.toUnits W) (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) ∧
      project (conjugationHom (Unitary.toUnits W) (xPauliUnit (Fin.last m)))=project (collectiveAxisUnit n 1) ∧
      project (conjugationHom (Unitary.toUnits W) (zPauliUnit (Fin.last m)))=project (collectiveAxisUnit n 3) := by
  intro n e
  let i : Fin n := Fin.last m
  let σ := unitaryInvolution F 2 1
  obtain ⟨Q,hQ,hLine,hSum⟩ := oddHermitianFrame_exists_four hF (I:=Fin n)
    (by simpa only [Fintype.card_fin] using hn) i
  have hGram (x y : Fin n→F) :
      gramForm (fourField hF) (1:Matrix (Fin n) (Fin n) F) x y=hermitianDot σ x y := by
    rw [gramForm_apply,Matrix.one_mulVec]
    unfold dotProduct hermitianDot
    apply Finset.sum_congr rfl
    intro j _
    have h := ((fourField hF).bar_apply (x j)).trans (unitaryInvolution_apply F 2 1 (x j)).symm
    exact congrArg (fun v : F => v*y j) h
  have hIso (x y : Fin n→F) : gramForm (fourField hF) (1:Matrix (Fin n) (Fin n) F) (Q x) (Q y)=
      gramForm (fourField hF) (1:Matrix (Fin n) (Fin n) F) x y := by
    rw [hGram,hGram,hQ]
  obtain ⟨W,hW,hAct,hC⟩ := exists_cubic_clifford_realizes_natural_isometry hF w hw Q hIso
  let φ := MulAut.congr e.symm (linearLabelAction Q)
  let pX : BinaryLabel n := (⟨basisBits i⟩,1)
  let pZ : BinaryLabel n := (1,⟨basisBits i⟩)
  let uX : BinaryLabel n := (⟨fun _ => 1⟩,1)
  let uZ : BinaryLabel n := (1,⟨fun _ => 1⟩)
  have hProp (p : BinaryLabel n) : (e (φ p)).toAdd=Q (e p).toAdd := by
    have he : e (φ p)=linearLabelAction Q (e p) := e.apply_symm_apply _
    rw [he,linearLabelAction_toAdd]
  obtain ⟨hpx,hpz⟩ := binary_field_loc_axes hF w hw i
  obtain ⟨hux,huz⟩ := binary_field_global_axes hF w hw n
  have hX : φ pX=uX := by
    apply e.injective
    apply Multiplicative.toAdd.injective
    change (e (φ pX)).toAdd=(e uX).toAdd
    rw [hProp,show (e pX).toAdd=Pi.single i 1 from hpx,hLine,
      show (e uX).toAdd=(fun _ => 1) from hux]
  have hZ : φ pZ=uZ := by
    apply e.injective
    apply Multiplicative.toAdd.injective
    change (e (φ pZ)).toAdd=(e uZ).toAdd
    rw [hProp,show (e pZ).toAdd=(w:F)•Pi.single i 1 from hpz,map_smul,hLine,
      show (e uZ).toAdd=(w:F)•(fun _ => 1) from huz]
  obtain ⟨hPX,hPZ,hUX,hUZ⟩ := standard_axis_labels i
  refine ⟨Q,W,hLine,hSum,hIso,hW,hAct,hC,?_,?_⟩
  · have h := (realizesAction_iff (standardSystem n) _ _).mp hAct pX
    rw [hX,show labelProjective (standardSystem n) pX=project (xPauliUnit i) from hPX,
      show labelProjective (standardSystem n) uX=project (collectiveAxisUnit n 1) from hUX,
      MulAut.conj_apply,← map_mul,← map_inv,← map_mul] at h
    exact h
  · have h := (realizesAction_iff (standardSystem n) _ _).mp hAct pZ
    rw [hZ,show labelProjective (standardSystem n) pZ=project (zPauliUnit i) from hPZ,
      show labelProjective (standardSystem n) uZ=project (collectiveAxisUnit n 3) from hUZ,
      MulAut.conj_apply,← map_mul,← map_inv,← map_mul] at h
    exact h


private def maskAxisX {n : ℕ} (a : Bits n) : AmbientGroup n := pauliUnit (maskLabel a (zeroBits n))
private def maskAxisZ {n : ℕ} (a : Bits n) : AmbientGroup n := pauliUnit (maskLabel (zeroBits n) a)
private def maskAxisY {n : ℕ} (a : Bits n) : AmbientGroup n := pauliUnit (maskLabel a a)
private def maskAxisPhase {n : ℕ} (a : Bits n) : ℂˣ :=
  Units.mk0 (pauliPhase (maskLabel a a)) (pauliPhase_ne_zero _)

private theorem phase_mask_left_zero {n : ℕ} (a : Bits n) : pauliPhase (maskLabel (zeroBits n) a)=1 := by
  apply Finset.prod_eq_one
  intro i _
  by_cases h : a i=0 <;> simp [zeroBits,maskLabel,localPhase,h]

private theorem phase_mask_right_zero {n : ℕ} (a : Bits n) : pauliPhase (maskLabel a (zeroBits n))=1 := by
  apply Finset.prod_eq_one
  intro i _
  by_cases h : a i=0 <;> simp [zeroBits,maskLabel,localPhase,h]

private theorem maskAxisX_val {n : ℕ} (a : Bits n) : (maskAxisX a).val=normalMatrix 1 a (zeroBits n) := by
  rw [normalMatrix_eq_scalar_pauli,phase_mask_right_zero,div_one,one_smul] <;> rfl

private theorem maskAxisZ_val {n : ℕ} (a : Bits n) : (maskAxisZ a).val=normalMatrix 1 (zeroBits n) a := by
  rw [normalMatrix_eq_scalar_pauli,phase_mask_left_zero,div_one,one_smul] <;> rfl

private theorem maskAxisXZ_product {n : ℕ} (a : Bits n) :
    maskAxisX a*maskAxisZ a=scalarHom (maskAxisPhase a)⁻¹*maskAxisY a := by
  apply Units.ext
  have hXZ : (maskAxisX a*maskAxisZ a).val = normalMatrix 1 a a := by
    rw [Units.val_mul,maskAxisX_val,maskAxisZ_val,normalMatrix_mul,
      xorBits_zero_right,xorBits_zero_left,character_zero_left,one_mul,one_mul]
  have hY : (scalarHom (maskAxisPhase a)⁻¹*maskAxisY a).val = normalMatrix 1 a a := by
    rw [Units.val_mul,scalarHom_val,smul_mul_assoc,Matrix.one_mul,
      normalMatrix_eq_scalar_pauli,one_div]
    rfl
  exact hXZ.trans hY.symm

private theorem maskAxisPhase_local {n : ℕ} (i : Fin n) : (maskAxisPhase (basisBits i) : ℂ)=Complex.I := by
  change pauliPhase (maskLabel (basisBits i) (basisBits i))=Complex.I
  rw [pauliPhase,Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [basisBits,maskLabel,localPhase]
  · intro j _ hji
    simp [basisBits,maskLabel,localPhase,zeroBits,hji,Ne.symm hji]

private theorem maskAxisPhase_global (n : ℕ) : (maskAxisPhase (fun _ : Fin n => 1) : ℂ)=Complex.I^n := by
  simp [maskAxisPhase,pauliPhase,maskLabel,localPhase,Finset.prod_const]

private theorem canonical_cubic_cycles_mask_axes {F : Type} [Field F] [Finite F] [CharP F 2]
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) {n : ℕ} (a : Bits n) :
    let D := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
    conjugationHom D (maskAxisX a)=maskAxisZ a ∧ conjugationHom D (maskAxisZ a)=maskAxisY a := by
  intro D
  let σ := canonicalCubicBinaryAction hF w hw n
  let pX : BinaryLabel n := (⟨a⟩,1)
  let pZ : BinaryLabel n := (1,⟨a⟩)
  let pY : BinaryLabel n := (⟨a⟩,⟨a⟩)
  have hXZ : σ pX=pZ := by
    have h (i : Fin n) : ((σ pX).1.bits i,(σ pX).2.bits i)=(pZ.1.bits i,pZ.2.bits i) := by
      simpa [pX,pZ,zeroBits] using canonicalCubicBinaryAction_bits hF w hw pX i
    exact Prod.ext (BinaryMask.ext (funext fun i => congrArg Prod.fst (h i)))
      (BinaryMask.ext (funext fun i => congrArg Prod.snd (h i)))
  have hZY : σ pZ=pY := by
    have h (i : Fin n) : ((σ pZ).1.bits i,(σ pZ).2.bits i)=(pY.1.bits i,pY.2.bits i) := by
      simpa [pZ,pY,zeroBits] using canonicalCubicBinaryAction_bits hF w hw pZ i
    exact Prod.ext (BinaryMask.ext (funext fun i => congrArg Prod.fst (h i)))
      (BinaryMask.ext (funext fun i => congrArg Prod.snd (h i)))
  have hx := canonicalCubicBinaryAction_conjugates_pauli_unit hF w hw pX
  have hz := canonicalCubicBinaryAction_conjugates_pauli_unit hF w hw pZ
  change conjugationHom D (maskAxisX a)=pauliUnit (maskLabel (σ pX).1.bits (σ pX).2.bits) at hx
  change conjugationHom D (maskAxisZ a)=pauliUnit (maskLabel (σ pZ).1.bits (σ pZ).2.bits) at hz
  rw [hXZ] at hx
  rw [hZY] at hz
  exact ⟨hx,hz⟩

/-- The ordinary gauge phases for the transported Pauli axes are
fixed by the exact cubic cycle and by the relation between X, Z, and Y. -/
theorem odd_frame_clifford_axes_exact {F : Type} [Field F] [Finite F] [CharP F 2]
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) {m : ℕ} (W : AmbientGroup (m+1))
    (hD : Commute W (collectiveUnit canonicalCubicUnary (m+1) canonicalCubicUnary_unitary))
    (hX : project (conjugationHom W (xPauliUnit (Fin.last m)))=project (collectiveAxisUnit (m+1) 1)) :
    (conjugationHom W (xPauliUnit (Fin.last m))).val=(Complex.I^m)•(collectiveAxisUnit (m+1) 1).val ∧
    (conjugationHom W (zPauliUnit (Fin.last m))).val=(Complex.I^m)•(collectiveAxisUnit (m+1) 3).val := by
  let n := m+1
  let i : Fin n := Fin.last m
  let a := basisBits i
  let u : Bits n := fun _ => 1
  let D := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
  let A := conjugationHom W
  let B := conjugationHom D
  have hlocX : maskAxisX a=xPauliUnit i := Units.ext ((maskAxisX_val a).trans (normalMatrix_xPauli i))
  have hlocZ : maskAxisZ a=zPauliUnit i := Units.ext ((maskAxisZ_val a).trans (normalMatrix_zPauli i))
  have hglobalX : maskAxisX u=collectiveAxisUnit n 1 := by
    apply Units.ext
    change pauli (maskLabel u (zeroBits n))=tensorPower (unaryPauli 1) n
    rw [show maskLabel u (zeroBits n)=(fun _ => 1) by funext j; simp [u,maskLabel,zeroBits]] <;> rfl
  have hglobalZ : maskAxisZ u=collectiveAxisUnit n 3 := by
    apply Units.ext
    change pauli (maskLabel (zeroBits n) u)=tensorPower (unaryPauli 3) n
    rw [show maskLabel (zeroBits n) u=(fun _ => 3) by funext j; simp [u,maskLabel,zeroBits]] <;> rfl
  have hXA : project (A (maskAxisX a))=project (maskAxisX u) := by rwa [hlocX,hglobalX]
  obtain ⟨c,hcX⟩ := (project_eq_iff _ _).mp hXA
  have hC (C : AmbientGroup n) (z : ℂˣ) : conjugationHom C (scalarHom z)=scalarHom z := by
    change C*scalarHom z*C⁻¹=scalarHom z
    have hComm : C*scalarHom z=scalarHom z*C :=
      (FormConventionBridge.scalarMatrixUnit_commute z C).symm
    rw [hComm,mul_assoc,mul_inv_cancel,mul_one]
  have hAB (x : AmbientGroup n) : B (A x)=A (B x) := by
    change D*(W*x*W⁻¹)*D⁻¹=W*(D*x*D⁻¹)*W⁻¹
    calc
      _ = (D*W)*x*(D*W)⁻¹ := by group
      _ = (W*D)*x*(W*D)⁻¹ := by rw [hD.eq]
      _ = _ := by group
  obtain ⟨hBaX,hBaZ⟩ := canonical_cubic_cycles_mask_axes hF w hw a
  obtain ⟨hBuX,hBuZ⟩ := canonical_cubic_cycles_mask_axes hF w hw u
  have hcZ : A (maskAxisZ a)=scalarHom c*maskAxisZ u := by
    have h := congrArg B hcX
    change B (A (maskAxisX a))=B (scalarHom c*maskAxisX u) at h
    rwa [hAB,hBaX,map_mul,hC,hBuX] at h
  have hcY : A (maskAxisY a)=scalarHom c*maskAxisY u := by
    have h := congrArg B hcZ
    change B (A (maskAxisZ a))=B (scalarHom c*maskAxisZ u) at h
    rwa [hAB,hBaZ,map_mul,hC,hBuZ] at h
  have hProd := congrArg A (maskAxisXZ_product a)
  rw [map_mul,map_mul,hcX,hcZ,hC,hcY] at hProd
  have hcProd : (scalarHom c*maskAxisX u)*(scalarHom c*maskAxisZ u)=
      scalarHom (c*c)*(maskAxisX u*maskAxisZ u) := by
    calc
      _ = scalarHom c*(maskAxisX u*scalarHom c)*maskAxisZ u := by group
      _ = scalarHom c*(scalarHom c*maskAxisX u)*maskAxisZ u := by
        have hComm : maskAxisX u*scalarHom c=scalarHom c*maskAxisX u :=
          (FormConventionBridge.scalarMatrixUnit_commute c (maskAxisX u)).symm
        rw [hComm]
      _ = _ := by rw [map_mul]; group
  rw [hcProd,maskAxisXZ_product u] at hProd
  have hphase : c*c*(maskAxisPhase u)⁻¹=(maskAxisPhase a)⁻¹*c := by
    apply scalarHom_injective (ι:=Bits n)
    apply mul_right_cancel (b:=maskAxisY u)
    simpa only [map_mul,mul_assoc] using hProd
  have hc : c=(maskAxisPhase a)⁻¹*maskAxisPhase u := by
    calc
      c=(c*c*(maskAxisPhase u)⁻¹)*maskAxisPhase u*c⁻¹ := by group
      _ = ((maskAxisPhase a)⁻¹*c)*maskAxisPhase u*c⁻¹ := by rw [hphase]
      _ = _ := by rw [mul_assoc ((maskAxisPhase a)⁻¹) c, mul_comm c (maskAxisPhase u)]; group
  have hcval : (c:ℂ)=Complex.I^m := by
    have hI := calc
      (c:ℂ)*Complex.I = (c:ℂ)*(maskAxisPhase a : ℂ) := by rw [maskAxisPhase_local]
      _ = (maskAxisPhase u : ℂ) := by
        have hh : c*maskAxisPhase a=maskAxisPhase u := by
          rw [hc,mul_assoc,mul_comm (maskAxisPhase u) (maskAxisPhase a)]
          group
        exact congrArg Units.val hh
      _ = Complex.I^(m+1) := maskAxisPhase_global _
    rw [pow_succ] at hI
    exact mul_right_cancel₀ Complex.I_ne_zero hI
  rw [hlocX,hglobalX] at hcX
  rw [hlocZ,hglobalZ] at hcZ
  constructor
  · simpa only [Units.val_mul,scalarHom_val,smul_mul_assoc,Matrix.one_mul,hcval] using congrArg Units.val hcX
  · simpa only [Units.val_mul,scalarHom_val,smul_mul_assoc,Matrix.one_mul,hcval] using congrArg Units.val hcZ

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
