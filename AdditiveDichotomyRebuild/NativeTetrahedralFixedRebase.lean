import AdditiveDichotomyRebuild.NativeTetrahedralCanonicalPermutationModel
import AdditiveDichotomyRebuild.NativeTetrahedralCubicOrientation

/-! The two odd Clifford frames send the same one-dimensional natural
summand to the physical gauge line. Their quotient fixes the exact
tetrahedral action, including the scalar signs of the Pauli axes. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower Matrix
open NativeTetrahedral NativePhysicalV4Sector NativeCanonicalWeilTrace NativeCanonicalPauliFrame
open NativeCyclicChargeNormalizer NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace (RealizesAction)
open NativeCanonicalWeilCentralizer (realizesAction_iff)
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem conjugationHom_scalarUnit {n : ℕ} (U : AmbientGroup n) (z : ℂˣ) :
    conjugationHom U (scalarUnit n z) = scalarUnit n z := by
  change U * scalarUnit n z * U⁻¹ = _
  rw [←scalarUnit_commute z U,mul_inv_cancel_right]

private theorem fixed_of_projective_first_axis_and_cubic {n : ℕ} (U : AmbientGroup n)
    (hX : Commute (project U) (project (collectiveAxisUnit n 1)))
    (hC : Commute U (cubicChargeUnit n)) : Fixed U.val := by
  let X := collectiveAxisUnit n 1
  let Y := collectiveAxisUnit n 2
  let Z := collectiveAxisUnit n 3
  let R := collectiveRotationUnit n
  let u := conjugationHom U
  let r := conjugationHom R
  have hUR : Commute U R := commutes_collectiveRotation_of_canonicalCubic U hC
  have huR (A : AmbientGroup n) : u (r A)=r (u A) := by
    change U*(R*A*R⁻¹)*U⁻¹=R*(U*A*U⁻¹)*R⁻¹
    calc
      _ = (U*R)*A*(U*R)⁻¹ := by group
      _ = (R*U)*A*(R*U)⁻¹ := by rw [hUR.eq]
      _ = _ := by group
  have hcycle (j : Fin 4) : r (collectiveAxisUnit n j)=collectiveAxisUnit n (axisCycle j) := by
    apply Units.ext
    exact rotation_pauli_conjugation (fun _ : Fin n => j)
  have hXY : r X=Y := hcycle 1
  have hYZ : r Y=Z := hcycle 2
  have hx : project (u X)=project X := by
    change project (U*X*U⁻¹)=project X
    rw [map_mul,map_mul,map_inv,hX.eq,mul_inv_cancel_right]
  obtain ⟨c,hc⟩ := (project_eq_iff _ _).mp hx
  have hx' : u X=scalarUnit n c*X := hc
  have hy' : u Y=scalarUnit n c*Y := by
    rw [←hXY,huR,hx',map_mul,conjugationHom_scalarUnit]
  have hz' : u Z=scalarUnit n c*Z := by
    rw [←hYZ,huR,hy',map_mul,conjugationHom_scalarUnit]
  let d : ℂˣ := Units.mk0 (Complex.I^n) (pow_ne_zero n Complex.I_ne_zero)
  have hZX : Z*X=scalarUnit n d*Y := by
    apply Units.ext
    change globalZ n*globalX n=(Complex.I^n • (1 : QubitMatrix n))*globalY n
    rw [Matrix.smul_mul,Matrix.one_mul,globalZ_mul_globalX]
  have ht₁ : u (Z*X) = scalarUnit n c * scalarUnit n c * (Z*X) := by
    rw [map_mul,hz',hx']
    calc
      _ = scalarUnit n c * (Z*scalarUnit n c) * X := by group
      _ = _ := by rw [← scalarUnit_commute c Z]; group
  have ht₂ : u (Z*X) = scalarUnit n c * (Z*X) := by
    rw [hZX,map_mul,conjugationHom_scalarUnit,hy']
    calc
      _ = (scalarUnit n d * scalarUnit n c) * Y := by group
      _ = _ := by rw [scalarUnit_commute d (scalarUnit n c),mul_assoc]
  have hsc : scalarUnit n c = 1 := by
    have he := mul_right_cancel (ht₁.symm.trans ht₂)
    exact mul_left_cancel (he.trans (mul_one _).symm)
  have hX₁ : u X=X := by rw [hx',hsc,one_mul]
  have hZ₁ : u Z=Z := by rw [hz',hsc,one_mul]
  exact ⟨congrArg Units.val ((mul_inv_eq_iff_eq_mul.mp hX₁).symm),
    congrArg Units.val ((mul_inv_eq_iff_eq_mul.mp hZ₁).symm),congrArg Units.val hUR.symm.eq⟩

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
variable {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1} {m : ℕ}

/-- An exact change between two physical odd Clifford frames that send
the last natural coordinate to the constant line is tetrahedral fixed. -/
theorem CanonicalTetrahedralOddCore.physicalFrameChange_fixed
    (D E : CanonicalTetrahedralOddCore hF w hw m) :
    Fixed (Unitary.toUnits E.physicalFrame * (Unitary.toUnits D.physicalFrame)⁻¹).val := by
  let n := m+1
  let f := binaryFieldLabelEquiv hF w hw n
  let A (B : CanonicalTetrahedralOddCore hF w hw m) :=
    MulAut.congr f.symm (linearLabelAction B.naturalFrame)
  let x : BinaryLabel n := (⟨fun _ => 1⟩,1)
  let t : BinaryLabel n := f.symm (Multiplicative.ofAdd (Pi.single (Fin.last m) (1:F)))
  have ht (B : CanonicalTetrahedralOddCore hF w hw m) : A B t=x := by
    apply f.injective
    apply Multiplicative.toAdd.injective
    change (f (f.symm (linearLabelAction B.naturalFrame (f t)))).toAdd=(f x).toAdd
    rw [f.apply_symm_apply,linearLabelAction_toAdd,show f t = _ from f.apply_symm_apply _]
    exact B.ones.trans (binary_field_global_axes hF w hw n).1.symm
  have ha : (A E*(A D)⁻¹) x=x := by
    change A E ((A D).symm x)=x
    have hd : (A D).symm x = t := by
      apply (A D).injective
      exact ((A D).apply_symm_apply x).trans (ht D).symm
    exact (congrArg (A E) hd).trans (ht E)
  let U := Unitary.toUnits E.physicalFrame * (Unitary.toUnits D.physicalFrame)⁻¹
  have hAct : RealizesAction (standardSystem n) U (A E*(A D)⁻¹) :=
    realizes_mul (standardSystem n) E.physicalPauli (realizes_inv (standardSystem n) D.physicalPauli)
  have hx := (realizesAction_iff (standardSystem n) U (A E*(A D)⁻¹)).mp hAct x
  rw [ha,MulAut.conj_apply] at hx
  obtain ⟨_,_,hX,_⟩ := standard_axis_labels (Fin.last m)
  have hx' : Commute (project U) (project (collectiveAxisUnit n 1)) := by
    have h := mul_inv_eq_iff_eq_mul.mp hx
    rwa [show labelProjective (standardSystem n) x=project (collectiveAxisUnit n 1) from hX] at h
  exact fixed_of_projective_first_axis_and_cubic U hx' (E.physicalCubic.mul_left D.physicalCubic.inv_left)

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
