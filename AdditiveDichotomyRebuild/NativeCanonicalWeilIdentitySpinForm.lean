import AdditiveDichotomyRebuild.NativeCanonicalWeilChargeProjective
import AdditiveDichotomyRebuild.NativeCanonicalWeilTypesReality
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Tensor spin supplies the literal invariant bilinear form on the
identity charge, with sign determined by the natural rank. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Matrix Module GateSemantics ProjectiveTower NativeCanonicalWeilCenter
open NativeCanonicalWeilTypes NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open NativeCanonicalPauliFrame NativeCanonicalWeilTrace NativeCanonicalWeilCentralizer NativePauliNormalizerTrace
open NativeExtraspecialPauliFrameProjective NativeCanonicalWeilOrbits PauliSamplingCoordinates
open TensorFrameReflection
open CFSG.LinearGroups CFSG.LieType.BorelTits
open scoped MatrixGroups
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem star_mulVec_tensor {I : Type*} [Fintype I] (M : Mat I) (x : I→ℂ) :
    (fun i => star ((M*ᵥx) i))=M.map (starRingEnd ℂ)*ᵥ(fun i => star (x i)) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,star_sum,star_mul',starRingEnd_apply]

private theorem tensor_spin_map_star (n : ℕ) :
    (tensorPower spinMatrix n).map (starRingEnd ℂ)=tensorPower spinMatrix n := by
  ext x y
  change (starRingEnd ℂ) (∏i : Fin n,spinMatrix (x i) (y i))=∏i : Fin n,spinMatrix (x i) (y i)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg (fun M : UnaryMatrix => M (x i) (y i)) spinMatrix_star

private theorem tensor_spin_transpose (n : ℕ) :
    (tensorPower spinMatrix n).transpose=((-1:ℂ)^n)•tensorPower spinMatrix n := by
  have hS : spinMatrix.transpose=(-1:ℂ)•spinMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [spinMatrix]
  ext x y
  change (∏i : Fin n,spinMatrix (y i) (x i))=(-1:ℂ)^n*(∏i : Fin n,spinMatrix (x i) (y i))
  have he (i : Fin n) : spinMatrix (y i) (x i)=(-1:ℂ)*spinMatrix (x i) (y i) :=
    congrArg (fun M : UnaryMatrix => M (x i) (y i)) hS
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

private theorem tensor_spin_as_conjugate (n : ℕ) (x : Bits n→ℂ) :
    tensorPower spinMatrix n *ᵥ x=fun i => star (spinAction n x i) := by
  change tensorPower spinMatrix n *ᵥ x=fun i =>
    star ((tensorPower spinMatrix n *ᵥ (fun j => star (x j))) i)
  rw [star_mulVec_tensor,tensor_spin_map_star]
  simp only [star_star]

local notation "E(" n ")" => cubicChargeEigenspace n 1

/-- The complex bilinear form built from the actual tensor spin matrix. -/
def canonicalIdentitySpinBilin (n : ℕ) : LinearMap.BilinForm ℂ (E(n)) where
  toFun x :=
    { toFun := fun y => (tensorPower spinMatrix n *ᵥ x.val) ⬝ᵥ y.val
      map_add' y z := dotProduct_add _ _ _
      map_smul' c y := dotProduct_smul _ _ _ }
  map_add' x y := by
    ext z
    change (tensorPower spinMatrix n*ᵥ(x.val+y.val))⬝ᵥz.val=_
    rw [Matrix.mulVec_add,add_dotProduct]
    rfl
  map_smul' c x := by
    ext y
    change (tensorPower spinMatrix n*ᵥ(c•x.val))⬝ᵥy.val=_
    rw [Matrix.mulVec_smul,smul_dotProduct]
    rfl

theorem canonicalIdentitySpinBilin_symmetry (n : ℕ) (x y : E(n)) :
    canonicalIdentitySpinBilin n y x=(-1:ℂ)^n*canonicalIdentitySpinBilin n x y := by
  let S := tensorPower spinMatrix n
  change (S*ᵥy.val)⬝ᵥx.val=(-1:ℂ)^n*((S*ᵥx.val)⬝ᵥy.val)
  rw [dotProduct_comm (S*ᵥy.val) x.val]
  have h := Matrix.dotProduct_transpose_mulVec S.transpose x.val y.val
  rw [Matrix.transpose_transpose] at h
  rw [h,show S.transpose=(-1:ℂ)^n•S from tensor_spin_transpose n,Matrix.smul_mulVec,dotProduct_smul,
    dotProduct_comm y.val]
  simp only [smul_eq_mul]

theorem canonicalIdentitySpinBilin_nondegenerate (n : ℕ) : (canonicalIdentitySpinBilin n).Nondegenerate := by
  let B := canonicalIdentitySpinBilin n
  have hleft : B.SeparatingLeft := by
    intro x hx
    by_contra! hx₀
    let y : E(n) := ⟨spinAction n x.val,by
      simpa using spinAction_collective_mem_eigenspace canonicalCubicUnary canonicalCubicUnary_unitary
        canonicalCubicUnary_det x.property⟩
    have hy : y.val≠0 := by
      intro h
      have hh := spinAction_sq n x.val
      change spinAction n y.val=(-1:ℂ)^n•x.val at hh
      rw [h,map_zero] at hh
      have hz : x.val=0 := (smul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (by norm_num))
      exact hx₀ (Subtype.ext hz)
    obtain ⟨i,hi⟩ : ∃ i, y.val i≠0 := by
      by_contra! h
      exact hy (funext h)
    have hz := hx y
    change (tensorPower spinMatrix n*ᵥx.val)⬝ᵥy.val=0 at hz
    rw [tensor_spin_as_conjugate] at hz
    change ∑ j : Bits n,star (y.val j)*y.val j=0 at hz
    have hsum : ∑ j : Bits n, Complex.normSq (y.val j)=0 := by
      have he : (∑ j : Bits n, (Complex.normSq (y.val j):ℂ))=0 := by
        have hnorm (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
          rw [mul_comm,Complex.star_def,Complex.mul_conj]
        simpa only [starRingEnd_apply,hnorm] using hz
      exact_mod_cast he
    have hpos : 0<Complex.normSq (y.val i) := Complex.normSq_pos.mpr hi
    have hle : Complex.normSq (y.val i)≤∑ j : Bits n,Complex.normSq (y.val j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (y.val j)) (Finset.mem_univ i)
    linarith
  refine ⟨hleft,?_⟩
  intro x hx
  apply hleft
  intro y
  have he := canonicalIdentitySpinBilin_symmetry n x y
  change B y x=(-1:ℂ)^n*B x y at he
  rw [hx] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (by norm_num))

/-- The actual restricted matrices inherit the bilinear form preserved by
physical unitary matrices that commute with spin. -/
theorem canonicalIdentitySpinBilin_preserved (n : ℕ) (A : MatUnit (Bits n))
    (hA : (A:QubitMatrix n)∈Matrix.unitaryGroup (Bits n) ℂ)
    (hSpin : spinOnUnits n A=A) (hC : Commute (cubicChargeUnit n) A) :
    let D := collectiveOperator canonicalCubicUnary n
    let T := commutingEigenspaceRestriction D (Matrix.toLinAlgEquiv' (A:QubitMatrix n)) 1
      (hC.map ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Bits n)).toMonoidHom.comp
        (Units.coeHom (QubitMatrix n))))
    ∀ x y : E(n), canonicalIdentitySpinBilin n (T x) (T y)=canonicalIdentitySpinBilin n x y := by
  dsimp only
  let D := collectiveOperator canonicalCubicUnary n
  let M := (A:QubitMatrix n)
  let T := commutingEigenspaceRestriction D (Matrix.toLinAlgEquiv' M) 1
    (hC.map ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Bits n)).toMonoidHom.comp
      (Units.coeHom (QubitMatrix n))))
  intro x y
  change (tensorPower spinMatrix n*ᵥ(M*ᵥx.val))⬝ᵥ(M*ᵥy.val)=
    (tensorPower spinMatrix n*ᵥx.val)⬝ᵥy.val
  rw [tensor_spin_as_conjugate,tensor_spin_as_conjugate,spinAction_commutes_of_fixed A hSpin,star_mulVec_tensor]
  let v := fun i => star (spinAction n x.val i)
  change ((M.map (starRingEnd ℂ))*ᵥv)⬝ᵥ(M*ᵥy.val)=v⬝ᵥy.val
  rw [dotProduct_comm ((M.map (starRingEnd ℂ))*ᵥv),←Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec]
  change v⬝ᵥ((Mᴴ*M)*ᵥy.val)=_
  have hM : Mᴴ * M = 1 := (Unitary.mem_iff.mp hA).1
  rw [hM,Matrix.one_mulVec]

/-- The inverse Gram matrix of spin is the same unit-valued tensor
convention used by the original moment-three form. -/
theorem canonical_identity_charge_spin_form (n : ℕ) :
    let d := cubicChargeIndex n 1
    ∃ B : MatUnit d,
      (B:Mat d).transpose=((-1:ℂ)^n)•(B:Mat d) ∧
      ∀ (A : MatUnit (Bits n)), (A:QubitMatrix n)∈Matrix.unitaryGroup (Bits n) ℂ →
        spinOnUnits n A=A → ∀ hC : Commute (cubicChargeUnit n) A,
        let T := (cubicChargeRestrictionUnit n 1 (cubicChargeCentralizingUnit A hC):Mat d)
        T*(B:Mat d)*T.transpose=(B:Mat d) := by
  let b := Module.finBasis ℂ (E(n))
  let F := canonicalIdentitySpinBilin n
  let d := cubicChargeIndex n 1
  let G := LinearMap.BilinForm.toMatrix b F
  have hG : IsUnit G := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp (canonicalIdentitySpinBilin_nondegenerate n)))
  let H : MatUnit d := hG.unit
  have hH : (H:Mat d)=G := hG.unit_spec
  let B := H⁻¹
  let s := (-1:ℂ)^n
  have hs : s^2=1 := by dsimp only [s]; rw [←pow_mul,mul_comm n 2,pow_mul]; norm_num
  have hSym : (H:Mat d).transpose=s•(H:Mat d) := by
    rw [hH]
    ext i j
    change G j i=s*G i j
    dsimp only [G]
    rw [LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
    exact canonicalIdentitySpinBilin_symmetry n (b i) (b j)
  have hSym' : (B:Mat d).transpose=s•(B:Mat d) := by
    have he := congrArg Matrix.transpose H.inv_val
    rw [Matrix.transpose_mul,Matrix.transpose_one] at he
    change (H:Mat d).transpose*(B:Mat d).transpose=1 at he
    rw [hSym,Matrix.smul_mul] at he
    have hh := congrArg (s • ·) he
    rw [smul_smul,←pow_two,hs,one_smul] at hh
    have hBH : (B:Mat d)*(H:Mat d)=1 := H.inv_val
    calc
      (B:Mat d).transpose=(B:Mat d)*((H:Mat d)*(B:Mat d).transpose) := by
        rw [←Matrix.mul_assoc,hBH,Matrix.one_mul]
      _ = _ := by rw [hh,Matrix.mul_smul,Matrix.mul_one]
  refine ⟨B,hSym',?_⟩
  intro A hA hSpin hC
  let D := collectiveOperator canonicalCubicUnary n
  let L := commutingEigenspaceRestriction D (Matrix.toLinAlgEquiv' (A:QubitMatrix n)) 1
    (hC.map ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Bits n)).toMonoidHom.comp
      (Units.coeHom (QubitMatrix n))))
  let T := cubicChargeRestrictionUnit n 1 (cubicChargeCentralizingUnit A hC)
  have hTTinv : (T:Mat d)*((T⁻¹:MatUnit d):Mat d)=1 := by
    rw [←Units.val_mul,mul_inv_cancel,Units.val_one]
  have hF : F.comp L L=F := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact canonicalIdentitySpinBilin_preserved n A hA hSpin hC x y
  have hT : (T:Mat d)=LinearMap.toMatrix b b L := by
    rw [cubicChargeRestrictionUnit_val]
    rfl
  have hInv : (T:Mat d).transpose*(H:Mat d)*(T:Mat d)=(H:Mat d) := by
    rw [hH,hT]
    have h := congrArg (LinearMap.BilinForm.toMatrix b) hF
    rw [LinearMap.BilinForm.toMatrix_comp b b] at h
    exact h
  have hL : (T:Mat d).transpose*(H:Mat d)=(H:Mat d)*((T⁻¹:MatUnit d):Mat d) := by
    have h := congrArg (fun M : Mat d => M*((T⁻¹:MatUnit d):Mat d)) hInv
    rwa [Matrix.mul_assoc _ (T:Mat d) ((T⁻¹:MatUnit d):Mat d),hTTinv,Matrix.mul_one] at h
  have hR : (B:Mat d)*(T:Mat d).transpose=((T⁻¹:MatUnit d):Mat d)*(B:Mat d) := by
    have hBH : (B:Mat d)*(H:Mat d)=1 := H.inv_val
    have hHB : (H:Mat d)*(B:Mat d)=1 := H.val_inv
    calc
      _ = ((B:Mat d)*(T:Mat d).transpose)*(H:Mat d)*(B:Mat d) := by
        rw [Matrix.mul_assoc _ (H:Mat d) (B:Mat d),hHB,Matrix.mul_one]
      _ = (B:Mat d)*((T:Mat d).transpose*(H:Mat d))*(B:Mat d) := by
        rw [Matrix.mul_assoc (B:Mat d) (T:Mat d).transpose (H:Mat d)]
      _ = (B:Mat d)*((H:Mat d)*((T⁻¹:MatUnit d):Mat d))*(B:Mat d) := by rw [hL]
      _ = _ := by rw [←Matrix.mul_assoc (B:Mat d) (H:Mat d) ((T⁻¹:MatUnit d):Mat d),hBH,Matrix.one_mul]
  change (T:Mat d)*(B:Mat d)*(T:Mat d).transpose=(B:Mat d)
  rw [Matrix.mul_assoc,hR,←Matrix.mul_assoc,hTTinv,Matrix.one_mul]

/-- A charge-centralizing canonical representative is fixed by spin
projectively, since both operators induce the same complete Pauli action. -/
theorem canonicalNaturalLift_spin_projective {F : Type} [Field F] [Finite F] [CharP F 2]
    {n : ℕ} (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1) (M : GL (Fin n) F)
    (A : MatUnit (Bits n)) (hA : RealizesAction (standardSystem n) A (generalLinearWeilBinaryAction hF w hw n M))
    (hC : Commute (cubicChargeUnit n) A) : project (spinOnUnits n A)=project A := by
  let D := cubicChargeUnit n
  let S := standardSystem n
  let σ := generalLinearWeilBinaryAction hF w hw n M
  let τ := canonicalCubicBinaryAction hF w hw n
  let e := binaryFieldLabelEquiv hF w hw n
  have hf (p : BinaryLabel n) (hp : τ p=p) : p=1 := by
    apply e.injective
    rw [map_one]
    apply scalarLabel_fixedFree w hw
    have he := congrArg e hp
    change e (e.symm (linearLabelAction (scalarLinearAction w) (e p)))=e p at he
    rwa [e.apply_symm_apply] at he
  have hS (p : BinaryLabel n) : project (spinOnUnits n (S.representative p))=project (S.representative p) := by
    let P := pauliUnit (maskLabel p.1.bits p.2.bits)
    have he : project (S.representative p)=project P := labelProjective_eq_maskPauli p
    have hP : project (spinOnUnits n P)=project P := by
      apply spinOnUnits_fixes_pauli_ray P (maskLabel p.1.bits p.2.bits) 1
      change PauliSamplingCoordinates.pauli (maskLabel p.1.bits p.2.bits) =
        (1 : ℂ) • BellPauliVectorization.pauli (maskLabel p.1.bits p.2.bits)
      rw [one_smul]
      rfl
    exact (spinOnUnits_preserves_projective_eq he).trans (hP.trans he.symm)
  have hSpin : RealizesAction S (spinOnUnits n A) σ := by
    intro p
    have he := spinOnUnits_preserves_projective_eq (hA p)
    simp only [map_mul,map_inv] at he
    change project (spinOnUnits n A) * project (spinOnUnits n (S.representative p)) *
      (project (spinOnUnits n A))⁻¹ = project (spinOnUnits n (S.representative (σ p))) at he
    rw [hS p,hS (σ p)] at he
    simpa only [map_mul,map_inv] using he
  have hD : spinOnUnits n D=D := spinOnUnits_collective canonicalCubicUnary
    canonicalCubicUnary_unitary canonicalCubicUnary_det
  have hComm : Commute (spinOnUnits n A) D := by
    have he := hC.symm.map (spinOnUnits n)
    rwa [hD] at he
  exact commuting_lift_unique S _ _ D σ τ hSpin hA (canonicalCubicBinaryAction_realized hF w hw)
    (hComm.map project) (hC.symm.map project) hf

/-- A nonzero real full trace chooses the exactly spin-fixed
representative on its projective fiber. -/
theorem spin_eq_of_project_of_real_trace {n : ℕ} (A : MatUnit (Bits n))
    (h : project (spinOnUnits n A)=project A)
    (ht : star ((A:QubitMatrix n).trace)=(A:QubitMatrix n).trace)
    (ht₀ : (A:QubitMatrix n).trace≠0) : spinOnUnits n A=A := by
  refine matrixUnit_eq_of_project_trace _ _ h ?_ ht₀
  rw [spinOnUnits_val]
  let S := tensorPower spinMatrix n
  change (S*(A:QubitMatrix n).map (starRingEnd ℂ)*Sᴴ).trace=(A:QubitMatrix n).trace
  rw [Matrix.trace_mul_comm (S*(A:QubitMatrix n).map (starRingEnd ℂ)) Sᴴ,←Matrix.mul_assoc,
    (tensorPower_isUnitary spinMatrix_unitary n).1,Matrix.one_mul]
  exact (AddMonoidHom.map_trace (starRingEnd ℂ) (A : QubitMatrix n)).symm.trans ht

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
