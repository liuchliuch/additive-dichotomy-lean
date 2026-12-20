import AdditiveDichotomyRebuild.NativePSUThreeWeightedRootGeometry
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeProjection
import Mathlib.NumberTheory.MulChar.Lemmas

/-! Genuine exponent-prime lifts of the fixed-field root parameters,
and the trace and covariance of their weighted matrices. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag NativeResidualAlmostSimple NativeCoprimeCentralRootLift
open NativeClassTwoOperatorSystemRepresentatives NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open Module Representation
open scoped Matrix BigOperators ComplexOrder

noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable {G K ι : Type} [Group G] [Field K] [Fintype ι] [DecidableEq ι] {p f : ℕ} [CharP K p]
variable (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (h : UnitaryFieldData p f K)
variable (e : A.simpleSubgroup ≃* hypPSU h 1 1)
variable (hc : Nat.Coprime p (Nat.card (socleLiftProjection A).ker))
variable (v : h.traceZero)

private theorem fixedRoot_parameter_pow (a : Multiplicative h.fixedField) : a^p=1 := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change p • (a.toAdd:K)=0
  rw [nsmul_eq_mul,CharP.cast_eq_zero K p,zero_mul]

private def fixedRootLift (x : UnitaryThreePoint h) : Multiplicative h.fixedField →* socleLift A :=
  liftRootHom (unitaryThreeSocleProjection_surjective A h e)
    (unitaryThreeSocleProjection_ker A h e ▸ socleLiftProjection_ker_central A)
    h.prime (unitaryThreeSocleProjection_ker A h e ▸ hc)
    (psuThreeFixedRoot h v x) (fixedRoot_parameter_pow h)

private theorem fixedRootLift_spec (x : UnitaryThreePoint h) (a : Multiplicative h.fixedField) :
    unitaryThreeSocleProjection A h e (fixedRootLift A h e hc v x a)=psuThreeFixedRoot h v x a ∧
      fixedRootLift A h e hc v x a^p=1 :=
  liftRootHom_spec _ _ _ _ _ _ a

/-- The genuine root homomorphism into the original ambient group. -/
def psuThreeFixedRootRepresented (x : UnitaryThreePoint h) : Multiplicative h.fixedField →* G :=
  (socleLift A).subtype.comp (fixedRootLift A h e hc v x)

theorem psuThreeFixedRootRepresented_injective (hv : v ≠ 0) (x : UnitaryThreePoint h) :
    Function.Injective (psuThreeFixedRootRepresented A h e hc v x) := by
  intro a b hab
  apply psuThreeBaseFixedRoot_injective h v hv
  have hLift : fixedRootLift A h e hc v x a=fixedRootLift A h e hc v x b := Subtype.ext hab
  have hQ := congrArg (unitaryThreeSocleProjection A h e) hLift
  rw [(fixedRootLift_spec A h e hc v x a).1,(fixedRootLift_spec A h e hc v x b).1] at hQ
  exact (MulAut.conj _).injective hQ

theorem psuThreeFixedRootRepresented_conj (z : socleLift A)
    (x y : UnitaryThreePoint h) (c : h.fixedFieldˣ)
    (hQ : ∀ a : h.fixedField, unitaryThreeSocleProjection A h e z *
      psuThreeFixedRoot h v x (Multiplicative.ofAdd a) * (unitaryThreeSocleProjection A h e z)⁻¹ =
      psuThreeFixedRoot h v y (Multiplicative.ofAdd ((c:h.fixedField)*a))) :
    ∀ a : h.fixedField, z.val*psuThreeFixedRootRepresented A h e hc v x (Multiplicative.ofAdd a)*z.val⁻¹ =
      psuThreeFixedRootRepresented A h e hc v y (Multiplicative.ofAdd ((c:h.fixedField)*a)) := by
  intro a
  let b := fixedRootLift A h e hc v x (Multiplicative.ofAdd a)
  let d := fixedRootLift A h e hc v y (Multiplicative.ofAdd ((c:h.fixedField)*a))
  have hb := fixedRootLift_spec A h e hc v x (Multiplicative.ofAdd a)
  have hd := fixedRootLift_spec A h e hc v y (Multiplicative.ofAdd ((c:h.fixedField)*a))
  let P := unitaryThreeSocleProjection A h e
  have he : P (MulAut.conj z b)=P d := by
    change P (z*b*z⁻¹)=P d
    rw [map_mul,map_mul,map_inv,show P b=_ from hb.1,show P d=_ from hd.1]
    exact hQ a
  have hp : (MulAut.conj z b)^p=1 := by rw [←map_pow,show b^p=1 from hb.2,map_one]
  exact congrArg Subtype.val (unique_pow_lift
    (unitaryThreeSocleProjection_ker A h e ▸ socleLiftProjection_ker_central A)
    (unitaryThreeSocleProjection_ker A h e ▸ hc) he hp hd.2)

theorem psuThreeFixedRootRepresented_same_scale (x : UnitaryThreePoint h) (c : h.fixedFieldˣ) :
    ∃ g : socleLift A, ∀ a : h.fixedField,
      g.val*psuThreeFixedRootRepresented A h e hc v x (Multiplicative.ofAdd a)*g.val⁻¹ =
        psuThreeFixedRootRepresented A h e hc v x (Multiplicative.ofAdd ((c:h.fixedField)*a)) := by
  obtain ⟨u,hu⟩ := psuThreeFixedRoot_same_point_scalar h v x c
  obtain ⟨z,hz⟩ := unitaryThreeSocleProjection_surjective A h e u
  exact ⟨z,psuThreeFixedRootRepresented_conj A h e hc v z x x c (by simpa only [hz] using hu)⟩

variable [Fintype h.fixedField]
variable (ρ : G →* Matrix.unitaryGroup ι ℂ)

/-- The literal multiplicatively weighted sum of roots at one point. -/
def psuThreeWeightedRoot (η : MulChar h.fixedField ℂ) (x : UnitaryThreePoint h) : Mat ι :=
  ∑ a : h.fixedField, η a • (ρ (psuThreeFixedRootRepresented A h e hc v x (Multiplicative.ofAdd a))).val

theorem psuThreeWeightedRoot_covariant (η : MulChar h.fixedField ℂ)
    (g : G) (x y : UnitaryThreePoint h) (c : h.fixedFieldˣ)
    (hg : ∀ a : h.fixedField, g*psuThreeFixedRootRepresented A h e hc v x (Multiplicative.ofAdd a)*g⁻¹ =
      psuThreeFixedRootRepresented A h e hc v y (Multiplicative.ofAdd ((c:h.fixedField)*a))) :
    conjugationRepresentation (matrixUnitHom ρ) g (psuThreeWeightedRoot A h e hc v ρ η x) =
      (η c)⁻¹ • psuThreeWeightedRoot A h e hc v ρ η y := by
  classical
  let u := matrixUnitHom ρ
  let β := psuThreeFixedRootRepresented A h e hc v
  let M (a : h.fixedField) := (ρ (β y (Multiplicative.ofAdd a))).val
  have ht (a : h.fixedField) : conjugationRepresentation u g
      (ρ (β x (Multiplicative.ofAdd a))).val = M ((c:h.fixedField)*a) := by
    change (u g:Mat ι)*(u (β x (Multiplicative.ofAdd a)):Mat ι)*(↑(u g)⁻¹:Mat ι)=_
    rw [←Units.val_mul,←Units.val_mul,←map_inv,←map_mul,←map_mul,hg] <;> rfl
  change conjugationRepresentation u g
      (∑ a : h.fixedField, η a • (ρ (β x (Multiplicative.ofAdd a))).val) =
    (η c)⁻¹ • ∑ a : h.fixedField, η a • M a
  simp only [map_sum,map_smul,ht]
  have he := (Equiv.mulLeft₀ (c:h.fixedField) c.ne_zero).bijective.sum_comp
    (fun a : h.fixedField => η a • M a)
  change (∑ a : h.fixedField, η ((c:h.fixedField)*a) • M ((c:h.fixedField)*a))=
    ∑ a : h.fixedField, η a • M a at he
  simp_rw [map_mul,←smul_smul,←Finset.smul_sum] at he
  rw [←he,smul_smul,inv_mul_cancel₀ (MulChar.apply_ne_zero_iff.mpr c.isUnit),one_smul]

private theorem matrix_unitary_trace_ne_dim (U : Matrix.unitaryGroup ι ℂ) (hU : U ≠ 1) :
    Matrix.trace U.val ≠ (Fintype.card ι:ℂ) := by
  intro ht
  have hstar : Matrix.trace (U.valᴴ)=(Fintype.card ι:ℂ) := by
    rw [Matrix.trace_conjTranspose,ht,star_natCast]
  have hPos : Matrix.trace ((1-U.val)*(1-U.val)ᴴ)=0 := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_sub,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,
      show U.val*U.valᴴ=1 from Unitary.mul_star_self_of_mem U.property,
      Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_one,ht,hstar]
    ring
  exact hU (Subtype.ext (sub_eq_zero.mp (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hPos)).symm)

theorem psuThreeWeightedRoot_traceless (η : MulChar h.fixedField ℂ) (hne : η ≠ 1)
    (x : UnitaryThreePoint h) : Matrix.trace (psuThreeWeightedRoot A h e hc v ρ η x)=0 := by
  classical
  let β := psuThreeFixedRootRepresented A h e hc v x
  let M (a : h.fixedField) := (ρ (β (Multiplicative.ofAdd a))).val
  have htrace (a : h.fixedField) (ha : a ≠ 0) : Matrix.trace (M a)=Matrix.trace (M 1) := by
    let c := Units.mk0 a ha
    obtain ⟨z,hz⟩ := psuThreeFixedRootRepresented_same_scale A h e hc v x c
    have he := hz 1
    change z.val*β (Multiplicative.ofAdd 1)*z.val⁻¹=β (Multiplicative.ofAdd (a*1)) at he
    rw [mul_one] at he
    let u := matrixUnitHom ρ
    change Matrix.trace (u (β (Multiplicative.ofAdd a)):Mat ι)=
      Matrix.trace (u (β (Multiplicative.ofAdd 1)):Mat ι)
    rw [←he,map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul]
    exact Matrix.trace_units_conj (u z.val) _
  have hm (a : h.fixedField) : η a*Matrix.trace (M a)=η a*Matrix.trace (M 1) := by
    by_cases ha : a=0
    · rw [ha,MulChar.map_zero,zero_mul,zero_mul]
    · rw [htrace a ha]
  change Matrix.trace (∑ a : h.fixedField, η a • M a)=0
  simp only [Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,hm,←Finset.sum_mul,
    MulChar.sum_eq_zero_of_ne_one hne,zero_mul]

theorem psuThreeWeightedRoot_ne_zero (hρ : Function.Injective ρ) (hv : v ≠ 0)
    (η : MulChar h.fixedField ℂ) (hne : η ≠ 1) (x : UnitaryThreePoint h) :
    psuThreeWeightedRoot A h e hc v ρ η x ≠ 0 := by
  classical
  let β := psuThreeFixedRootRepresented A h e hc v x
  let u := matrixUnitHom ρ
  let M (a : h.fixedField) : Mat ι := (u (β (Multiplicative.ofAdd a)):Mat ι)
  let T := Matrix.trace (M 1)
  let d := (Fintype.card ι:ℂ)
  have htrace (a : h.fixedField) (ha : a ≠ 0) : Matrix.trace (M a)=T := by
    let c := Units.mk0 a ha
    obtain ⟨z,hz⟩ := psuThreeFixedRootRepresented_same_scale A h e hc v x c
    have he := hz 1
    change z.val*β (Multiplicative.ofAdd 1)*z.val⁻¹=β (Multiplicative.ofAdd (a*1)) at he
    rw [mul_one] at he
    change Matrix.trace (u (β (Multiplicative.ofAdd a)):Mat ι)=
      Matrix.trace (u (β (Multiplicative.ofAdd 1)):Mat ι)
    rw [←he,map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul]
    exact Matrix.trace_units_conj (u z.val) _
  have hprod (a b : h.fixedField) : M a*M b=M (a+b) := by
    change (u (β (Multiplicative.ofAdd a)):Mat ι)*(u (β (Multiplicative.ofAdd b)):Mat ι)=_
    rw [←Units.val_mul,←map_mul u,←map_mul β,←ofAdd_add]
  have hM0 : M 0=1 := by
    change (u (β (Multiplicative.ofAdd 0)):Mat ι)=1
    simp only [ofAdd_zero,map_one,Units.val_one]
  have hT : T ≠ d := matrix_unitary_trace_ne_dim _ (by
    intro he
    rw [←map_one ρ] at he
    have hβ := psuThreeFixedRootRepresented_injective A h e hc v hv x
    have hParam := hβ ((hρ he).trans β.map_one.symm)
    exact one_ne_zero (show (1:h.fixedField)=0 from congrArg Multiplicative.toAdd hParam))
  have htr (a : h.fixedField) : Matrix.trace (M a*M (-1))=(if a=1 then d-T else 0)+T := by
    rw [hprod]
    by_cases ha : a=1
    · rw [ha,if_pos rfl,add_neg_cancel,hM0,Matrix.trace_one,sub_add_cancel]
    · rw [if_neg ha,zero_add,htrace]
      exact fun he => ha (by linear_combination he)
  intro hzero
  have hEval := congrArg (fun N : Mat ι => Matrix.trace (N*M (-1))) hzero
  change Matrix.trace ((∑ a : h.fixedField, η a • M a)*M (-1))=Matrix.trace (0*M (-1)) at hEval
  simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,
    zero_mul,Matrix.trace_zero,htr,mul_add,Finset.sum_add_distrib] at hEval
  rw [←Finset.sum_mul,MulChar.sum_eq_zero_of_ne_one hne,zero_mul,add_zero] at hEval
  have hsingle : (∑ a : h.fixedField, η a * (if a=1 then d-T else 0))=d-T := by
    rw [Finset.sum_eq_single 1]
    · rw [if_pos rfl,map_one,one_mul]
    · intro a _ ha
      rw [if_neg ha,mul_zero]
    · simp
  rw [hsingle] at hEval
  exact hT (sub_eq_zero.mp hEval).symm

theorem psuThreeWeightedRoot_form_fixed (η : MulChar h.fixedField ℂ) (he : η (-1)=1)
    (B : MatUnit ι) (hB : ∀ g, (ρ g).val*(B:Mat ι)*(ρ g).val.transpose=(B:Mat ι))
    (x : UnitaryThreePoint h) :
    formAdjoint B (psuThreeWeightedRoot A h e hc v ρ η x)=psuThreeWeightedRoot A h e hc v ρ η x := by
  classical
  let β := psuThreeFixedRootRepresented A h e hc v x
  let u := matrixUnitHom ρ
  let M (a : h.fixedField) : Mat ι := (u (β (Multiplicative.ofAdd a)):Mat ι)
  have hm (a : h.fixedField) : formAdjoint B (M a)=M (-a) := by
    change formAdjoint B (u (β (Multiplicative.ofAdd a)):Mat ι)=
      (u (β (Multiplicative.ofAdd (-a))):Mat ι)
    rw [formAdjoint_representation u B hB,ofAdd_neg,map_inv β]
  have hη (a : h.fixedField) : η (-a)=η a := by rw [←neg_one_mul,map_mul,he,one_mul]
  change formAdjoint B (∑ a : h.fixedField, η a • M a)=∑ a : h.fixedField, η a • M a
  simp only [map_sum,map_smul,hm]
  symm
  simpa only [Function.comp_apply,Equiv.neg_apply,hη]
    using ((Equiv.neg h.fixedField).bijective.sum_comp (fun a => η a • M a)).symm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
