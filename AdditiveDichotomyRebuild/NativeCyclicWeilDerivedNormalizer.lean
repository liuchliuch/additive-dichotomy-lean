import AdditiveDichotomyRebuild.NativeCyclicWeilCenterFixedAutomorphism
import AdditiveDichotomyRebuild.NativeCyclicBlockCenterCanonical
import AdditiveDichotomyRebuild.NativeFrameTowerTransport
import CFSG.LieType.Universal.Unitary.Clause0
import CFSG.LinearAlgebra.LinearGroups.UnitaryScalarKernel

/-! The actual characteristic core of a physical width group induces
natural unitary conjugation once its cubic scalar is identified. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix MonomialCircuitEstimator ProjectiveTower
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes NativeCanonicalWeilTrace
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeFrameTowerTransport CommonUnaryFrame
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open CFSG.Open
open scoped Matrix MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

private theorem map_eq_bar (hF : Nat.card F = 4) (A : Matrix (Fin n) (Fin n) F) :
    A.map (unitaryInvolution F 2 1) = A.map (fourField hF).bar := by
  ext i j
  rw [Matrix.map_apply,Matrix.map_apply,unitaryInvolution_apply,(fourField hF).bar_apply]

private theorem standardSU_eq_gramSU (hF : Nat.card F = 4) :
    StandardSU F n = gramSU (fourField hF) (antidiag n : Matrix (Fin n) (Fin n) F) := by
  ext g
  rw [CFSG.LieType.Universal.Unitary.mem_SU,mem_gramSU,conjTr,map_eq_bar hF]
  exact and_comm

omit [Finite F] [CharP F 2] in
private theorem antidiagGram_prime (J : GL (Fin n) F)
    (hJ : (J : Matrix (Fin n) (Fin n) F) = antidiag n) : IsPrimeFormGram J where
  symm := by
    rw [hJ]
    ext i j
    simp only [Matrix.transpose_apply,antidiag,Matrix.of_apply]
    by_cases h : i = Fin.rev j
    · rw [ite_eq_left h,ite_eq_left (by rw [h,Fin.rev_rev])]
    · rw [ite_eq_right h,ite_eq_right (fun e => h (by rw [e,Fin.rev_rev]))]
  prime := by
    intro i j
    rw [hJ]
    simp only [antidiag,Matrix.of_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _

private theorem gramSU_scalars_eq_center (hF : Nat.card F = 4) (hn : 4 ≤ n) :
    let h := fourField hF
    let H := gramSU h (antidiag n : Matrix (Fin n) (Fin n) F)
    normOneScalars h H n = Subgroup.center H := by
  intro h H
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 : Nat.card F = (2 ^ 1)^2 := hF
  have hnq : (n, 2 ^ 1) ≠ (3, 2) := fun e => by have := congrArg Prod.fst e; omega
  have hcenter : Subgroup.center (StatedSU n 2 F) =
      (StatedScalars (Fin n) F).subgroupOf (StatedSU n 2 F) :=
    (isQuasisimple_statedSU_of_card h4 (show 3 ≤ n by omega) hnq).2
  obtain ⟨P,hP⟩ := exists_wittMatrix h4 n
  let E : H ≃* StatedSU n 2 F := (MulEquiv.subgroupCongr (standardSU_eq_gramSU hF).symm).trans
    ((conjEquiv P hP).trans (MulEquiv.subgroupCongr (SUid_eq_statedSU h4 n)))
  refine le_antisymm (normOneScalars_le_center h H n) (fun z hz => ?_)
  have hEz := Subgroup.mem_map_of_mem E.toMonoidHom hz
  rw [CFSG.LieType.Universal.Unitary.map_center_mulEquiv E,hcenter] at hEz
  change ∃ u : Fˣ, Matrix.GeneralLinearGroup.scalar (Fin n) u = P * z.val * P⁻¹ at hEz
  obtain ⟨u,hu⟩ := hEz
  have hval : z.val = Matrix.GeneralLinearGroup.scalar (Fin n) u := by
    calc
      _ = P⁻¹ * (P * z.val * P⁻¹) * P := by group
      _ = P⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin n) u * P := by rw [hu]
      _ = _ := by rw [(commute_scalar u P⁻¹).eq,mul_assoc,inv_mul_cancel,mul_one]
  have hc : Nat.card Fˣ = 3 := by rw [Nat.card_units,hF]
  have hpow : u^3 = 1 := by rw [← hc,pow_card_eq_one']
  have hnorm : h.norm (u : F) = 1 := by
    change (u : F) * h.bar (u : F) = 1
    rw [h.bar_apply]
    change (u : F) * (u : F)^2 = 1
    rw [← pow_succ']
    exact congrArg Units.val hpow
  have hdet : Matrix.GeneralLinearGroup.det z.val = 1 := Units.ext z.property.2
  rw [hval,Matrix.GeneralLinearGroup.det_scalar,Fintype.card_fin] at hdet
  exact ⟨u,hnorm,hdet,hval⟩

theorem standardSU_centerFixed_automorphism_is_unitary
    (hF : Nat.card F = 4) (hn : 4 ≤ n) (h₃ : 3 ∣ n)
    (ω : Fˣ) (hω : ω ≠ 1) (α : MulAut (StandardSU F n))
    (hfix : α (cubicScalarSU hF h₃ ω) = cubicScalarSU hF h₃ ω) :
    ∃ A : GL (Fin n) F,
      conjTr (unitaryInvolution F 2 1) (A : Matrix (Fin n) (Fin n) F) * antidiag n *
        (A : Matrix (Fin n) (Fin n) F) = antidiag n ∧
      ∀ g : StandardSU F n, (α g).val = A * g.val * A⁻¹ := by
  let h := fourField hF
  let J : GL (Fin n) F := ⟨antidiag n,antidiag n,antidiag_mul_self n,antidiag_mul_self n⟩
  have hJ : (J : Matrix (Fin n) (Fin n) F) = antidiag n := rfl
  have hprime := antidiagGram_prime J hJ
  have hE : StandardSU F n = gramSU h (J : Matrix (Fin n) (Fin n) F) :=
    standardSU_eq_gramSU hF
  let E := MulEquiv.subgroupCongr hE
  let β : MulAut (gramSU h (J : Matrix (Fin n) (Fin n) F)) := E.symm.trans (α.trans E)
  have hβ (g : StandardSU F n) : β (E g) = E (α g) := by
    change E (α (E.symm (E g))) = E (α g)
    rw [E.symm_apply_apply]
  let z := cubicScalarSU hF h₃ ω
  have hz : (E z).val = GeneralLinearGroup.scalar (Fin n) ω := rfl
  have hβz : β (E z) = E z := by rw [hβ]; exact congrArg E hfix
  let _ := standardSU_isPerfect hF hn
  let _ := Group.IsPerfect.ofSurjective (f := E.toMonoidHom) E.surjective
  have hZ := gramSU_scalars_eq_center hF hn
  obtain ⟨A,hA⟩ := primeForm_centerFixed_automorphism_is_unitary h hn hprime hZ β ω hω (E z) hz hβz
  refine ⟨A.val,?_,fun g => ?_⟩
  · have hu := mem_primeFormUnitary.mp A.property
    change ((A.val : Matrix (Fin n) (Fin n) F).map h.bar)ᵀ * antidiag n *
      (A.val : Matrix (Fin n) (Fin n) F) = antidiag n at hu
    rw [conjTr,map_eq_bar hF]
    exact hu
  · have he := congrArg (fun f : MulAut (gramSU h (J : Matrix (Fin n) (Fin n) F)) => (f (E g)).val) hA
    change (β (E g)).val = A.val * (E g).val * A.val⁻¹ at he
    rw [hβ] at he
    exact he

/-- The literal scalar generator has the two possible images under an
automorphism of the original rank-divisible-by-three group. -/
theorem standardSU_cubicScalar_automorphism_cases
    (hF : Nat.card F = 4) (hn : 4 ≤ n) (h₃ : 3 ∣ n)
    (w : Fˣ) (hw : w ≠ 1) (α : MulAut (StandardSU F n)) :
    α (cubicScalarSU hF h₃ w) = cubicScalarSU hF h₃ w ∨
      α (cubicScalarSU hF h₃ w) = (cubicScalarSU hF h₃ w)⁻¹ := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hF' : Nat.card F = (2^1)^2 := hF
  obtain ⟨R,hR⟩ := exists_wittMatrix hF' n
  let e : StandardSU F n ≃* StatedSU n 2 F :=
    (conjEquiv R hR).trans (MulEquiv.subgroupCongr (SUid_eq_statedSU hF' n))
  let Z := Subgroup.center (StandardSU F n)
  have hZ := CFSG.LieType.Universal.Unitary.map_center_mulEquiv e
  have hcZ : Nat.card Z = 3 := by
    have hS : Subgroup.center (StatedSU n 2 F) =
        (StatedScalars (Fin n) F).subgroupOf (StatedSU n 2 F) :=
      (isQuasisimple_statedSU_of_card hF' (by omega) (by
        intro h
        have he := congrArg Prod.fst h
        omega)).2
    rw [Nat.card_congr (e.subgroupMap Z).toEquiv]
    change Nat.card (Subgroup.map e.toMonoidHom (Subgroup.center (StandardSU F n)))=3
    rw [hZ,hS]
    have hCard := (CFSG.LinearGroups.unitary_scalar_kernel (n := n) (f := 1)
      Nat.prime_two hF' (by omega)).2.2
    have hGcd : Nat.gcd n 3 = 3 := Nat.gcd_eq_right h₃
    simpa [hGcd] using hCard
  let z := cubicScalarSU hF h₃ w
  have hz₀ : z ≠ 1 := by
    intro h
    let i : Fin n := ⟨0,by omega⟩
    have h0 := congrArg (fun x : StandardSU F n => x.val.val i i) h
    apply hw
    apply Units.ext
    change (GeneralLinearGroup.scalar (Fin n) w).val i i = (1 : F) at h0
    simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal] using h0
  let zZ : Z := ⟨z,cubicScalarSU_central hF h₃ w⟩
  have hzZ : orderOf zZ = 3 := orderOf_eq_prime
    (Subtype.ext (cubicScalarSU_cube hF h₃ w)) (fun h => hz₀ (congrArg Subtype.val h))
  have hGen : Subgroup.zpowers zZ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers,hzZ,hcZ]
  have hy : α z ∈ Z := by
    have hm := Subgroup.mem_map_of_mem α.toMonoidHom zZ.property
    rw [CFSG.LieType.Universal.Unitary.map_center_mulEquiv α] at hm
    exact hm
  let yZ : Z := ⟨α z,hy⟩
  have hp : IsOfFinOrder zZ := orderOf_pos_iff.mp (by rw [hzZ]; decide)
  have hyG : yZ ∈ Subgroup.zpowers zZ := hGen.symm ▸ Subgroup.mem_top yZ
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (hp.mem_zpowers_iff_mem_range_orderOf.mp hyG)
  have hj3 : j < 3 := hzZ ▸ Finset.mem_range.mp hj
  have he' : z^j = α z := congrArg Subtype.val he
  interval_cases j
  · exfalso
    exact hz₀ (α.injective ((by simpa using he'.symm : α z = 1).trans α.map_one.symm))
  · exact Or.inl (by simpa using he'.symm)
  · have hw' : z^2 * z = 1 := by rw [← pow_succ]; exact cubicScalarSU_cube hF h₃ w
    exact Or.inr (he'.symm.trans (eq_inv_of_mul_eq_one_left hw'))

/-- The normal action on an actual ambient derived core is pulled back
through its ordinary representation. Exact collective symmetry forces
the pulled-back action to be unitary on the natural module. -/
theorem actualDerivedCore_widthAction_is_unitary
    (hF : Nat.card F = 4) (hn : 4 ≤ n) (h₃ : 3 ∣ n) (G : GateLibrary) (m : ℕ)
    (C : AmbientGroup n) (ρ : StandardSU F n →* AmbientGroup n)
    (hρ : Function.Injective (fun g => project (ρ g)))
    (hCore : ρ.range = (derivedSeries (widthGroup G n) m).map
      ((conjugationHom C).comp (widthGroup G n).subtype))
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (ω : Fˣ) (hω : ω ≠ 1)
    (hZ : project (ρ (cubicScalarSU hF h₃ ω)) =
      project (conjugationHom C (collectiveUnit D n hU)))
    (u : widthGroup G n) (hu : Commute u.val (collectiveUnit D n hU)) :
    ∃ (α : MulAut (StandardSU F n)) (A : GL (Fin n) F),
      (∀ g, ρ (α g) = conjugationHom (conjugationHom C u.val) (ρ g)) ∧
      (conjTr (unitaryInvolution F 2 1) (A : Matrix (Fin n) (Fin n) F) * antidiag n *
        (A : Matrix (Fin n) (Fin n) F) = antidiag n) ∧
      ∀ g, (α g).val = A * g.val * A⁻¹ := by
  let H := widthGroup G n
  let L := derivedSeries H m
  let _ : L.Normal := derivedSeries_normal H m
  let f := ((conjugationHom C).comp H.subtype).comp L.subtype
  have hiC : Function.Injective (conjugationHom C) := (MulAut.conj C).injective
  have hf : Function.Injective f := hiC.comp (Subtype.val_injective.comp Subtype.val_injective)
  have hr : Function.Injective ρ := fun _ _ he => hρ (congrArg project he)
  have hEq : ρ.range = f.range := by
    change ρ.range = (((conjugationHom C).comp H.subtype).comp L.subtype).range
    rw [MonoidHom.range_comp,Subgroup.range_subtype]
    exact hCore
  let e : StandardSU F n ≃* L := (MonoidHom.ofInjective hr).trans
    ((MulEquiv.subgroupCongr hEq).trans (MonoidHom.ofInjective hf).symm)
  have he (g : StandardSU F n) : f (e g) = ρ g :=
    MonoidHom.apply_ofInjective_symm hf ((MulEquiv.subgroupCongr hEq) (MonoidHom.ofInjective hr g))
  let β : MulAut L := MulAut.conjNormal u
  let α : MulAut (StandardSU F n) := e.trans (β.trans e.symm)
  have hα (g : StandardSU F n) : ρ (α g) = conjugationHom (conjugationHom C u.val) (ρ g) := by
    have heβ : e (α g) = β (e g) := e.apply_symm_apply _
    rw [← he (α g),heβ,← he g]
    change conjugationHom C (u.val * (e g).val.val * u.val⁻¹) =
      conjugationHom C u.val * conjugationHom C (e g).val.val * (conjugationHom C u.val)⁻¹
    rw [map_mul,map_mul,map_inv]
  have hfix : α (cubicScalarSU hF h₃ ω) = cubicScalarSU hF h₃ ω := by
    let z := cubicScalarSU hF h₃ ω
    apply hρ
    change project (ρ (α z)) = project (ρ z)
    rw [hα]
    change project (conjugationHom C u.val * ρ z * (conjugationHom C u.val)⁻¹) = project (ρ z)
    rw [map_mul,map_mul,map_inv]
    rw [show project (ρ z) = project (conjugationHom C (collectiveUnit D n hU)) from hZ]
    have h := (hu.map (conjugationHom C)).map (project (ι := Bits n))
    rw [h.eq,mul_assoc,mul_inv_cancel,mul_one]
  obtain ⟨A,hA,hAct⟩ := standardSU_centerFixed_automorphism_is_unitary hF hn h₃ ω hω α hfix
  exact ⟨α,A,hα,hA,hAct⟩

/-- The natural permutation-intertwiner hypothesis follows directly from
the actual ambient core and its physical collective scalar. -/
theorem actualDerivedCore_physicalPermutation_NaturalAction
    (hF : Nat.card F = 4) (hn : 4 ≤ n) (h₃ : 3 ∣ n) (G : GateLibrary) (m : ℕ)
    (C : AmbientGroup n) (ρ : StandardSU F n →* AmbientGroup n)
    (hρ : Function.Injective (fun g => project (ρ g)))
    (hCore : ρ.range = (derivedSeries (widthGroup G n) m).map
      ((conjugationHom C).comp (widthGroup G n).subtype))
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (ω : Fˣ) (hω : ω ≠ 1)
    (hZ : project (ρ (cubicScalarSU hF h₃ ω)) =
      project (conjugationHom C (collectiveUnit D n hU))) :
    ∀ π : Equiv.Perm (Fin n), ∃ (α : MulAut (StandardSU F n)) (A : GL (Fin n) F),
      (∀ g, ρ (α g) = conjugationHom (conjugationHom C (physicalPermutationHom n π)) (ρ g)) ∧
      ∀ g, (α g).val = A * g.val * A⁻¹ := by
  intro π
  let p : widthGroup G n := ⟨physicalPermutationHom n π,physicalPermutation_mem_widthGroup G π⟩
  have hp : Commute p.val (collectiveUnit D n hU) := Units.ext
    (tensorPower_commutes_physicalPermutation D π).symm
  obtain ⟨α,A,hα,_,hAct⟩ := actualDerivedCore_widthAction_is_unitary hF hn h₃ G m C ρ hρ hCore
    D hU ω hω hZ p hp
  exact ⟨α,A,hα,hAct⟩

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
