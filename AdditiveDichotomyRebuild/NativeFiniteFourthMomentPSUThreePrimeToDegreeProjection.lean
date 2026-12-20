import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeProjection
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPGroupDerivedInvariants
import AdditiveDichotomyRebuild.NativeCoprimeSylowLift

/-! The genuine root lift over the base unitary point is the image of
the derived subgroup of a lifted unipotent radical. Prime-to-p degree
makes this root average nonscalar in either characteristic. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag NativeResidualAlmostSimple NativeCoprimeCentralRootLift
open NativeExtraspecialOperatorBasis Module Representation
open scoped commutatorElement

noncomputable section
set_option maxHeartbeats 2250000
set_option backward.isDefEq.respectTransparency false

variable {G K ι : Type} [Group G] [Finite G] [Field K] [Fintype ι] [DecidableEq ι]
variable {p f : ℕ} [CharP K p]
variable (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (h : UnitaryFieldData p f K)
variable (e : A.simpleSubgroup ≃* hypPSU h 1 1)
variable (hc : Nat.Coprime p (Nat.card (socleLiftProjection A).ker))
variable (ρ : G →* Matrix.unitaryGroup ι ℂ)

/-- The literal root has nonzero common fixed vectors whenever the
defining prime does not divide the represented degree. -/
theorem psu_three_root_invariants_ne_bot_of_not_dvd
    (hnd : ¬ p ∣ Fintype.card ι) :
    Representation.invariants ((MultiplicityBellForms.representation ρ).comp
      (psuThreeRepresentedRoot A h e hc (infL h))) ≠ ⊥ := by
  let U := rkOneUStar h
  let : Fact p.Prime := ⟨h.prime⟩
  have hU : Nat.card U = p^(f*3) := by
    rw [show Nat.card U = Nat.card (rkOneUStar h) from rfl,card_rkOneUStar,←pow_mul]
  let : Finite U := Nat.finite_of_card_ne_zero (by rw [hU]; exact pow_ne_zero _ h.prime.ne_zero)
  let iU : U →* rkOneG h := Subgroup.inclusion (rkOneUStar_le_rkOneG h)
  let π := unitaryThreeSocleProjection A h e
  have hKer : π.ker ≤ Subgroup.center (socleLift A) := by
    rw [show π.ker = _ from unitaryThreeSocleProjection_ker A h e]
    exact socleLiftProjection_ker_central A
  have hpKer : Nat.Coprime p (Nat.card π.ker) := by
    rw [show π.ker = _ from unitaryThreeSocleProjection_ker A h e]
    exact hc
  obtain ⟨β,_,hβ⟩ := exists_injective_lift_of_coprime_kernel (IsPGroup.of_card hU) π
    (unitaryThreeSocleProjection_surjective A h e) hpKer iU (Subgroup.inclusion_injective _)
  let C := Multiplicative h.traceZero
  let E := unitaryThree_root_equiv h (infL h)
  have hCU : unitaryThreePointRoot h (infL h) ≤ U := by
    rw [unitaryThreePointRoot_inf]
    exact rkOneC_le h
  let iC : C →* U := (Subgroup.inclusion hCU).comp E.toMonoidHom
  have hCom : (commutator U).map U.subtype = rkOneC h := by
    change (commutator (rkOneUStar h)).map (rkOneUStar h).subtype = rkOneC h
    rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top,Subgroup.range_subtype,
      ← rkOneC_eq_commutator h]
  have hCmem (c : C) : iC c ∈ commutator U := by
    have hmem : (iC c).val ∈ rkOneC h := by
      rw [← unitaryThreePointRoot_inf]
      exact (E c).property
    rw [← hCom] at hmem
    obtain ⟨u,hu,he⟩ := hmem
    exact (Subtype.ext he : u = iC c) ▸ hu
  have hRoot (c : C) : β (iC c) = unitaryThreeRootLift A h e hc (infL h) c := by
    have he := DFunLike.congr_fun hβ (iC c)
    have hcan := unitaryThreeRootLift_spec A h e hc (infL h) c
    have hπ : π (β (iC c)) = π (unitaryThreeRootLift A h e hc (infL h) c) := by
      apply Subtype.ext
      exact (congrArg (fun x : rkOneG h => x.val) he).trans
        ((congrArg (fun x : rkOneG h => x.val) hcan.1).symm)
    have hpC : c^p = 1 := by
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      change p • (c.toAdd : K) = 0
      rw [nsmul_eq_mul,CharP.cast_eq_zero K p,zero_mul]
    have hpU : β (iC c)^p = 1 := by rw [← map_pow,← map_pow,hpC,map_one,map_one]
    exact unique_pow_lift hKer hpKer hπ hpU hcan.2
  let σ := MultiplicityBellForms.representation ρ
  let τ : Representation ℂ U (ι → ℂ) := σ.comp ((socleLift A).subtype.comp β)
  have hV : Representation.invariants (τ.comp (commutator U).subtype) ≠ ⊥ :=
    pGroup_derived_invariants_ne_bot_of_not_dvd h.prime hU τ
      (by simpa only [Module.finrank_fintype_fun_eq_card] using hnd)
  obtain ⟨v,hv,hv0⟩ := (Submodule.ne_bot_iff _).mp hV
  refine (Submodule.ne_bot_iff _).mpr ⟨v,?_,hv0⟩
  intro c
  have hfix := hv (⟨iC c,hCmem c⟩ : commutator U)
  change σ (β (iC c)).val v = v at hfix
  change σ (unitaryThreeRootLift A h e hc (infL h) c).val v = v
  rwa [hRoot] at hfix

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
