import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSocleOrder
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! The actual physical wire permutation group embeds in the binary Pauli
quotient. The projective Pauli kernel has exponent two, so a physical
three-cycle cannot lie in it. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics ProjectiveTower NumberConservingTower
open NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1600000

private theorem projective_three_cycle_ne_one {d : ℕ} (hd : 3 ≤ d) (b : Bit) :
    ∃ τ : Equiv.Perm (Fin (d+1)), τ.IsThreeCycle ∧
      project (Unitary.toUnits (parityWirePermutation b τ)) ≠ 1 := by
  classical
  let a : Fin (d+1) := ⟨0,by omega⟩
  let c : Fin (d+1) := ⟨1,by omega⟩
  let f : Fin (d+1) := ⟨2,by omega⟩
  let z : Fin (d+1) := ⟨3,by omega⟩
  have hac : a ≠ c := by intro h; cases congrArg Fin.val h
  have haf : a ≠ f := by intro h; cases congrArg Fin.val h
  have hcf : c ≠ f := by intro h; cases congrArg Fin.val h
  have haz : a ≠ z := by intro h; cases congrArg Fin.val h
  have hfz : f ≠ z := by intro h; cases congrArg Fin.val h
  let τ := Equiv.swap a c * Equiv.swap a f
  refine ⟨τ,Equiv.Perm.isThreeCycle_swap_mul_swap_same hac haf hcf, ?_⟩
  let v : Bit := if b = 0 then 1 else 0
  let bits : Bits (d+1) := fun i => if i = a then 1 else if i = z then v else 0
  have hb : weight bits = 1 + v.val := by
    unfold weight
    have he (i : Fin (d+1)) : (bits i).val =
        (if i = a then 1 else 0) + (if i = z then v.val else 0) := by
      by_cases h : i = a
      · subst i; simp [bits,haz]
      · by_cases hi : i = z
        · subst i
          simp [bits,haz.symm]
        · simp [bits,h,hi]
    simp_rw [he]
    simp [Finset.sum_add_distrib]
  let x : parityLabels (d+1) b :=
    ⟨bits, by
      rw [hb]
      fin_cases b <;> norm_num [v]⟩
  let y := (parityWireAction b τ) x
  have hτa : τ a = f := by
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne haf.symm hcf.symm]
  have hyx : y ≠ x := by
    intro h
    have hv := congrArg (fun label : parityLabels (d+1) b => label.val f) h
    change wireAction τ bits f = bits f at hv
    rw [← hτa] at hv
    rw [wireAction_apply, Equiv.symm_apply_apply] at hv
    have hbits : bits (τ a) = 0 := by rw [hτa]; simp [bits,haf.symm,hfz]
    rw [hbits] at hv
    simp [bits] at hv
  intro h
  have h' : project (Unitary.toUnits (parityWirePermutation b τ)) =
      project (1 : MatUnit (parityLabels (d+1) b)) := by simpa
  obtain ⟨u,hu⟩ := (project_eq_iff _ _).mp h'
  rw [mul_one] at hu
  have he := congrArg (fun M : MatUnit (parityLabels (d+1) b) => M.val y x) hu
  change (parityWirePermutation b τ).val y x = ((u : ℂ) • (1 :
    Mat (parityLabels (d+1) b))) y x at he
  rw [parityWirePermutation_val] at he
  have hy : y.val = wireAction τ x.val := rfl
  simp [tensorZParityRestriction, physicalPermutation, permutationMatrix, hy, hyx] at he

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}
variable (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b))
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)

omit [FiniteDimensional (ZMod 2) (Additive P)] in
private theorem projective_square_of_trivial_binary_action (g : L)
    (hg : linearPauliAction s L hN g = 1) : project (Unitary.toUnits g.val)^2 = 1 := by
  let U := Unitary.toUnits g.val
  have hlabel : pauliAction s L hN g = 1 := by
    ext p
    have h := congrArg
      (fun t : LinearMap.GeneralLinearGroup (ZMod 2) (Additive P) => t.val (Additive.ofMul p)) hg
    change Additive.ofMul (pauliAction s L hN g p) = Additive.ofMul p at h
    exact congrArg Additive.toMul h
  have hR : RealizesAction s U (pauliAction s L hN g) := by
    rw [pauliAction_apply]
    exact labelActionOfNormalizer_realizes s _ (hN g)
  have hC : project U ∈ Subgroup.centralizer (projectivePauli s : Set _) := by
    rw [Subgroup.mem_centralizer_iff, projectivePauli_eq_range]
    rintro _ ⟨p,rfl⟩
    have h := hR p
    rw [hlabel, map_mul, map_mul, map_inv] at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  rw [projectivePauli_centralizer] at hC
  change project U ∈ (projectivePauli s : Set _) at hC
  rw [projectivePauli_eq_range] at hC
  obtain ⟨p,hp⟩ := hC
  change labelProjective s p = project U at hp
  change project U ^ 2 = 1
  rw [← hp, pow_two, ← map_mul, (Fact.out : ∀ p : P, p*p=1),map_one]

/-- The actual linear Pauli action of physical wire permutations. -/
def wirePauliAction : Equiv.Perm (Fin (d+1)) →* (linearPauliAction s L hN).range :=
  (linearPauliAction s L hN).rangeRestrict.comp
    ((parityWirePermutation b).codRestrict L hperm)

/-- The physical wire action is faithful on the actual binary labels,
by exclusion of a three-cycle from its kernel. -/
theorem wirePauliAction_injective (hd : 4 ≤ d) :
    Function.Injective (wirePauliAction s L hN hperm) := by
  classical
  let W := wirePauliAction s L hN hperm
  apply (MonoidHom.ker_eq_bot_iff W).mp
  by_contra h
  have hnt : Nontrivial W.ker := (Subgroup.nontrivial_iff_ne_bot W.ker).mpr h
  have hc : 5 ≤ Nat.card (Fin (d+1)) := by rw [Nat.card_fin]; omega
  have hAlt := Equiv.Perm.alternatingGroup_le_of_normal hc hnt
  obtain ⟨τ,hτ,hnot⟩ := projective_three_cycle_ne_one (d := d) (by omega) b
  have hw : W τ = 1 := hAlt hτ.mem_alternatingGroup
  let g : L := ⟨parityWirePermutation b τ,hperm τ⟩
  have hg : linearPauliAction s L hN g = 1 := congrArg Subtype.val hw
  have h₂ := projective_square_of_trivial_binary_action s L hN g hg
  let μ : Equiv.Perm (Fin (d+1)) →* ProjectiveMatrixGroup (parityLabels (d+1) b) :=
    project.comp (Unitary.toUnits.comp (parityWirePermutation b))
  have h₃ : μ τ ^ 3 = 1 := by rw [← map_pow, ← hτ.orderOf, pow_orderOf_eq_one,map_one]
  change μ τ ^ 2 = 1 at h₂
  have he : μ τ = 1 := by
    have h' := h₃
    rw [show (3:ℕ) = 2+1 by decide, pow_succ, h₂, one_mul] at h'
    exact h'
  exact hnot he

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
