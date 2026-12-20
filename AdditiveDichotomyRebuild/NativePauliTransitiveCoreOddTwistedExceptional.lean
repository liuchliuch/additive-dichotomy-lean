import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddOrdinaryExceptional
import CFSG.LieType.Chevalley.DiagramFixedModelSchreier

/-! The diagram-fixed exceptional models retain a faithful defining
action in the original odd characteristic. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativeParityPrimeCore
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.Assembly.LowTwoRank
open CFSG.LieType.Chevalley CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem odd_twist_model_excluded_of_alternating_embedding {N : Type} [Group N]
    {d : ℕ} (hd : 248 < (d+1)/4)
    (φ : alternatingGroup (Fin (d+1)) →* N) (hφ : Function.Injective φ)
    (t : TwistTag) {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f)
    (h : TwistedChevalleyModel N t (p^f)) : False := by
  obtain ⟨K,_,_,hK,σ,hσ,⟨e⟩⟩ := h
  let σ' : K ≃+* K := RingEquiv.ofBijective σ ⟨σ.injective,
    Finite.surjective_of_injective σ.injective⟩
  let C := graphFixedRootGroup t K σ
  have hperf := (finite_fixed_root_group_perfect t hp hf K hK σ hσ).2.2.1
  let g := MulEquiv.subgroupCongr hperf
  let q := QuotientGroup.congr (Subgroup.center _) (Subgroup.center C) g (Subgroup.map_center_eq g)
  have hC : Subgroup.center C = ⊥ := exceptional_fixed_center_trivial t K σ'
  let E := e.trans (q.trans ((QuotientGroup.quotientMulEquivOfEq hC).trans QuotientGroup.quotientBot))
  have hK' : Nat.card K = p^(f*t.order) := by simpa only [pow_mul] using hK
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := finite_field_prime_power_characteristic hp
    (Nat.mul_pos (by omega) (by cases t <;> decide)) hK'
  have h2 : (2 : K) ≠ 0 := CFSG.ClassicalGroups.Orthogonal.two_ne_zero_of_charP p hp2
  let ρ := ((Units.coeHom (Module.End K (RootModule t.tag K))).comp C.subtype).comp E.toMonoidHom
  have hρ : Function.Injective ρ := fun x y hxy => E.injective (Subtype.ext (Units.ext hxy))
  have hlow := defining_degree_lower_bound_of_alternating_embedding φ hφ h2 ρ hρ
  exact (not_le_of_gt hd) (hlow.trans (chevalley_defining_degree_le_248 t.tag K))

/-- The two diagram-fixed odd exceptional models also have bounded
faithful defining degree. -/
theorem no_odd_diagram_exceptional_of_alternating_embedding {N : Type} [Group N]
    {d : ℕ} (hd : 248 < (d+1)/4)
    (φ : alternatingGroup (Fin (d+1)) →* N) (hφ : Function.Injective φ)
    {p f : ℕ} (hp2 : p ≠ 2) : ¬ (ChevalleyExceptionalModel N .twistedE6 p f ∨
      ChevalleyExceptionalModel N .trialityD4 p f) := by
  intro h
  rcases h with h | h
  · obtain ⟨hp,hf,-⟩ := h.1
    exact odd_twist_model_excluded_of_alternating_embedding hd φ hφ .E6 hp hp2 hf h.2
  · obtain ⟨hp,hf,-⟩ := h.1
    exact odd_twist_model_excluded_of_alternating_embedding hd φ hφ .D4 hp hp2 hf h.2

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}
variable (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
  (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
    Subgroup.normalizer ((labelProjective s).range : Set _))
  (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
  (hd : 248 < (d+1)/4)

include hperm hd

theorem actualPauli_normal_no_odd_diagram_exceptional
    (N : Subgroup (linearPauliAction s L hN).range) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N)))
    {p f : ℕ} (hp2 : p ≠ 2) :
    ¬ (ChevalleyExceptionalModel N .twistedE6 p f ∨
      ChevalleyExceptionalModel N .trialityD4 p f) := by
  intro h
  let : Group.IsSolvable (Outer N) := (exceptional_diagram_fixed_model_Schreier N p f).2.2 h
  obtain ⟨φ,hφ⟩ := actualPauli_alternating_embeds_faithful_normal s L hN hperm
    (by omega) N hfaith
  exact no_odd_diagram_exceptional_of_alternating_embedding hd φ hφ hp2 h


theorem actualPauli_prime_simple_socle_not_odd_diagram_exceptional
    (hp : d.Prime) (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ p f : ℕ, p ≠ 2 →
        ¬ (LieModel N .twistedE6 0 p f ∨ LieModel N .trialityD4 0 p f) := by
  intro U
  obtain ⟨N,hNorm,hSimple,hNonComm,hfaith,-⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp (by omega) hm
  let : N.Normal := hNorm
  refine ⟨N,hNorm,hSimple,hNonComm,fun p f hp2 h => ?_⟩
  exact actualPauli_normal_no_odd_diagram_exceptional s L hN hperm hd N hfaith hp2
    (h.imp (fun h => h.chevalleyExceptionalModel (by decide))
      (fun h => h.chevalleyExceptionalModel (by decide)))

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
