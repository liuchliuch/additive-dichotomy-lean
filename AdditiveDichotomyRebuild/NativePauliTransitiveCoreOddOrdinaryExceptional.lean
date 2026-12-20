import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddDefiningDegree
import CFSG.LieType.Chevalley.ExceptionalOrdinaryModelSchreier
import CFSG.ClassicalGroups.Orthogonal.Simple

/-! The actual odd-characteristic untwisted exceptional groups have
bounded defining degree, which is incompatible with the physical
alternating group at sufficiently large prime widths. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativeParityPrimeCore
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.Assembly.LowTwoRank
open CFSG.LieType.Chevalley CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem chevalley_defining_degree_le_248 (τ : Tag) (K : Type) [Field K] :
    Module.finrank K (RootModule τ K) ≤ 248 := by
  let B : Module.Basis (Label τ) K (RootModule τ K) := Finsupp.basisSingleOne
  rw [Module.finrank_eq_card_basis B, Fintype.card_sum, Fintype.card_fin, card_isRoot]
  cases τ <;> decide

private def ordinaryTag (t : StatedLieTag) : Tag :=
  match t with
  | .F4 => .F4
  | .E6 => .E6
  | .E7 => .E7
  | .E8 => .E8
  | _ => .G2

/-- The defining degree of an odd ordinary exceptional model is too
small to contain the wire alternating group beyond the fixed cutoff. -/
theorem no_odd_ordinary_exceptional_of_alternating_embedding {N : Type} [Group N]
    {d : ℕ} (hd : 248 < (d+1)/4)
    (φ : alternatingGroup (Fin (d+1)) →* N) (hφ : Function.Injective φ)
    {t : StatedLieTag} {p f : ℕ}
    (ht : t = .G2 ∨ t = .F4 ∨ t = .E6 ∨ t = .E7 ∨ t = .E8) (hp2 : p ≠ 2) :
    ¬ ChevalleyExceptionalModel N t p f := by
  intro h
  obtain ⟨hp,hf,-⟩ := h.1
  have hm : UntwistedChevalleyModel N (ordinaryTag t) (p^f) := by
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact h.2
  let τ := ordinaryTag t
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup τ hm
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := finite_field_prime_power_characteristic hp hf hK
  have h2 : (2 : K) ≠ 0 := CFSG.ClassicalGroups.Orthogonal.two_ne_zero_of_charP p hp2
  let ρ := ((Units.coeHom (Module.End K (RootModule τ K))).comp
    (adjointGroup τ K).subtype).comp e.toMonoidHom
  have hρ : Function.Injective ρ := fun x y hxy => e.injective (Subtype.ext (Units.ext hxy))
  have hlow := defining_degree_lower_bound_of_alternating_embedding φ hφ h2 ρ hρ
  exact (not_le_of_gt hd) (hlow.trans (chevalley_defining_degree_le_248 τ K))
variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

theorem actualPauli_normal_no_odd_ordinary_exceptional
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hd : 248 < (d+1)/4) (N : Subgroup (linearPauliAction s L hN).range) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N)))
    {t : StatedLieTag} {p f : ℕ}
    (ht : t = .G2 ∨ t = .F4 ∨ t = .E6 ∨ t = .E7 ∨ t = .E8) (hp2 : p ≠ 2) :
    ¬ ChevalleyExceptionalModel N t p f := by
  intro h
  let : Group.IsSolvable (Outer N) := (exceptional_ordinary_model_Schreier N t p f ht h).1
  obtain ⟨φ,hφ⟩ := actualPauli_alternating_embeds_faithful_normal s L hN hperm
    (by omega) N hfaith
  exact no_odd_ordinary_exceptional_of_alternating_embedding hd φ hφ ht hp2 h


theorem actualPauli_prime_simple_socle_not_odd_ordinary_exceptional
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hp : d.Prime) (hd : 248 < (d+1)/4)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ (t : StatedLieTag) (p f : ℕ),
        (t = .G2 ∨ t = .F4 ∨ t = .E6 ∨ t = .E7 ∨ t = .E8) → p ≠ 2 →
        ¬ LieModel N t 0 p f := by
  intro U
  obtain ⟨N,hNorm,hSimple,hNonComm,hfaith,-⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp (by omega) hm
  let : N.Normal := hNorm
  refine ⟨N,hNorm,hSimple,hNonComm,fun t p f ht hp2 hM => ?_⟩
  have ht' : t ∈ chevalleyExceptionalTags := by
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
  exact actualPauli_normal_no_odd_ordinary_exceptional s L hN hperm hd N hfaith ht hp2
    (hM.chevalleyExceptionalModel ht')

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
