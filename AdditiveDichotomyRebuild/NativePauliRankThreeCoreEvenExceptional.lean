import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOddSocle
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenG2
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenF4
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenE
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenTwistedE6

/-! The actual rank-three Pauli orbit supplies the primitive prime
needed to exclude six even-field exceptional socle types. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module NativePauliTransitiveCore
open NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.Blueprint CFSG.Open CFSG.Timmesfeld
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Neither sign of the actual quadratic level action permits a G₂, F₄,
E₆, E₇, E₈, or twisted E₆ socle of characteristic two at prime width. -/
theorem canonical_rank_three_no_even_exceptional_six
    {k : ℕ} (hk : 4 ≤ k) (hp : (k+1).Prime) {ε : Bool}
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N)))
    {t : StatedLieTag} {f : ℕ}
    (ht : t = .G2 ∨ t = .F4 ∨ (t = .E6 ∨ t = .E7 ∨ t = .E8) ∨ t = .twistedE6) :
    ¬ LieModel N t 0 2 f := by
  intro hModel
  let Q := canonicalLabelQuotient s u hn
  let : Finite Q := Finite.of_surjective (canonicalLabelProjection s u hn)
    (canonicalLabelProjection_surjective s u hn)
  let : Finite N := Subtype.finite
  have h6 : k+1 ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
  obtain ⟨r,hr,-,hord,hrAut⟩ := canonical_rank_three_socle_orbit_prime hk h6 A hA s u hn hO hU hm N hfaith
  let j := orderOf (2 : ZMod r)
  have hj : 0 < j := by change 0 < orderOf (2 : ZMod r); rcases hord with h | h <;> rw [h] <;> omega
  have hdj : k+1 ∣ j := by
    change k+1 ∣ orderOf (2 : ZMod r)
    rcases hord with h | h
    · rw [h]
    · exact h ▸ dvd_mul_left _ _
  have hPrim : IsPrimitivePrimeDivisor r j := ⟨hr,Bang.primitive_of_orderOf rfl⟩
  let ρ := Q.subtype.comp N.subtype
  have hρ : Function.Injective ρ := Q.subtype_injective.comp N.subtype_injective
  have hdim : finrank (ZMod 2) (HyperbolicSpace (k+1)) = 2*(k+1) := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  rcases ht with rfl | rfl | hE | rfl
  · exact no_even_G2_of_rank_primitive_aut hp (by omega) hModel hdim hj hdj hPrim hrAut ρ hρ
  · exact no_even_F4_of_rank_primitive_aut hp (by omega) hModel hdim hj hdj hPrim hrAut ρ hρ
  · exact no_even_ordinary_E_of_rank_primitive_aut hp (by omega) hE hModel hj hdj hPrim hrAut ρ hρ hdim
  · exact no_even_twisted_E6_of_rank_primitive_aut hp (by omega) hModel hdim hj hdj hPrim hrAut ρ hρ

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
