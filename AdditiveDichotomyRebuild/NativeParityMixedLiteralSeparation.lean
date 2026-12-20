import AdditiveDichotomyRebuild.NativeParityActualRankThree
import AdditiveDichotomyRebuild.NativeParitySimpleCoreTransfer
import AdditiveDichotomyRebuild.NativePauliEvenToUnaryWidth

/-! The mixed-form graph is impossible for the actual parity sectors,
using the two actual level actions. In the minus sector a natural
unitary core is allowed as well as an orthogonal core. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeBinaryGLCocycle NativeParityOrthogonalGraph Representation
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open QuadraticMap

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem literal_mixed_independent_paulis
    {k : ℕ} {ι κ Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] [Group Γ]
    (hk : 1 ≤ k)
    (s : System (Label (k+1)) ι) (t : System (Label (k+1)) κ)
    (u : Γ →* MatUnit ι) (v : Γ →* MatUnit κ)
    (hs : ∀ p, labelProjective s p ∈ sectorImage u)
    (ht : ∀ p, labelProjective t p ∈ sectorImage v)
    (hn₀ : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hn₁ : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
    {A B : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))}
    (hA : IsStdSpace true A (k+1)) (hB : IsStdSpace false B (k+1))
    (hO₀ : canonicalLabelQuotient s u hn₀ ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hO₁ : canonicalLabelQuotient t v hn₁ ≤ TauCeti.QuadraticMap.orthogonalGroup B)
    (hT₀ : ∀ x y : HyperbolicSpace (k+1), x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : canonicalLabelQuotient s u hn₀, g.val x = y)
    (hT₁ : ∀ x y : HyperbolicSpace (k+1), x ≠ 0 → y ≠ 0 → B x = B y →
      ∃ g : canonicalLabelQuotient t v hn₁, g.val x = y)
    (hc₀ : HasSimpleCore (canonicalLabelQuotient s u hn₀))
    (hc₁ : HasSimpleCore (canonicalLabelQuotient t v hn₁)) :
    Subgroup.prod (pauliImage s u hs) (pauliImage t v ht) ≤ jointProjectiveImage u v := by
  let _ := canonicalPauliNormal s u hn₀ hs
  let _ := canonicalPauliNormal t v hn₁ ht
  rcases independent_or_equivariant_graph s t u v hs ht
    (canonicalLabelProjection s u hn₀) (canonicalLabelProjection t v hn₁)
    (canonicalLabelProjection_realizes s u hn₀) (canonicalLabelProjection_realizes t v hn₁)
    (canonicalLabelProjection_surjective s u hn₀) (canonicalLabelProjection_surjective t v hn₁)
    (labelRepresentation_irreducible_of_rank_three hk hA hT₀)
    (labelRepresentation_irreducible_of_rank_three hk hB hT₁)
    (hasSimpleCore_actual_pauli_quotient s u hn₀ hs hc₀)
    (hasSimpleCore_actual_pauli_quotient t v hn₁ ht hc₁) with h | ⟨_,a,f,_,_,hf⟩
  · exact h
  · exact (NativeParityOrthogonalGraphMixed.no_mixed_equivariant_equiv_of_transitive
      hA hB hT₀ hT₁ hO₀ hO₁ f (labelLinear a) hf).elim

/-- A local finite moment-three model with the stated classical
alternatives fixes the joint independence on the literal sectors.
The form signs may encode orthogonal/symplectic ordinary actions. -/
theorem literal_mixed_independent_paulis_of_moments
    {k : ℕ} {ι κ Γ K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] [Group Γ] [Fintype Γ]
    [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (hk : 4 ≤ k) (hK : Fintype.card K = 4)
    (hr : (Odd (k+1) ∧ ¬ 3 ∣ k+1) ∨ ∃ a, 4 ≤ a ∧ k+1 = 2^a)
    (s : System (Label (k+1)) ι) (t : System (Label (k+1)) κ)
    (u : Γ →* MatUnit ι) (v : Γ →* MatUnit κ)
    (hs : ∀ p, labelProjective s p ∈ sectorImage u)
    (ht : ∀ p, labelProjective t p ∈ sectorImage v)
    (hn₀ : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hn₁ : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
    {A B : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))}
    (hA : IsStdSpace true A (k+1)) (hB : IsStdSpace false B (k+1))
    (hO₀ : canonicalLabelQuotient s u hn₀ ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hO₁ : canonicalLabelQuotient t v hn₁ ≤ TauCeti.QuadraticMap.orthogonalGroup B)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hV : ∀ g, FiniteFormExtension.IsUnitaryMatrix (v g : Mat κ))
    (hm₀ : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (hm₁ : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue v) = 3)
    (halt₀ : NativePauliRankThreeCore.RankThreeAlternatives K A (k+1)
      (canonicalLabelQuotient s u hn₀))
    (halt₁ : NativePauliRankThreeCore.RankThreeAlternatives K B (k+1)
      (canonicalLabelQuotient t v hn₁)) :
    Subgroup.prod (pauliImage s u hs) (pauliImage t v ht) ≤ jointProjectiveImage u v := by
  have hT₀ := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k) hA s u hn₀ hO₀ hU hm₀
  have hT₁ := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k) hB t v hn₁ hO₁ hV hm₁
  exact literal_mixed_independent_paulis (by omega) s t u v hs ht hn₀ hn₁ hA hB hO₀ hO₁ hT₀ hT₁
    (rank_three_hasSimpleCore_of_alternatives hK hk hr hA hO₀ hT₀ halt₀)
    (rank_three_hasSimpleCore_of_alternatives hK hk hr hB hO₁ hT₁ halt₁)

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
