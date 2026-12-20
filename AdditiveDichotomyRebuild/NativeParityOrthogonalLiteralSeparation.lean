import AdditiveDichotomyRebuild.NativeParityActualRankThree
import AdditiveDichotomyRebuild.NativeParitySectorReindex
import AdditiveDichotomyRebuild.NativeParitySimpleCoreTransfer
import AdditiveDichotomyRebuild.NativeParitySplitOrthogonalCoordinates

/-! Equal-sign original parity sectors have independent Pauli images
once their actual quotient actions contain the split orthogonal cores. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace NativeExtraspecialPauliFrameBilinear
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySymplecticRefinements
open NativeParitySplitOrthogonalCoordinates
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open QuadraticMap Function Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance {d : ℕ} : Fact (∀ p : Label d, p*p=1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

private theorem split_orthogonal_hasSimpleCore {k : ℕ} (hk : 2 ≤ k)
    {Q : Subgroup (HyperbolicLinear (k+1))}
    (hE : hyperbolicOmega (k+1) ≤ Q) (hO : Q ≤ hyperbolicOrthogonal (k+1)) :
    HasSimpleCore Q := by
  rw [hyperbolicOmega_eq_elementaryGroup] at hE
  rw [hyperbolicOrthogonal_eq_orthogonalGroup] at hO
  exact rank_three_hasSimpleCore_of_elementary hk (hyperbolicForm_isStdSpace (k+1)) hE hO

private theorem split_orthogonal_label_irreducible {k : ℕ} (hk : 2 ≤ k)
    {Q : Subgroup (HyperbolicLinear (k+1))}
    (hE : hyperbolicOmega (k+1) ≤ Q) :
    IsIrreducible (labelRepresentation Q) := by
  rw [hyperbolicOmega_eq_elementaryGroup] at hE
  let hstd := hyperbolicForm_isStdSpace (k+1)
  exact labelRepresentation_irreducible_of_rank_three (by omega) hstd
    (rank_three_transitive_of_elementary hk hstd hE)

section Transport
variable {k : ℕ} {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]
variable (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
variable (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))

private def splitLabelProjection (e : HyperbolicLinear (k+1)) :
    Γ →* (canonicalLabelQuotient s u hn).map (conjAut e).toMonoidHom :=
  ((conjAut e).subgroupMap (canonicalLabelQuotient s u hn)).toMonoidHom.comp
    (canonicalLabelProjection s u hn)

private theorem splitLabelProjection_surjective (e : HyperbolicLinear (k+1)) :
    Surjective (splitLabelProjection s u hn e) :=
  ((conjAut e).subgroupMap (canonicalLabelQuotient s u hn)).surjective.comp
    (canonicalLabelProjection_surjective s u hn)

private theorem splitLabelProjection_realizes (e : HyperbolicLinear (k+1)) (g : Γ) :
    RealizesAction (reindexPauliSystem s (labelAut e.symm)) (u g)
      (labelAut (splitLabelProjection s u hn e g : HyperbolicLinear (k+1))) :=
  reindexPauliSystem_realizesAction_of_coordinates s e (canonicalLabelProjection_realizes s u hn g)

end Transport

/-- Independent image of the two actual orthogonal sectors, with any
standard plus refinement of each actual commutator pairing. -/
theorem literal_orthogonal_independent_paulis
    {k : ℕ} {ι κ Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] [Group Γ]
    (hk : 3 ≤ k)
    (s : System (Label (k+1)) ι) (t : System (Label (k+1)) κ)
    (u : Γ →* MatUnit ι) (v : Γ →* MatUnit κ)
    (hs : ∀ p, labelProjective s p ∈ sectorImage u)
    (ht : ∀ p, labelProjective t p ∈ sectorImage v)
    (hn₀ : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hn₁ : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
    {A B : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))}
    (hA : IsStdSpace true A (k+1)) (hB : IsStdSpace true B (k+1))
    (hO₀ : canonicalLabelQuotient s u hn₀ ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hO₁ : canonicalLabelQuotient t v hn₁ ≤ TauCeti.QuadraticMap.orthogonalGroup B)
    (hE₀ : elementaryGroup A ≤ canonicalLabelQuotient s u hn₀)
    (hE₁ : elementaryGroup B ≤ canonicalLabelQuotient t v hn₁)
    (hp₀ : ∀ p q : Label (k+1), binaryValue s p q = polar A p.toAdd q.toAdd)
    (hp₁ : ∀ p q : Label (k+1), binaryValue t p q = polar B p.toAdd q.toAdd)
    (a : ι ≃ Bits (k+1)) (b : κ ≃ Bits (k+1))
    (hirr : IsIrreducible (offDiagonal (reindexSectorAction u a) (reindexSectorAction v b))) :
    Subgroup.prod (pauliImage s u hs) (pauliImage t v ht) ≤ jointProjectiveImage u v := by
  obtain ⟨e₀,he₀,heE₀,heO₀⟩ := exists_plus_hyperbolic_coordinates hA
  obtain ⟨e₁,he₁,heE₁,heO₁⟩ := exists_plus_hyperbolic_coordinates hB
  let s₀ := reindexPauliSystem s (labelAut e₀.symm)
  let t₀ := reindexPauliSystem t (labelAut e₁.symm)
  let hs₀ : ∀ p, labelProjective s₀ p ∈ sectorImage u := fun p => hs (labelAut e₀.symm p)
  let ht₀ : ∀ p, labelProjective t₀ p ∈ sectorImage v := fun p => ht (labelAut e₁.symm p)
  let s' := reindexSectorSystem s₀ a
  let t' := reindexSectorSystem t₀ b
  let u' := reindexSectorAction u a
  let v' := reindexSectorAction v b
  let hs' := reindexSectorPauli_mem s₀ u a hs₀
  let ht' := reindexSectorPauli_mem t₀ v b ht₀
  let q := splitLabelProjection s u hn₀ e₀
  let r := splitLabelProjection t v hn₁ e₁
  have hq := splitLabelProjection_surjective s u hn₀ e₀
  have hr := splitLabelProjection_surjective t v hn₁ e₁
  have hu' (g : Γ) : RealizesAction s' (u' g) (labelAut (q g : HyperbolicLinear (k+1))) :=
    reindexSectorSystem_realizes s₀ a (u g) _ (splitLabelProjection_realizes s u hn₀ e₀ g)
  have hv' (g : Γ) : RealizesAction t' (v' g) (labelAut (r g : HyperbolicLinear (k+1))) :=
    reindexSectorSystem_realizes t₀ b (v g) _ (splitLabelProjection_realizes t v hn₁ e₁ g)
  have hE₀' := heE₀ ▸ Subgroup.map_mono (f := (conjAut e₀).toMonoidHom) hE₀
  have hE₁' := heE₁ ▸ Subgroup.map_mono (f := (conjAut e₁).toMonoidHom) hE₁
  have hO₀' := heO₀ ▸ Subgroup.map_mono (f := (conjAut e₀).toMonoidHom) hO₀
  have hO₁' := heO₁ ▸ Subgroup.map_mono (f := (conjAut e₁).toMonoidHom) hO₁
  let _ := pauliImage_normal s' u' hs' q hu'
  let _ := pauliImage_normal t' v' ht' r hv'
  obtain ⟨Eq₀,_⟩ := exists_pauli_quotient_equiv s' u' hs' q hu' hq
  obtain ⟨Eq₁,_⟩ := exists_pauli_quotient_equiv t' v' ht' r hv' hr
  have hL₀ := split_orthogonal_hasSimpleCore (by omega) hE₀' hO₀'
  have hL₁ := split_orthogonal_hasSimpleCore (by omega) hE₁' hO₁'
  have hi₀ := split_orthogonal_label_irreducible (by omega) hE₀'
  have hi₁ := split_orthogonal_label_irreducible (by omega) hE₁'
  have hPolar₀ : ∀ p q : Label (k+1), binaryValue s' p q = polar (hyperbolicForm (k+1)) p.toAdd q.toAdd :=
    binaryValue_reindexPauliSystem_of_coordinates s e₀ he₀ hp₀
  have hPolar₁ : ∀ p q : Label (k+1), binaryValue t' p q = polar (hyperbolicForm (k+1)) p.toAdd q.toAdd :=
    binaryValue_reindexPauliSystem_of_coordinates t e₁ he₁ hp₁
  have hstd := hyperbolicForm_isStdSpace (k+1)
  have hSep := orthogonal_independent_paulis s' t' u' v' hs' ht' q r hu' hv' hk hq hr hi₀ hi₁
    (hL₀.of_equiv Eq₀.symm) (hL₁.of_equiv Eq₁.symm) hstd hstd
    (hyperbolicOmega_eq_elementaryGroup (k+1) ▸ hE₀')
    (hyperbolicOmega_eq_elementaryGroup (k+1) ▸ hE₁')
    (hyperbolicOrthogonal_eq_orthogonalGroup (k+1) ▸ hO₀')
    (hyperbolicOrthogonal_eq_orthogonalGroup (k+1) ▸ hO₁')
    hPolar₀ hPolar₁ hE₀' hO₀' hirr
  have h := independent_of_reindexed_sectorPaulis s₀ t₀ u v hs₀ ht₀ a b hSep
  have h₀ := pauliImage_reindexPauliSystem_eq s u hs (labelAut e₀.symm)
  have h₁ := pauliImage_reindexPauliSystem_eq t v ht (labelAut e₁.symm)
  rwa [h₀,h₁] at h

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
