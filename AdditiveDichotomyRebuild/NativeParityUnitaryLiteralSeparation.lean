import AdditiveDichotomyRebuild.NativeParitySectorReindex
import AdditiveDichotomyRebuild.NativeParitySimpleCoreTransfer
import AdditiveDichotomyRebuild.NativeParityFullSymplecticCore

/-! The full symplectic recognition of the two original quotient actions
gives independent actual Pauli images of the even and odd sectors. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace NativeParityOrthogonalGraph NativeParitySymplecticRefinements
open NativeBinaryGLCocycle Function Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem literal_unitary_independent_paulis {k : ℕ} {Γ : Type*} [Group Γ]
    (hk : 3 ≤ k)
    (s : System (Label (k+1)) (parityLabels ((k+1)+1) 0))
    (t : System (Label (k+1)) (parityLabels ((k+1)+1) 1))
    (u : Γ →* MatUnit (parityLabels ((k+1)+1) 0))
    (v : Γ →* MatUnit (parityLabels ((k+1)+1) 1))
    (hs : ∀ p, labelProjective s p ∈ sectorImage u)
    (ht : ∀ p, labelProjective t p ∈ sectorImage v)
    (hn₀ : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hn₁ : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
    (hfull₀ : canonicalLabelQuotient s u hn₀ = hyperbolicSymplectic (k+1))
    (hfull₁ : canonicalLabelQuotient t v hn₁ = hyperbolicSymplectic (k+1))
    (hirr : IsIrreducible (offDiagonal
      (reindexSectorAction u (parityLabelsEquivBits (k+1) 0))
      (reindexSectorAction v (parityLabelsEquivBits (k+1) 1)))) :
    Subgroup.prod (pauliImage s u hs) (pauliImage t v ht) ≤ jointProjectiveImage u v := by
  let a := parityLabelsEquivBits (k+1) 0
  let b := parityLabelsEquivBits (k+1) 1
  let s' := reindexSectorSystem s a
  let t' := reindexSectorSystem t b
  let u' := reindexSectorAction u a
  let v' := reindexSectorAction v b
  let hs' := reindexSectorPauli_mem s u a hs
  let ht' := reindexSectorPauli_mem t v b ht
  let q := canonicalLabelProjection s u hn₀
  let r := canonicalLabelProjection t v hn₁
  have hq : Surjective q := canonicalLabelProjection_surjective s u hn₀
  have hr : Surjective r := canonicalLabelProjection_surjective t v hn₁
  have hqu (g : Γ) : RealizesAction s' (u' g) (labelAut (q g : HyperbolicLinear (k+1))) :=
    reindexSectorSystem_realizes s a (u g) _
      (canonicalLabelProjection_realizes s u hn₀ g)
  have hrv (g : Γ) : RealizesAction t' (v' g) (labelAut (r g : HyperbolicLinear (k+1))) :=
    reindexSectorSystem_realizes t b (v g) _
      (canonicalLabelProjection_realizes t v hn₁ g)
  let _ := pauliImage_normal s' u' hs' q hqu
  let _ := pauliImage_normal t' v' ht' r hrv
  obtain ⟨E₀,_⟩ := exists_pauli_quotient_equiv s' u' hs' q hqu hq
  obtain ⟨E₁,_⟩ := exists_pauli_quotient_equiv t' v' ht' r hrv hr
  have hS := fullSymplectic_hasSimpleCore (k+1) (by omega)
  have hc₀ : HasSimpleCore (sectorImage u' ⧸ pauliImage s' u' hs') :=
    (hfull₀.symm ▸ hS : HasSimpleCore (canonicalLabelQuotient s u hn₀)).of_equiv E₀.symm
  have hc₁ : HasSimpleCore (sectorImage v' ⧸ pauliImage t' v' ht') :=
    (hfull₁.symm ▸ hS : HasSimpleCore (canonicalLabelQuotient t v hn₁)).of_equiv E₁.symm
  have hi := labelRepresentation_fullSymplectic_irreducible (k+1) (by omega)
  have hSep := unitary_independent_paulis s' t' u' v' hs' ht' q r hqu hrv hk hq hr
    (hfull₀.symm ▸ hi) (hfull₁.symm ▸ hi) hc₀ hc₁ hfull₀ hirr
  exact independent_of_reindexed_sectorPaulis s t u v hs ht a b hSep

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
