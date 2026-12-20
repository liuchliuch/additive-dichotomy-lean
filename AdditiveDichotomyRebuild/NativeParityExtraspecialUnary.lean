import AdditiveDichotomyRebuild.NativeParityExtraspecialBlockAlignment
import AdditiveDichotomyRebuild.NativeParityBlockToUnary

/-! Extraspecial groups in the original ambient projective width image
give all its physical single-wire (Z) rays. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeParitySymplecticRefinements
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear CFSG.FeitThompson QuadraticMap

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- An actual subgroup of the projective sector, with the block-parity
ray as the generator of its extraspecial center. -/
structure ExtraspecialBlockWitness {n r : ℕ} {e : Bit}
    (L : Subgroup (ProjectiveMatrixGroup (parityLabels n e))) (S : Finset (Fin n)) where
  group : Subgroup L
  extraspecial : IsExtraspecial 2 group
  card : Nat.card group = 2^(2*r+1)
  centralInvolution : group
  generatesCenter : Subgroup.zpowers centralInvolution = Subgroup.center group
  order : orderOf centralInvolution = 2
  center_ray : (centralInvolution.val.val : ProjectiveMatrixGroup (parityLabels n e)) =
    project (sectorBlockZUnit e S)

local instance {d : ℕ} : Fact (∀ p : Label d, p*p=1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd
    (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

/-- The symplectic degree obstruction and bounded physical generation
recover every unary (Z) ray on the original width group. -/
theorem unary_mem_of_extraspecial_block_witnesses
    (G : GateLibrary) {d k r : ℕ} {e : Bit}
    (s : System (Label d) (parityLabels (d+1) e))
    (hParity : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (hA : representedPauli s ≤ parityProjectiveWidthGroup G (d+1) e hParity)
    (hC : ((representedPauli s).subgroupOf (parityProjectiveWidthGroup G (d+1) e hParity)).Characteristic)
    (hirr : LabelIrreducible s (parityProjectiveWidthGroup G (d+1) e hParity) hA hC)
    (hlarge : 3 < d+1) (harity : ∀ a : Fin G.size, G.arity a + 1 < d+1)
    (hk : 0 < k) (hproper : k < d+1) (hr : 0 < r) (hsmall : 2*d < r+3)
    (hblock : ∀ S : Finset (Fin (d+1)), S.card = k →
      ExtraspecialBlockWitness (r := r) (parityProjectiveWidthGroup G (d+1) e hParity) S)
    (i : Fin (d+1)) : project (sectorZUnit e i) ∈ representedPauli s := by
  apply unary_mem_of_block_parities G s hParity hA hC hirr hlarge harity hk hproper _ i
  intro S hS
  let u := parityWidthRepresentation G (d+1) e hParity
  have hn (g : widthGroup G (d+1)) : project (u g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _) :=
    normalizer_le_of_characteristic hA hC
      ((sectorImage u).le_normalizer (show project (u g) ∈ sectorImage u from ⟨g,rfl⟩))
  have h (p : Label d) : labelProjective s p ∈ sectorImage u := hA ⟨p,rfl⟩
  let w := hblock S hS
  have hc := extraspecial_center_mem_canonicalPaulis s u hn h w.extraspecial hr
    w.card w.generatesCenter w.order w.group.subtype hsmall
  obtain ⟨p,hp⟩ := hc
  exact ⟨p, (congrArg Subtype.val hp).trans w.center_ray⟩

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
