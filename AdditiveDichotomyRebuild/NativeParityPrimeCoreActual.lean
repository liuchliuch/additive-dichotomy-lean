import AdditiveDichotomyRebuild.NativeParityCrossSectorMoments
import AdditiveDichotomyRebuild.NativeParityLabelIrreducibility
import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimeCandidates

/-! Interpret the prime-rank alternatives for the ordinary sector image
on the literal canonical quotient of the original tower. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeParityOrthogonalGraph
open NativeBinaryGLCocycle NativeParitySubdirect NativeParityPrimeCore NativePauliTransitiveCore
open NativePauliNormalizerTrace NativeParitySymplecticRefinements QuadraticMap
open CFSG.LocalAnalysis.ComponentInitial CFSG.Assembly.LowTwoRank
open scoped MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {d : ℕ} {e : Bit}

local instance literalPrimeCoreBinaryLabel : Fact (∀ p : Label d, p * p = 1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd
    (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

/-- The original sector's ordinary image contains every literal
physical wire permutation. -/
theorem parityWirePermutation_mem_sectorUnitary_range (G : GateLibrary)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (σ : Equiv.Perm (Fin (d+1))) :
    parityWirePermutation e σ ∈ (paritySectorUnitary G (d+1) e hP).range := by
  refine ⟨⟨physicalPermutationHom (d+1) σ,physicalPermutation_mem_widthGroup G σ⟩,?_⟩
  exact Subtype.ext (parityWirePermutation_val e σ).symm

theorem paritySectorUnitary_toUnits (G : GateLibrary)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (g : widthGroup G (d+1)) :
    Unitary.toUnits (paritySectorUnitary G (d+1) e hP g) =
      parityWidthRepresentation G (d+1) e hP g := Units.ext rfl

/-- The actual ordinary image inherits the normalizer action from
the original width group. -/
theorem paritySectorUnitary_range_normalizes
    (G : GateLibrary)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (g : (paritySectorUnitary G (d+1) e hP).range) :
    project (Unitary.toUnits g.val) ∈ Subgroup.normalizer ((labelProjective s).range : Set _) := by
  obtain ⟨_,x,rfl⟩ := g
  rw [paritySectorUnitary_toUnits]
  exact hn x

/-- Passing to the ordinary image retains the actual sector fourth moment. -/
theorem paritySectorUnitary_range_fourthMoment
    (G : GateLibrary) [Fintype (widthGroup G (d+1))]
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1))) :
    let σ := paritySectorUnitary G (d+1) e hP
    let _ : Fintype σ.range := Fintype.ofSurjective σ.rangeRestrict σ.rangeRestrict_surjective
    FiniteMoment.fourthMoment (fun g : σ.range => g.val.val) =
      FiniteMoment.fourthMoment (fun g => (σ g).val) := by
  let σ := paritySectorUnitary G (d+1) e hP
  let _ : Fintype σ.range := Fintype.ofSurjective σ.rangeRestrict σ.rangeRestrict_surjective
  exact (FiniteMoment.fourthMoment_surjective_hom σ.rangeRestrict
    σ.rangeRestrict_surjective (fun g : σ.range => g.val.val)).symm

/-- Full symplectic recognition of the ordinary sector range gives full
recognition of the canonical quotient on the original physical labels. -/
theorem canonical_labelQuotient_eq_symplectic_of_ordinary_range
    (G : GateLibrary)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hpair : ∀ x y : HyperbolicSpace d,
      binaryValue s (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) =
        polar (hyperbolicForm d) x y)
    (hN : ∀ g : (paritySectorUnitary G (d+1) e hP).range,
      project (Unitary.toUnits g.val) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hfull : (linearPauliAction s (paritySectorUnitary G (d+1) e hP).range hN).range =
      bilinIsometryGroup (form s)) :
    canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn =
      hyperbolicSymplectic d := by
  let u := parityWidthRepresentation G (d+1) e hP
  let σ := paritySectorUnitary G (d+1) e hP
  apply le_antisymm
  · refine canonicalLabelAction_symplectic s u hn (fun x y => ?_)
    rw [← hpair,sign_binaryValue]
  intro t ht
  let f := naturalLabelEquiv d
  let v : Additive (Label d) ≃ₗ[ZMod 2] Additive (Label d) := f.trans (t.trans f.symm)
  let v' := LinearMap.GeneralLinearGroup.ofLinearEquiv v
  have hV : v' ∈ bilinIsometryGroup (form s) := by
    rw [mem_bilinIsometryGroup]
    intro x y
    change binaryValue s (Multiplicative.ofAdd (t (f x))) (Multiplicative.ofAdd (t (f y))) =
      binaryValue s (Multiplicative.ofAdd (f x)) (Multiplicative.ofAdd (f y))
    simp only [hpair]
    exact ht (f x) (f y)
  rw [← hfull] at hV
  obtain ⟨g,hg⟩ := hV
  obtain ⟨x,rfl⟩ := σ.rangeRestrict_surjective g
  refine ⟨x,LinearEquiv.ext fun z => ?_⟩
  have h := congrArg (fun T : LinearMap.GeneralLinearGroup (ZMod 2) (Additive (Label d)) =>
    f ((T : Module.End (ZMod 2) (Additive (Label d))) (f.symm z))) hg
  have hu : Unitary.toUnits (σ.rangeRestrict x).val = u x :=
    paritySectorUnitary_toUnits G hP x
  have hA : pauliAction s (paritySectorUnitary G (d+1) e hP).range hN (σ.rangeRestrict x) = labelAut (canonicalLabelAction s u hn x) := by
    have hx : RealizesAction s (Unitary.toUnits (σ.rangeRestrict x).val)
        (pauliAction s (paritySectorUnitary G (d+1) e hP).range hN (σ.rangeRestrict x)) := by
      rw [pauliAction_apply]
      exact labelActionOfNormalizer_realizes s _ _
    have hy : RealizesAction s (u x) (pauliAction s (paritySectorUnitary G (d+1) e hP).range hN (σ.rangeRestrict x)) := hu ▸ hx
    apply MulEquiv.ext
    intro p
    apply projective_representatives_injective s
    exact (hy p).symm.trans (canonicalLabelProjection_realizes s u hn x p)
  simp only [linearPauliAction,MonoidHom.comp_apply,labelLinearAction_apply,hA] at h
  change canonicalLabelAction s u hn x (f (f.symm z)) =
    f (f.symm (t (f (f.symm z)))) at h
  simpa only [LinearEquiv.apply_symm_apply] using h

/-- The actual canonical symplectic quotient is full if the faithful
ordinary sector image affords the prime-rank alternatives. -/
theorem canonical_labelQuotient_eq_symplectic_of_prime_candidates
    (G : GateLibrary) [Fintype (widthGroup G (d+1))] (hd : d.Prime) (hd' : 3 < d)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hpair : ∀ x y : HyperbolicSpace d,
      binaryValue s (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) =
        polar (hyperbolicForm d) x y)
    (hm : FiniteMoment.fourthMoment (fun g => (paritySectorUnitary G (d+1) e hP g).val) = 2) :
    let σ := paritySectorUnitary G (d+1) e hP
    let L := σ.range
    let hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
        Subgroup.normalizer ((labelProjective s).range : Set _) := by
      rintro ⟨_,x,rfl⟩
      change project (Unitary.toUnits (paritySectorUnitary G (d+1) e hP x)) ∈ _
      rw [paritySectorUnitary_toUnits]
      exact hn x
    let Q := (linearPauliAction s L hN).range
    ((∃ S : Subgroup Q, Nonempty (S ≃* StatedSp d (ZMod 2))) ∨
      (∃ S : Subgroup Q, S.Normal ∧ S.index ∣ d ∧ Nonempty (S ≃* PSL(2,GaloisField 2 d))) ∨
      3 ∣ d) →
      canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn =
        hyperbolicSymplectic d := by
  dsimp only
  intro hcases
  let σ := paritySectorUnitary G (d+1) e hP
  let L := σ.range
  let hN := paritySectorUnitary_range_normalizes G hP s hn
  let _ : Fintype L := Fintype.ofSurjective σ.rangeRestrict σ.rangeRestrict_surjective
  have hm' := (paritySectorUnitary_range_fourthMoment (e := e) G hP).trans hm
  have hfull := actualPauli_eq_full_of_prime_candidates s L hN
    (parityWirePermutation_mem_sectorUnitary_range G hP) hd hd' hm' hcases
  exact canonical_labelQuotient_eq_symplectic_of_ordinary_range G hP s hn hpair hN hfull

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
