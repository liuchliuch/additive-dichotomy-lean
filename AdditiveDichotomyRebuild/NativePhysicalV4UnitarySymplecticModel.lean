import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryPrimitivePeriod
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryActualCore
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic

/-! An even symplectic catalogue model on a nonabelian normal subgroup
supplies the module obstruction for the original V4 unitary block. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativePauliEvenToUnary
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliTwoBlockCoreInclusion NativePauliTwoBlockModuleBounds Representation
open NativePauliTransitiveCore CFSG.Blueprint CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial Module

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- A characteristic-two symplectic model of any nonabelian normal
subgroup has the exact product of symplectic rank and field degree forced
by the full binary action. Its center and binary degree bounds then follow. -/
theorem actual_transitive_even_symplectic_core_degrees {d a f : ℕ} (hd : 3 < d)
    (Q : Subgroup (HyperbolicLinear d))
    (hTrans : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ q : Q, q.val x = y)
    (N : Subgroup Q) [N.Normal] (hNA : ¬ IsMulCommutative N)
    (h : LieModel N .PSp a 2 f) :
    IsSimpleGroup N ∧ Subgroup.center N = ⊥ ∧ CoreDegreeBounds N (2*d) := by
  obtain ⟨-,hf,ha,-⟩ := h.admissible
  obtain ⟨-,K,hKfield,hKfin,hK,⟨e⟩⟩ := h.statedClassicalModel_of_ne_zero (by omega)
  let : Field K := hKfield
  let : Finite K := hKfin
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two hf hK
  let : Finite (HyperbolicSpace d) := Module.finite_of_finite (ZMod 2)
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  have hV : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  obtain ⟨q,hq,hqa⟩ := primitive_period_divides_normal_aut_of_transitive hd Q hTrans N hNA
  let ρ := Q.subtype.comp N.subtype
  have hρ : Function.Injective ρ := Q.subtype_injective.comp N.subtype_injective
  have hdim := even_symplectic_product_rank ha hf hK hd hq e hqa ρ hρ hV
  let E := e.trans (char_two_statedSp_equiv_proj a).symm
  have hlarge : 4 ≤ a*f := by omega
  refine ⟨E.isSimpleGroup_congr.mpr
    (NativeCFSGSymplecticModularDegrees.statedSp_isSimple hK hlarge),?_,?_⟩
  · rw [← Subgroup.map_center_eq E.symm, NativeCFSGSymplecticModularDegrees.statedSp_center_eq_bot,
      Subgroup.map_bot]
  · have hm : 2*d = 2*a*f := by rw [← hdim,mul_assoc]
    exact Eq.mpr (congrArg (CoreDegreeBounds N) hm)
      (coreDegreeBounds_of_mulEquiv E (symplectic_core_degrees hK hlarge))

/-- The actual unitary V4 block and paired system give the paper's
Clifford conclusion whenever an actual nonabelian normal subgroup of
the block label quotient has a characteristic-two symplectic model. -/
theorem library_clifford_of_v4_unitary_even_symplectic_model
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    {d : ℕ} (hd : 3 < d) (hk : Odd (d+1))
    (hWidth : ∀ g, G.arity g + 2 ≤ (d+1)+(d+1))
    [Fintype (widthGroup G (d+1))]
    {a b : Bit} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Module.Basis ι ℂ (jointSector ((d+1)+(d+1)) a b))
    (s : System (Label (2*d)) ι) (t : System (Label d) (parityLabels (d+1) 0)) :
    let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
    let v := jointWidthRepresentation G hG B
    ∀ (_ht : ∀ p, labelProjective t p ∈ sectorImage u)
      (hnt : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
      (_hs : ∀ p, labelProjective s p ∈ sectorImage v)
      (_hns : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)),
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (d+1) g).val) = 2 →
      ∀ (N : Subgroup (canonicalLabelQuotient t u hnt)) [N.Normal],
        (¬ IsMulCommutative N) → ∀ r f : ℕ, LieModel N .PSp r 2 f →
        SatisfiesCliffordCondition G := by
  dsimp only
  intro ht hnt hs hns hM N _ hNA r f h
  let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
  let Q := canonicalLabelQuotient t u hnt
  have hu : NativeMultiplicityMoments.matrixUnits (oddLogicalUnitary G hG (d+1)) = u :=
    oddLogicalUnitary_matrixUnits G hG (d+1)
  have hU (g : widthGroup G (d+1)) : FiniteFormExtension.IsUnitaryMatrix
      (u g : Mat (parityLabels (d+1) 0)) := by
    rw [← hu]
    exact (oddLogicalUnitary G hG (d+1) g).property
  have hM' : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 2 := by
    rw [← hu]
    exact hM
  have hI := canonicalLabel_irr_of_moment_two (by omega : 0 < d) t u hnt hU hM'
  have hTrans := canonical_nonzero_transitive_of_moment_two t u hnt hU hM'
  have hD := actual_transitive_even_symplectic_core_degrees hd Q hTrans N hNA h
  let : IsSimpleGroup N := hD.1
  let : Finite Q := Finite.of_surjective (canonicalLabelProjection t u hnt)
    (canonicalLabelProjection_surjective t u hnt)
  let : Finite N := Finite.of_injective N.subtype Subtype.val_injective
  exact library_clifford_of_actual_v4_normalCore G hG (by omega) hk hWidth B s t
    ht hnt hs hns hI N hD.2.1 hD.2.2

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
