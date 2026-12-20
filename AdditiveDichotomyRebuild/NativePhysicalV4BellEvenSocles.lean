import AdditiveDichotomyRebuild.NativePhysicalV4OrthogonalActualCore
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreLowerOmega
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicSUAutomatic

/-! The two even-characteristic socle models feed the actual V4
symmetric block criterion at the original two physical widths. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativePauliEvenToUnary
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect NativePauliRankThreeCore
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.Blueprint CFSG.Assembly.LowTwoRank

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The paired Bell branch reduces to recognition of an even orthogonal
or unitary socle on the actual binary label quotient. -/
theorem library_clifford_of_v4_bell_even_socle
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (hK : Fintype.card K = 4)
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    {k e : ℕ} (hd : 16 ≤ k+1) (hPow : k+1 = 2^(e+1)) (hk : Odd (k+1+1))
    (hWidth : ∀ g, G.arity g + 2 ≤ (k+1+1)+(k+1+1))
    [Fintype (widthGroup G (k+1+1))]
    {a b : Bit} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Module.Basis ι ℂ (jointSector ((k+1+1)+(k+1+1)) a b))
    (s : System (Label (2*(k+1))) ι) (t : System (Label (k+1)) (parityLabels (k+1+1) 0)) :
    let u := parityWidthRepresentation G (k+1+1) 0 (widthGroup_preserves_evenParity G hG (k+1+1))
    let v := jointWidthRepresentation G hG B
    ∀ (_ht : ∀ p, labelProjective t p ∈ sectorImage u)
      (hnt : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
      (_hs : ∀ p, labelProjective s p ∈ sectorImage v)
      (_hns : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
      (F : SourceFormNormalization.SourceData (widthGroup G (k+1+1)) (parityLabels (k+1+1) 0)),
      F.representation = u → FiniteMoment.IsSymmetricForm F.form →
      FiniteMoment.IsNondegenerateForm F.form →
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (k+1+1) g).val) = 3 →
      let Q := canonicalLabelQuotient t u hnt
      ((∃ (N : Subgroup Q) (_ : N.Normal) (n f : ℕ), LieModel N .PSU n 2 f) ∨
        (∃ (N : Subgroup Q) (hN : N.Normal) (_ : IsSimpleGroup N) (n f : ℕ) (split : Bool),
          (¬ IsMulCommutative N) ∧ Function.Injective (@MulAut.conjNormal Q _ N hN) ∧
          LieModel N (if split then .POmegaPlus else .POmegaMinus) n 2 f)) →
      SatisfiesCliffordCondition G := by
  intro u v ht hnt hs hns F hF hSym hnd hM Q hModel
  have hPow' : ∃ p : ℕ, k+1 = 2^p := ⟨e+1,hPow⟩
  apply library_clifford_of_v4_orthogonal_rank_three_alternatives hK G hG hd hPow' hk
    hWidth B s t ht hnt hs hns F hF hSym hnd hM
  intro A hA hO hT
  rcases hModel with ⟨N,hN,n,f,hModel⟩ | ⟨N,hN,hSimple,n,f,split,hNA,hFaith,hModel⟩
  · let : N.Normal := hN
    exact dyadic_rank_three_alternatives_of_even_psu_actual hK hd hPow' A hA Q hO hT N hModel
  · let : N.Normal := hN
    let : IsSimpleGroup N := hSimple
    have hu : NativeMultiplicityMoments.matrixUnits (oddLogicalUnitary G hG (k+1+1)) = u :=
      oddLogicalUnitary_matrixUnits G hG (k+1+1)
    have hU (g : widthGroup G (k+1+1)) : FiniteFormExtension.IsUnitaryMatrix
        (u g : Mat (parityLabels (k+1+1) 0)) := by
      rw [← hu]
      exact (oddLogicalUnitary G hG (k+1+1) g).property
    have hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3 := by
      rw [← hu]
      exact hM
    obtain ⟨_,_,_,_,hAlt⟩ := canonical_rank_three_dyadic_orthogonal_full_rank_alternatives
      (by omega) hd hPow A hA t u hnt hO hU hm N hNA hFaith hModel
    exact hAlt K

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
