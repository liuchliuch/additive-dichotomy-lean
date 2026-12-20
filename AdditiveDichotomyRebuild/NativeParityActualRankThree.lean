import AdditiveDichotomyRebuild.NativeParitySubdirectCanonical
import AdditiveDichotomyRebuild.NativeParitySubdirectSeparation
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEndpoints

/-! Rank-three consequences for the actual canonical Pauli action.
The moment supplies the level action, while the two classical alternatives
supply irreducibility and the simple normal core used in sector separation. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativePauliRankThreeCore NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace Representation NativeBinaryQuadraticLevels
open CFSG.ClassicalGroups.Orthogonal CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open QuadraticMap

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ}
variable {ε : Bool} {A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))}
variable {Q : Subgroup (HyperbolicLinear (k+1))}

private theorem hyperbolicSpace_finrank (d : ℕ) :
    Module.finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
  rw [Module.finrank_prod]
  simp [BinarySpace,two_mul]

theorem standard_quadratic_nondegenerate (hk : 1 ≤ k) (hA : IsStdSpace ε A (k+1)) :
    (polarBilin A).Nondegenerate := by
  cases ε
  · obtain ⟨e,he⟩ := hA
    exact (isometry_minus_facts (by omega) e he).2.2
  · obtain ⟨e,he⟩ := hA
    exact (isometry_plus_facts e he).2.2

theorem labelRepresentation_irreducible_of_rank_three (hk : 1 ≤ k)
    (hA : IsStdSpace ε A (k+1))
    (htrans : ∀ x y : HyperbolicSpace (k+1), x ≠ 0 → y ≠ 0 →
      A x = A y → ∃ g : Q, g.val x = y) :
    IsIrreducible (labelRepresentation Q) := by
  have hnd := standard_quadratic_nondegenerate hk hA
  have hPolar : PolarNondeg A := PolarNondeg.of_forall fun x hx =>
    hnd.1 x (fun y => by simpa only [polarBilin_apply_apply] using hx y)
  apply irreducible_of_level_transitive hPolar
    (by rw [hyperbolicSpace_finrank]; omega) (labelRepresentation Q)
  exact htrans

theorem rank_three_transitive_of_elementary (hk : 2 ≤ k)
    (hA : IsStdSpace ε A (k+1)) (hE : elementaryGroup A ≤ Q)
    (x y : HyperbolicSpace (k+1)) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : A x = A y) :
    ∃ g : Q, g.val x = y := by
  obtain ⟨g,hg,he⟩ := NativeParityOrthogonalGraphMixed.level_transitive hk hA hx hy hxy
  exact ⟨⟨g,hE hg⟩,he⟩

theorem rank_three_hasSimpleCore_of_elementary (hk : 2 ≤ k)
    (hA : IsStdSpace ε A (k+1)) (hE : elementaryGroup A ≤ Q)
    (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A) : HasSimpleCore Q := by
  obtain ⟨hN,_,hS,⟨x,y,hxy⟩,_,_,hSolv⟩ :=
    actual_orthogonal_core_endpoints hk hA hO hE (rank_three_transitive_of_elementary hk hA hE)
  exact ⟨_,hN,hS,fun hc => hxy ((isMulCommutative_iff.mp hc) x y),hSolv⟩

theorem rank_three_hasSimpleCore_of_alternatives {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] (hK : Fintype.card K = 4) (hk : 4 ≤ k)
    (hr : (Odd (k+1) ∧ ¬ 3 ∣ k+1) ∨ ∃ a, 4 ≤ a ∧ k+1 = 2^a)
    (hstd : IsStdSpace ε A (k+1)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (htrans : ∀ x y : HyperbolicSpace (k+1), x ≠ 0 → y ≠ 0 →
      A x = A y → ∃ g : Q, g.val x = y)
    (halt : RankThreeAlternatives K A (k+1) Q) : HasSimpleCore Q := by
  obtain ⟨S,hN,_,hS,⟨x,y,hxy⟩,_,_,hSolv⟩ :=
    simple_core_of_rank_three_alternatives hK hk hr hstd hO htrans halt
  exact ⟨S,hN,hS,fun hc => hxy ((isMulCommutative_iff.mp hc) x y),hSolv⟩

/-- The pure fourth-moment-three hypothesis gives transitivity of the
actual operator labels on each of the two quadratic levels. -/
theorem canonical_rank_three_transitive_of_moment_three
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (hk : 1 ≤ k) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (ha : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (x y : HyperbolicSpace (k+1)) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : A x = A y) :
    ∃ g : canonicalLabelQuotient s u hn, g.val x = y := by
  have hact (g : Γ) : RealizesAction s (u g) (linearLabelAut (canonicalLabelAction s u hn g)) := by
    have he : linearLabelAut (canonicalLabelAction s u hn g) =
        labelAut (canonicalLabelProjection s u hn g : HyperbolicLinear (k+1)) := by
      apply MulEquiv.ext
      intro p
      rfl
    rw [he]
    exact canonicalLabelProjection_realizes s u hn g
  obtain ⟨g,hg⟩ := moment_three_quadratic_level_transitive hk A hA s u
    (canonicalLabelAction s u hn) hact hU hm
    (fun g z => TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp
      (ha (canonicalLabelProjection s u hn g).property) z) hx hy hxy
  exact ⟨canonicalLabelProjection s u hn g,hg⟩

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
