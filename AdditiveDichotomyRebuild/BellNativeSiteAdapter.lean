import AdditiveDichotomyRebuild.BellPhysicalPauliSpaces
import AdditiveDichotomyRebuild.LocalAdjointRigidity
import AdditiveDichotomyRebuild.InvertibleUnarySolutions

/-!
# Native exclusions for the Bell site model

The hypotheses are the residual conditions on the original library.
The proof identifies the site maps and their generated real subspaces
directly, including the physical embedding and the conservation condition.
-/

namespace AdditiveDichotomyRebuild.BellNativeSiteAdapter

open GateSemantics hiding UnaryMatrix
open OneSitePauliAlgebra GlobalCommonDiagonal AxisLineNormalization
open OneAxisNormalizerMonomial CollectiveConservation
open BellPauliExcitation BellPhysicalPauliSpaces
open InvertibleUnarySolutions SingularUnarySolutions TensorMonomialReflection
open TensorFrameReflection
open scoped BigOperators
noncomputable section

theorem physicalSite_eq_siteOperator {n : ℕ} (i : Fin n) (P : UnaryMatrix) :
    physicalSite i P = siteOperator i P := by
  classical
  ext y x
  unfold physicalSite siteOperator PortTensorFactorization.tensorFactors
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  simp only [siteFactors, ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [if_neg (Finset.mem_erase.mp hj).1]

theorem physicalSiteLinear_eq_siteLinear {n : ℕ} (i : Fin n) :
    (physicalSiteLinear i).restrictScalars ℝ = siteLinear i := by
  apply LinearMap.ext
  intro P
  exact physicalSite_eq_siteOperator i P

theorem physicalSiteSpace_eq_siteSpace (L : Submodule ℝ UnaryMatrix) (n : ℕ) :
    physicalSiteSpace L n = siteSpace L n := by
  classical
  unfold physicalSiteSpace
  apply le_antisymm
  · apply iSup_le
    intro i
    rw [physicalSiteLinear_eq_siteLinear]
    rintro M ⟨P, hP, rfl⟩
    exact Submodule.subset_span ⟨i, P, hP, rfl⟩
  · apply Submodule.span_le.mpr
    rintro M ⟨i, P, hP, rfl⟩
    apply (le_iSup (fun j : Fin n => L.map ((physicalSiteLinear j).restrictScalars ℝ)) i)
    refine ⟨P, hP, ?_⟩
    exact physicalSite_eq_siteOperator i P

theorem physicalConjugation_eq_conjugationLinear {n : ℕ} (U : QubitMatrix n) :
    physicalConjugation U = conjugationLinear U := by
  ext X
  rfl

theorem physicalCollective_eq_collectiveOperator (P : UnaryMatrix) (n : ℕ) :
    physicalCollective P n = collectiveOperator P n := by
  unfold physicalCollective collectiveOperator
  exact Finset.sum_congr rfl (fun i _ => physicalSite_eq_siteOperator i P)

/-- Actual complex traceless conservation is eliminated using the original
NoUnaryConservation hypothesis, not an assumed complex-conservation oracle. -/
theorem physical_collective_zero_residual {G : GateLibrary}
    (hG : NoUnaryConservation G) (Z : UnaryMatrix) (ht : Matrix.trace Z = 0)
    (hc : ∀ g, G.matrix g * physicalCollective Z (G.arity g) =
      physicalCollective Z (G.arity g) * G.matrix g) : Z = 0 := by
  have hcon : LibraryCollectivelyConserves G Z := by
    intro g
    simpa only [physicalCollective_eq_collectiveOperator] using hc g
  have hencoded := (collectiveCommutes_encode_iff G Z).mpr hcon
  obtain ⟨c, he⟩ := collective_scalar_of_no_conservation hG hencoded
  have hcs : encodeUnaryMatrix (c • (1 : UnaryMatrix)) =
      c • (1 : ReplicaTensorEquations.LocalMatrix 1) := by
    change c • reindex bitsOneEquiv bitsOneEquiv (1 : UnaryMatrix) = _
    rw [reindex_one]
  have hsc : Z = c • (1 : UnaryMatrix) :=
    reindex_injective bitsOneEquiv bitsOneEquiv (he.trans hcs.symm)
  rw [hsc] at ht
  have h2 : (2 : ℂ) * c = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_succ, Matrix.smul_apply, Matrix.one_apply,
      two_mul] using ht
  have hc0 : c = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
  simpa only [hc0, zero_smul] using hsc

/-- The real local-space obstruction uses precisely not-M and not-P.
The physical subspace invariance is transported, not added as an axiom. -/
theorem physical_siteSpace_impossible_residual {G : GateLibrary}
    (hm : ¬ SatisfiesMonomialCondition G) (hp : ¬ SatisfiesProductCondition G)
    (L : Submodule ℝ UnaryMatrix) (hL : L ≠ ⊥)
    (hH : ∀ P ∈ L, P.conjTranspose = P) (ht : ∀ P ∈ L, Matrix.trace P = 0)
    (hn : ∀ g, (physicalSiteSpace L (G.arity g)).map
      (physicalConjugation (G.matrix g)) = physicalSiteSpace L (G.arity g)) : False := by
  have hn' : ∀ g, (siteSpace L (G.arity g)).map
      (conjugationLinear (G.matrix g)) = siteSpace L (G.arity g) := by
    intro g
    simpa only [physicalSiteSpace_eq_siteSpace, physicalConjugation_eq_conjugationLinear]
      using hn g
  exact (LocalAdjointRigidity.library_one_site_adjoint_rigidity G L hL hH ht hn').elim hm hp

end

end AdditiveDichotomyRebuild.BellNativeSiteAdapter
