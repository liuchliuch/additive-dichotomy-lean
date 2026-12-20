import AdditiveDichotomyRebuild.AxisLineNormalization
import AdditiveDichotomyRebuild.FullLocalNormalizerProduct

/-!
# Rigidity of one-site adjoint spaces

Suppose conjugation by each native gate preserves the sum of the copies
of a fixed nonzero real space of traceless Hermitian unary matrices.
In dimension one, a single unary frame makes every gate monomial. In
dimension at least two, Lie closure gives the full local space. Each gate
then acts by a permutation of sites and unary unitaries up to a scalar
phase, yielding `GateSemantics.SatisfiesProductCondition`.

The hypotheses concern the adjoint action at each native arity, including
arity zero. No finiteness assumption on the width groups is needed.
-/

namespace AdditiveDichotomyRebuild.LocalAdjointRigidity

open GateSemantics (GateLibrary SatisfiesMonomialCondition SatisfiesProductCondition)
open OneSitePauliAlgebra
open AxisLineNormalization OneAxisNormalizerMonomial
open FullLocalNormalizerProduct

noncomputable section

/-- The two dimensional alternatives exactly as stated in the source.
The input subspace is not replaced by a preselected normalized axis. -/
theorem library_one_site_adjoint_dimension_branches (G : GateLibrary)
    (L : Submodule ℝ UnaryMatrix)
    (hH : ∀ P ∈ L, Hermitian P) (ht : ∀ P ∈ L, Matrix.trace P = 0)
    (hn : ∀ g, (siteSpace L (G.arity g)).map (conjugationLinear (G.matrix g)) =
      siteSpace L (G.arity g)) :
    (Module.finrank ℝ L = 1 → SatisfiesMonomialCondition G) ∧
      (2 ≤ Module.finrank ℝ L → SatisfiesProductCondition G) := by
  constructor
  · intro hd
    exact library_one_dimensional_adjoint_spaces_monomial G L hd hH ht hn
  · intro hd
    exact library_high_dimensional_adjoint_spaces_product G L hd hH ht hn

/-- Source `tensor:one-site-rigidity` for a nonzero actual real subspace.
No physical permutation, tensor factorization, or product-state conclusion
appears among the premises. The zero native-width case is included. -/
theorem library_one_site_adjoint_rigidity (G : GateLibrary)
    (L : Submodule ℝ UnaryMatrix) (hL : L ≠ ⊥)
    (hH : ∀ P ∈ L, Hermitian P) (ht : ∀ P ∈ L, Matrix.trace P = 0)
    (hn : ∀ g, (siteSpace L (G.arity g)).map (conjugationLinear (G.matrix g)) =
      siteSpace L (G.arity g)) :
    SatisfiesMonomialCondition G ∨ SatisfiesProductCondition G := by
  have hpos : 0 < Module.finrank ℝ L := by
    obtain ⟨P, hP, hPn⟩ := (Submodule.ne_bot_iff L).mp hL
    apply (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := L)).mpr
    refine ⟨⟨P, hP⟩, ?_⟩
    intro hz
    exact hPn (congrArg Subtype.val hz)
  obtain ⟨hmono, hprod⟩ := library_one_site_adjoint_dimension_branches G L hH ht hn
  by_cases hd : Module.finrank ℝ L = 1
  · exact Or.inl (hmono hd)
  · exact Or.inr (hprod (by omega))

end

end AdditiveDichotomyRebuild.LocalAdjointRigidity
