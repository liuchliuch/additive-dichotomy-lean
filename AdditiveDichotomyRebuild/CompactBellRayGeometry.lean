import AdditiveDichotomyRebuild.QubitLegFlattenings
import Mathlib

/-!
# Compact actual Bell parameters and finite locally scalar ray images

Independent topology and finite matrix algebra for the last finiteness
step of `tensor:singular-cover`. The Bell parameter space uses two actual
unitary 2 by 2 matrices and the literal 4 by 4 crosspoint, not assumed
compactness of a classified or projective solution set.
-/

namespace AdditiveDichotomyRebuild.CompactBellRayGeometry

open QubitLegFlattenings
open scoped BigOperators Topology Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

abbrev UnaryMatrix := Matrix Bit Bit ℂ

/-- The set of unary matrices satisfying the two unitary identities. -/
def unitarySet : Set UnaryMatrix := {U | U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1}

theorem isClosed_unitarySet : IsClosed unitarySet := by
  have hl : Continuous (fun U : UnaryMatrix => U.conjTranspose * U) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  have hr : Continuous (fun U : UnaryMatrix => U * U.conjTranspose) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  change IsClosed ({U : UnaryMatrix | U.conjTranspose * U = 1} ∩
    {U : UnaryMatrix | U * U.conjTranspose = 1})
  exact (isClosed_eq hl continuous_const).inter (isClosed_eq hr continuous_const)

theorem unitary_column_norm_sq {U : UnaryMatrix} (hU : U ∈ unitarySet) (j : Bit) :
    ∑ i : Bit, ‖U i j‖ ^ 2 = 1 := by
  have he := congrArg (fun M : UnaryMatrix => (M j j).re) hU.1
  simp only [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Complex.mul_re] using he

theorem unitary_entry_norm_le_one {U : UnaryMatrix} (hU : U ∈ unitarySet) (i j : Bit) :
    ‖U i j‖ ≤ 1 := by
  have hb : ‖U i j‖ ^ 2 ≤ ∑ k : Bit, ‖U k j‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖U k j‖) (Finset.mem_univ i)
  rw [unitary_column_norm_sq hU] at hb
  nlinarith [norm_nonneg (U i j)]

theorem isCompact_unitarySet : IsCompact unitarySet := by
  have hbox : IsCompact {U : UnaryMatrix | ∀ i j, U i j ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite (fun _ : Bit =>
      isCompact_pi_infinite (fun _ : Bit => isCompact_closedBall (0 : ℂ) 1))
  apply hbox.of_isClosed_subset isClosed_unitarySet
  intro U hU i j
  simpa only [Metric.mem_closedBall, dist_zero_right] using unitary_entry_norm_le_one hU i j

theorem continuous_bellCross : Continuous (fun p : UnaryMatrix × UnaryMatrix => bellCross p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [bellCross]
  fun_prop

/-- S is a closed matrix locus, eventually instantiated by the original
native polynomial equations. No projective classification is built in. -/
def bellParameters (S : Set PairMatrix) : Set (UnaryMatrix × UnaryMatrix) :=
  {p | p.1 ∈ unitarySet ∧ p.2 ∈ unitarySet ∧ bellCross p.1 p.2 ∈ S}

theorem isClosed_bellParameters {S : Set PairMatrix} (hS : IsClosed S) :
    IsClosed (bellParameters S) := by
  change IsClosed (Prod.fst ⁻¹' unitarySet ∩
    (Prod.snd ⁻¹' unitarySet ∩ (fun p : UnaryMatrix × UnaryMatrix => bellCross p.1 p.2) ⁻¹' S))
  exact (isClosed_unitarySet.preimage continuous_fst).inter
    ((isClosed_unitarySet.preimage continuous_snd).inter (hS.preimage continuous_bellCross))

theorem isCompact_bellParameters {S : Set PairMatrix} (hS : IsClosed S) :
    IsCompact (bellParameters S) := by
  apply (isCompact_unitarySet.prod isCompact_unitarySet).of_isClosed_subset
    (isClosed_bellParameters hS)
  intro p hp
  exact ⟨hp.1, hp.2.1⟩

/-- Equality of actual nonzero complex matrix/vector spans gives an actual
nonzero scalar. This is the only projective-equivalence fact needed below. -/
theorem eq_nonzero_smul_of_span_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A B : E} (hA : A ≠ 0) (he : Submodule.span ℂ {A} = Submodule.span ℂ {B}) :
    ∃ c : ℂ, c ≠ 0 ∧ A = c • B := by
  have hm : A ∈ Submodule.span ℂ {B} := by
    rw [← he]
    exact Submodule.subset_span (Set.mem_singleton A)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨c, ?_, hc.symm⟩
  intro hz
  exact hA (by simpa only [hz, zero_smul] using hc.symm)

/-- On a compact domain, a map that is locally constant up to nonzero
scalars takes values in finitely many distinct spans. For Bell points the
local condition follows from isolation in a Jacobian chart. -/
theorem finite_span_range_of_eventually_scalar
    {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [AddCommGroup E] [Module ℂ E] (f : X → E)
    (h : ∀ x : X, ∀ᶠ y in 𝓝 x, ∃ c : ℂ, c ≠ 0 ∧ f y = c • f x) :
    (Set.range (fun x : X => Submodule.span ℂ {f x})).Finite := by
  have hl : IsLocallyConstant (fun x : X => Submodule.span ℂ {f x}) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [h x] with y hy
    obtain ⟨c, hc, he⟩ := hy
    rw [he]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) _
  exact hl.range_finite

end
end AdditiveDichotomyRebuild.CompactBellRayGeometry
