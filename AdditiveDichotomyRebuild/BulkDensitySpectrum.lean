import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic

/-!
# Bulk invariant-subspace dimensions bound actual density operators

The spectral basis and all eigenvalue multiplicities are constructed by Mathlib.
The hypotheses concern the actual positive trace-one operator, its support and
commutation with the action, and dimensions of actual invariant subspaces.
-/

namespace AdditiveDichotomyRebuild.BulkDensitySpectrum

open scoped BigOperators ComplexConjugate
open Module

noncomputable section

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Invariance under every member of a specified family of linear actions. -/
def Invariant (U : G → E →ₗ[ℂ] E) (S : Submodule ℂ E) : Prop :=
  ∀ g x, x ∈ S → U g x ∈ S

/-- Commutation forces each actual eigenspace to be invariant. -/
theorem eigenspace_invariant (T : E →ₗ[ℂ] E) (U : G → E →ₗ[ℂ] E)
    (hcomm : ∀ g, T.comp (U g) = (U g).comp T) (μ : ℂ) :
    Invariant U (Module.End.eigenspace T μ) := by
  intro g x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  calc
    T (U g x) = U g (T x) := congrArg (fun f : E →ₗ[ℂ] E => f x) (hcomm g)
    _ = μ • U g x := by rw [hx, map_smul]

/-- A nonzero eigenspace lies in the actual range, hence in the bulk support. -/
theorem eigenspace_le_support (T : E →ₗ[ℂ] E) (B : Submodule ℂ E)
    (hsupp : LinearMap.range T ≤ B) {μ : ℂ} (hμ : μ ≠ 0) :
    Module.End.eigenspace T μ ≤ B := by
  intro x hx
  have he := Module.End.mem_eigenspace_iff.mp hx
  have ht : T x ∈ B := hsupp (LinearMap.mem_range_self T x)
  have hi := B.smul_mem μ⁻¹ ht
  simpa [he, smul_smul, hμ] using hi

/-- The contribution of one whole eigenspace cannot exceed the trace. -/
theorem eigenvalue_mul_finrank_le_trace (T : E →ₗ[ℂ] E) (hT : T.IsPositive)
    (i : Fin (Module.finrank ℂ E)) :
    hT.isSymmetric.eigenvalues rfl i *
        (Module.finrank ℂ (Module.End.eigenspace T
          (hT.isSymmetric.eigenvalues rfl i : ℂ)) : ℝ) ≤
      Complex.re (LinearMap.trace ℂ E T) := by
  classical
  let lam := hT.isSymmetric.eigenvalues (n := Module.finrank ℂ E) rfl
  let s : Finset (Fin (Module.finrank ℂ E)) := Finset.univ.filter
    (fun j => (lam j : ℂ) = (lam i : ℂ))
  have hc : s.card = Module.finrank ℂ (Module.End.eigenspace T (lam i : ℂ)) :=
    hT.isSymmetric.card_filter_eigenvalues_eq rfl (lam i : ℂ)
  have hs : ∑ j ∈ s, lam j = (s.card : ℝ) * lam i := by
    calc
      ∑ j ∈ s, lam j = ∑ _j ∈ s, lam i := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Complex.ofReal_injective (Finset.mem_filter.mp hj).2
      _ = (s.card : ℝ) * lam i := by simp
  have hle : ∑ j ∈ s, lam j ≤ ∑ j, lam j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun j _ _ => hT.nonneg_eigenvalues rfl j)
  rw [hs, hc] at hle
  change _ ≤ RCLike.re (LinearMap.trace ℂ E T)
  rw [hT.isSymmetric.re_trace_eq_sum_eigenvalues rfl]
  simpa only [lam, mul_comm] using hle

/-- The invariant dimension hypothesis is applied to the actual eigenspace.
No spectrum or multiplicity bound is part of the input. -/
theorem eigenvalues_le_inv_dimension (T : E →ₗ[ℂ] E) (hT : T.IsPositive)
    (htrace : LinearMap.trace ℂ E T = 1)
    (U : G → E →ₗ[ℂ] E) (B : Submodule ℂ E)
    (hcomm : ∀ g, T.comp (U g) = (U g).comp T)
    (hsupp : LinearMap.range T ≤ B) (d : ℝ) (hd : 0 < d)
    (hbulk : ∀ S : Submodule ℂ E, S ≤ B → S ≠ ⊥ → Invariant U S →
      d ≤ (Module.finrank ℂ S : ℝ))
    (i : Fin (Module.finrank ℂ E)) :
    hT.isSymmetric.eigenvalues rfl i ≤ 1 / d := by
  let lam := hT.isSymmetric.eigenvalues (n := Module.finrank ℂ E) rfl i
  have hlam : 0 ≤ lam := hT.nonneg_eigenvalues rfl i
  by_cases hz : lam = 0
  · simp only [lam] at hz
    rw [hz]
    positivity
  have hz' : (lam : ℂ) ≠ 0 := by exact_mod_cast hz
  have hn : Module.End.eigenspace T (lam : ℂ) ≠ ⊥ :=
    hT.isSymmetric.hasEigenvalue_eigenvalues rfl i
  have hb := hbulk (Module.End.eigenspace T (lam : ℂ))
    (eigenspace_le_support T B hsupp hz') hn (eigenspace_invariant T U hcomm _)
  have ht := eigenvalue_mul_finrank_le_trace T hT i
  rw [htrace, Complex.one_re] at ht
  apply (le_div_iff₀ hd).mpr
  exact (mul_le_mul_of_nonneg_left hb hlam).trans ht

/-- A bound on the constructed real eigenvalues controls the genuine operator
norm by the orthonormal spectral coordinates. -/
theorem opNorm_le_of_eigenvalues (T : E →L[ℂ] E) (hT : T.toLinearMap.IsSymmetric)
    (c : ℝ) (hc : 0 ≤ c)
    (heig : ∀ i : Fin (Module.finrank ℂ E), |hT.eigenvalues rfl i| ≤ c) :
    ‖T‖ ≤ c := by
  let b := hT.eigenvectorBasis (n := Module.finrank ℂ E) rfl
  apply ContinuousLinearMap.opNorm_le_bound T hc
  intro x
  have hcoord (i : Fin (Module.finrank ℂ E)) :
      ‖b.repr (T x) i‖ ≤ c * ‖b.repr x i‖ := by
    have he := hT.eigenvectorBasis_apply_self_apply rfl x i
    change b.repr (T x) i = (hT.eigenvalues rfl i : ℂ) * b.repr x i at he
    rw [he]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (heig i) (norm_nonneg _)
  have hsq : ‖b.repr (T x)‖ ^ 2 ≤ c ^ 2 * ‖b.repr x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
  rw [b.repr.norm_map, b.repr.norm_map] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
    (by simpa only [mul_pow] using hsq)

/-- Positive trace-one density operators supported in bulk, commuting with the
action, have operator norm at most the inverse minimum invariant dimension. -/
theorem density_opNorm_le_inv_dimension (T : E →L[ℂ] E)
    (hT : T.toLinearMap.IsPositive) (htrace : LinearMap.trace ℂ E T.toLinearMap = 1)
    (U : G → E →ₗ[ℂ] E) (B : Submodule ℂ E)
    (hcomm : ∀ g, T.toLinearMap.comp (U g) = (U g).comp T.toLinearMap)
    (hsupp : LinearMap.range T.toLinearMap ≤ B) (d : ℝ) (hd : 0 < d)
    (hbulk : ∀ S : Submodule ℂ E, S ≤ B → S ≠ ⊥ → Invariant U S →
      d ≤ (Module.finrank ℂ S : ℝ)) :
    ‖T‖ ≤ 1 / d := by
  apply opNorm_le_of_eigenvalues T hT.isSymmetric (1 / d) (by positivity)
  intro i
  rw [abs_of_nonneg (hT.nonneg_eigenvalues rfl i)]
  exact eigenvalues_le_inv_dimension T.toLinearMap hT htrace U B hcomm hsupp d hd hbulk i

end
end AdditiveDichotomyRebuild.BulkDensitySpectrum
