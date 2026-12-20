import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.Projective

/-!
# Fixed bounded coordinates in brackets of a finite basis

For a perfect finite-dimensional bilinear bracket, all brackets of a fixed
basis span the space. A constructed linear right inverse gives a single
continuous coordinate map and a uniform norm bound. The possibly redundant
finite family is sufficient for the fixed-length commutator correction;
neither coordinates nor their condition bound are supplied as hypotheses.
The construction here is mathematical, not an encoded arithmetic compiler.
-/
namespace AdditiveDichotomyRebuild.PerfectBracketCoordinates
open scoped BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

def basisBracketFamily (b : Module.Basis ι ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    ι × ι → E := fun p => B (b p.1) (b p.2)

omit [Fintype ι] in
theorem bilinear_mem_basisBracketSpan (b : Module.Basis ι ℝ E)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (x y : E) :
    B x y ∈ Submodule.span ℝ (Set.range (basisBracketFamily b B)) := by
  let P := Submodule.span ℝ (Set.range (basisBracketFamily b B))
  have hright (i : ι) : ∀ y : E, B (b i) y ∈ P := by
    intro y
    have hy : y ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨j,rfl⟩ := hy
        exact Submodule.subset_span ⟨(i,j),rfl⟩
    | zero => simpa only [map_zero] using P.zero_mem
    | add y z _ _ hy hz => simpa only [map_add] using P.add_mem hy hz
    | smul c y _ hy => simpa only [map_smul] using P.smul_mem c hy
  have hx : x ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq]; trivial
  change B x y ∈ P
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hright i y
  | zero => simpa only [map_zero, LinearMap.zero_apply] using P.zero_mem
  | add x z _ _ hx hz =>
      simpa only [map_add, LinearMap.add_apply] using P.add_mem hx hz
  | smul c x _ hx =>
      simpa only [map_smul, LinearMap.smul_apply] using P.smul_mem c hx

omit [Fintype ι] in
/-- Perfection is the ordinary span of all actual bracket values. -/
theorem basisBracket_span_eq_top (b : Module.Basis ι ℝ E)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hperfect : Submodule.span ℝ (Set.range (fun p : E × E => B p.1 p.2)) = ⊤) :
    Submodule.span ℝ (Set.range (basisBracketFamily b B)) = ⊤ := by
  apply top_unique
  rw [← hperfect]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact bilinear_mem_basisBracketSpan b B x y

/-- A fixed continuous coefficient map and one constant work for every
residual vector. No basis extraction or coordinate oracle is assumed. -/
theorem exists_bounded_bracket_coordinates [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hperfect : Submodule.span ℝ (Set.range (fun p : E × E => B p.1 p.2)) = ⊤) :
    ∃ (c : E →L[ℝ] (ι × ι → ℝ)) (C : ℝ), 0 < C ∧
      (∀ x : E, (∑ p, c x p • B (b p.1) (b p.2)) = x) ∧
      (∀ (x : E) (p : ι × ι), |c x p| ≤ C * ‖x‖) := by
  let synthesis := Fintype.linearCombination ℝ (basisBracketFamily b B)
  have hr : LinearMap.range synthesis = ⊤ := by
    rw [Fintype.range_linearCombination]
    exact basisBracket_span_eq_top b B hperfect
  obtain ⟨r, hright⟩ := synthesis.exists_rightInverse_of_surjective hr
  let c : E →L[ℝ] (ι × ι → ℝ) := LinearMap.toContinuousLinearMap r
  let C : ℝ := max 1 ‖c‖
  refine ⟨c,C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_,?_⟩
  · intro x
    have h := congrArg (fun f : E →ₗ[ℝ] E => f x) hright
    exact h
  · intro x p
    calc
      |c x p| = ‖c x p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖c x‖ := norm_le_pi_norm _ _
      _ ≤ ‖c‖ * ‖x‖ := c.le_opNorm x
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)

end
end AdditiveDichotomyRebuild.PerfectBracketCoordinates
