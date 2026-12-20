import AdditiveDichotomyRebuild.PlacementUnitary
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Ancillary coordinates on finite Hilbert spaces

Fixing an ancillary basis label gives an isometric embedding.
Its adjoint extracts the corresponding coordinates and is a contraction.
-/
namespace AdditiveDichotomyRebuild.CleanEndpointBlocks
open GateSemantics
open scoped BigOperators
noncomputable section

abbrev Hilbert (D : Type*) := EuclideanSpace ℂ D
abbrev Operator (D : Type*) [Fintype D] := Hilbert D →L[ℂ] Hilbert D

/-! ## Complete ancillary strings give a genuine isometry and its adjoint -/

section Ancilla

variable {D A : Type*} [Fintype D] [Fintype A] [DecidableEq A]

/-- `x ↦ x ⊗ |a⟩`, with every ancillary coordinate fixed by the label `a`. -/
def ancillaEmbeddingLinear (a : A) : Hilbert D →ₗ[ℂ] Hilbert (D × A) where
  toFun x := WithLp.toLp 2 (fun p => if p.2 = a then x.ofLp p.1 else 0)
  map_add' x y := by
    apply WithLp.ofLp_injective
    funext p
    by_cases hp : p.2 = a <;> simp [hp]
  map_smul' c x := by
    apply WithLp.ofLp_injective
    funext p
    by_cases hp : p.2 = a <;> simp [hp]

@[simp] theorem ancillaEmbeddingLinear_apply (a : A) (x : Hilbert D)
    (d : D) (c : A) :
    (ancillaEmbeddingLinear a x).ofLp (d, c) =
      if c = a then x.ofLp d else 0 := rfl

/-- The norm calculation is a sum of squared coordinate norms, not the
supremum norm of an ordinary function type. -/
theorem ancillaEmbeddingLinear_norm (a : A) (x : Hilbert D) :
    ‖ancillaEmbeddingLinear a x‖ = ‖x‖ := by
  have hsq : ‖ancillaEmbeddingLinear a x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fintype.sum_prod_type, ancillaEmbeddingLinear, apply_ite]
  nlinarith [norm_nonneg (ancillaEmbeddingLinear a x), norm_nonneg x]

/-- Appending the specified computational ancillary state as a linear
isometry of actual complex Hilbert spaces. -/
def ancillaEmbedding (a : A) : Hilbert D →ₗᵢ[ℂ] Hilbert (D × A) where
  toLinearMap := ancillaEmbeddingLinear a
  norm_map' := ancillaEmbeddingLinear_norm a

@[simp] theorem ancillaEmbedding_apply (a : A) (x : Hilbert D)
    (d : D) (c : A) :
    (ancillaEmbedding a x).ofLp (d, c) =
      if c = a then x.ofLp d else 0 := rfl

/-- `I ⊗ ⟨b|`, with no renormalization, written first as a linear map. -/
def ancillaProjectionLinear (b : A) : Hilbert (D × A) →ₗ[ℂ] Hilbert D where
  toFun x := WithLp.toLp 2 (fun d => x.ofLp (d, b))
  map_add' x y := by
    apply WithLp.ofLp_injective
    rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective
    rfl

@[simp] theorem ancillaProjectionLinear_apply (b : A)
    (x : Hilbert (D × A)) (d : D) :
    (ancillaProjectionLinear b x).ofLp d = x.ofLp (d, b) := rfl

/-- A fixed ancillary slice has at most the total squared Hilbert norm. -/
theorem ancillaProjectionLinear_norm_le (b : A) (x : Hilbert (D × A)) :
    ‖ancillaProjectionLinear b x‖ ≤ ‖x‖ := by
  have hsq : ‖ancillaProjectionLinear b x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro d hd
    exact Finset.single_le_sum (fun c _ => sq_nonneg ‖x.ofLp (d, c)‖)
      (Finset.mem_univ b)
  nlinarith [norm_nonneg (ancillaProjectionLinear b x), norm_nonneg x]

/-- Continuous ancillary endpoint projection with the proved bound one. -/
def ancillaProjection (b : A) : Hilbert (D × A) →L[ℂ] Hilbert D :=
  (ancillaProjectionLinear b).mkContinuous 1
    (fun x => by simpa only [one_mul] using ancillaProjectionLinear_norm_le b x)

@[simp] theorem ancillaProjection_apply (b : A)
    (x : Hilbert (D × A)) (d : D) :
    (ancillaProjection b x).ofLp d = x.ofLp (d, b) := rfl

theorem ancillaProjection_norm_le (b : A) (x : Hilbert (D × A)) :
    ‖ancillaProjection b x‖ ≤ ‖x‖ :=
  ancillaProjectionLinear_norm_le b x

/-- The explicit coordinate projection really is the Hilbert adjoint of
appending the same complete computational string. -/
theorem ancillaProjection_eq_adjoint (a : A) :
    ancillaProjection (D := D) a =
      (ancillaEmbedding (D := D) a).toContinuousLinearMap.adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  simp [PiLp.inner_apply, Fintype.sum_prod_type, ancillaProjection,
    ancillaProjectionLinear, ancillaEmbedding, ancillaEmbeddingLinear, apply_ite]

@[simp] theorem ancillaProjection_embedding (a : A) (x : Hilbert D) :
    ancillaProjection a (ancillaEmbedding a x) = x := by
  apply WithLp.ofLp_injective
  funext d
  simp

end Ancilla

end
end AdditiveDichotomyRebuild.CleanEndpointBlocks
