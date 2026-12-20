import AdditiveDichotomyRebuild.RankOneSchmidtNeighborhood
import AdditiveDichotomyRebuild.CoherentFiniteZeroCaps
import AdditiveDichotomyRebuild.TensorCoordinateRelabeling

/-! Explicit isometric coordinate transport for native bulk geometry. -/
namespace AdditiveDichotomyRebuild.NativeBulkCoordinateTransport
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open TensorCoordinateRelabeling CoherentSphereResolution CoherentFiniteZeroCaps
open BulkTensorGeometry RankOneSchmidtNeighborhood
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]

@[simp] theorem coordinateReindex_symm_apply (e : α ≃ γ) (x : EuclideanSpace ℂ γ) :
    coordinateReindex e.symm x = (coordinateReindex e).symm x := by
  simp only [coordinateReindex, LinearIsometryEquiv.piLpCongrLeft_symm]

@[simp] theorem symmetricReindex_symm_apply (n : ℕ) (e : α ≃ γ)
    (x : symmetricSector (α := α) n) :
    symmetricReindex n e.symm (symmetricReindex n e x) = x := by
  apply Subtype.ext
  ext w
  change x.val (e.symm ∘ (e ∘ w)) = x.val w
  apply congrArg x.val.ofLp
  funext i
  simp

@[simp] theorem symmetricReindex_apply_symm (n : ℕ) (e : α ≃ γ)
    (x : symmetricSector (α := γ) n) :
    symmetricReindex n e (symmetricReindex n e.symm x) = x := by
  simpa using symmetricReindex_symm_apply n e.symm x

theorem productReindex_injective (e : α ≃ γ) : Function.Injective (productReindex e) := by
  intro x y h
  funext n
  have hn := congrArg (fun z : SectorProduct γ => symmetricReindex n e.symm (z n)) h
  simpa [productReindex] using hn

/-- Both directions of the literal original-polynomial kernel transport. -/
theorem polynomial_kernel_reindex_iff (n : ℕ) (e : α ≃ γ) (f : MvPolynomial α ℂ)
    (x : symmetricSector (α := α) n) :
    polynomialOperator (MvPolynomial.rename e f) (sectorEmbedding n (symmetricReindex n e x)) = 0 ↔
      polynomialOperator f (sectorEmbedding n x) = 0 := by
  rw [← productReindex_embedding, polynomialOperator_reindex]
  exact ⟨fun h => productReindex_injective e (by simpa using h), fun h => by rw [h, map_zero]⟩

/-- Original evaluation is unchanged under the exact coordinate bijection. -/
@[simp] theorem eval_coordinateReindex (e : α ≃ γ) (f : MvPolynomial α ℂ)
    (z : EuclideanSpace ℂ α) :
    MvPolynomial.eval (coordinateReindex e z).ofLp (MvPolynomial.rename e f) =
      MvPolynomial.eval z.ofLp f := by
  rw [MvPolynomial.eval_rename]
  have h : (coordinateReindex e z).ofLp ∘ e = z.ofLp := by
    funext j
    simp
  rw [h]

/-- The actual unit spheres are isometric coordinate copies. -/
def sphereReindex (e : α ≃ γ) : ComplexSphere α ≃ ComplexSphere γ where
  toFun z := ⟨coordinateReindex e z.val, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp z.property⟩
  invFun z := ⟨(coordinateReindex e).symm z.val, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp z.property⟩
  left_inv z := by apply Subtype.ext; exact (coordinateReindex e).symm_apply_apply z.val
  right_inv z := by apply Subtype.ext; exact (coordinateReindex e).apply_symm_apply z.val

@[simp] theorem sphereReindex_val (e : α ≃ γ) (z : ComplexSphere α) :
    (sphereReindex e z).val = coordinateReindex e z.val := rfl

@[simp] theorem sphereReindex_symm_val (e : α ≃ γ) (z : ComplexSphere γ) :
    ((sphereReindex e).symm z).val = (coordinateReindex e).symm z.val := rfl

/-- Phase rays, including the unit phase condition, are transported exactly. -/
theorem phaseRay_reindex_iff (e : α ≃ γ) (z : EuclideanSpace ℂ α) (a : ComplexSphere α) :
    sphereReindex e a ∈ phaseRay (coordinateReindex e z) ↔ a ∈ phaseRay z := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, (coordinateReindex e).injective ?_⟩
    simpa using h
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    change coordinateReindex e a.val = _
    rw [h, map_smul]

/-- Leg flattenings retain every entry under coordinate relabeling. -/
theorem legMatrix_reindex {r c : Type*} [Fintype r] [Fintype c]
    (e : α ≃ γ) (l : γ ≃ r × c) (z : EuclideanSpace ℂ α) :
    legMatrix l (coordinateReindex e z) = legMatrix (e.trans l) z := rfl

/-- The actual rank-one leg union is preserved, not assumed anew. -/
theorem rankOneLegLocus_reindex_iff {c ι : Type*} [Fintype c] [DecidableEq c]
    (e : α ≃ γ) (l : ι → γ ≃ Fin 2 × c) (a : ComplexSphere α) :
    sphereReindex e a ∈ rankOneLegLocus l ↔
      a ∈ rankOneLegLocus (fun i => e.trans (l i)) := Iff.rfl

end
end AdditiveDichotomyRebuild.NativeBulkCoordinateTransport
