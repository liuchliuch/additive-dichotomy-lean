import AdditiveDichotomyRebuild.ClosedMatrixFlowLieLimits

/-! The real Lie algebra of actual one-parameter flows in a closed multiplicative
set of bounded operators. Closed subgroups are a special case; inverses need not
be assumed because the definition includes every real time. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixFlowLie

noncomputable section
open Filter WeakCompressionBounds LieProductFormulaBounds GroupCommutatorBounds
open scoped Topology
attribute [local instance] LieRing.ofAssociativeRing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Every real-time exponential is required to belong to the specified set. -/
def IsFlowGenerator (H : Set (E →L[ℂ] E)) (X : E →L[ℂ] E) : Prop :=
  X ∈ skewAdjoint (E →L[ℂ] E) ∧ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H

variable (H : Submonoid (E →L[ℂ] E))

theorem sumWord_mem {X Y : E →L[ℂ] E} (hX : IsFlowGenerator H X)
    (hY : IsFlowGenerator H Y) (t : ℝ) (r : ℕ) : sumWord X Y t r ∈ H :=
  H.pow_mem (H.mul_mem (hX.2 _) (hY.2 _)) r

theorem commutatorStep_mem {X Y : E →L[ℂ] E} (hX : IsFlowGenerator H X)
    (hY : IsFlowGenerator H Y) (s : ℝ) : commutatorStep X Y s ∈ H := by
  unfold commutatorStep groupCommutator
  simpa only [neg_smul] using
    H.mul_mem (H.mul_mem (H.mul_mem (hX.2 s) (hY.2 s)) (hX.2 (-s))) (hY.2 (-s))

theorem bracketWord_mem {X Y : E →L[ℂ] E} (hX : IsFlowGenerator H X)
    (hY : IsFlowGenerator H Y) (t : ℝ) (r : ℕ) : bracketWord X Y t r ∈ H := by
  apply H.pow_mem
  unfold signedCommutatorStep
  split
  · exact commutatorStep_mem H hX hY _
  · exact commutatorStep_mem H hY hX _

theorem generator_zero : IsFlowGenerator H (0 : E →L[ℂ] E) := by
  refine ⟨(skewAdjoint _).zero_mem, ?_⟩
  intro t
  change NormedSpace.exp (t • (0 : E →L[ℂ] E)) ∈ H
  rw [smul_zero, NormedSpace.exp_zero]
  exact H.one_mem

theorem generator_smul {X : E →L[ℂ] E} (hX : IsFlowGenerator H X) (c : ℝ) :
    IsFlowGenerator H (c • X) := by
  refine ⟨real_smul_skewAdjoint X hX.1 c, ?_⟩
  intro t
  simpa only [smul_smul] using hX.2 (t * c)

theorem generator_add (hclosed : IsClosed (H : Set (E →L[ℂ] E)))
    {X Y : E →L[ℂ] E} (hX : IsFlowGenerator H X) (hY : IsFlowGenerator H Y) :
    IsFlowGenerator H (X + Y) := by
  refine ⟨add_skewAdjoint X Y hX.1 hY.1, ?_⟩
  intro t
  exact hclosed.mem_of_tendsto (sumWord_tendsto X Y hX.1 hY.1 t)
    (Eventually.of_forall (sumWord_mem H hX hY t))

theorem generator_bracket (hclosed : IsClosed (H : Set (E →L[ℂ] E)))
    {X Y : E →L[ℂ] E} (hX : IsFlowGenerator H X) (hY : IsFlowGenerator H Y) :
    IsFlowGenerator H (X * Y - Y * X) := by
  refine ⟨bracket_skewAdjoint X Y hX.1 hY.1, ?_⟩
  intro t
  exact hclosed.mem_of_tendsto (bracketWord_tendsto X Y hX.1 hY.1 t)
    (Eventually.of_forall (bracketWord_mem H hX hY t))

/-- The actual one-parameter-flow Lie algebra. Its additive and bracket closure
are proved by the explicit product words and their norm limits. -/
def operatorFlowLieSubalgebra (hclosed : IsClosed (H : Set (E →L[ℂ] E))) :
    LieSubalgebra ℝ (E →L[ℂ] E) where
  carrier := {X : E →L[ℂ] E | IsFlowGenerator (H : Set (E →L[ℂ] E)) X}
  zero_mem' := generator_zero H
  add_mem' := by intro X Y hX hY; exact generator_add H hclosed hX hY
  smul_mem' c _ hX := generator_smul H hX c
  lie_mem' := by intro X Y hX hY; exact generator_bracket H hclosed hX hY

@[simp] theorem mem_operatorFlowLieSubalgebra (hclosed : IsClosed (H : Set (E →L[ℂ] E)))
    (X : E →L[ℂ] E) :
    X ∈ operatorFlowLieSubalgebra H hclosed ↔
      X ∈ skewAdjoint (E →L[ℂ] E) ∧ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H := Iff.rfl

end
end AdditiveDichotomyRebuild.ClosedMatrixFlowLie
