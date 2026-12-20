import AdditiveDichotomyRebuild.ClosedMatrixFlowLieCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection

namespace AdditiveDichotomyRebuild.ClosedMatrixSubgroupProductChart
open Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

local instance : NormedAlgebra ℝ Mat := .restrictScalars ℝ ℂ _

/-- The actual exponential product in complementary real matrix subspaces. -/
def productExp (P Q : Submodule ℝ Mat) (z : P × Q) : Mat :=
  NormedSpace.exp (z.1 : Mat) * NormedSpace.exp (z.2 : Mat)

@[simp] theorem productExp_zero (P Q : Submodule ℝ Mat) : productExp P Q 0 = 1 := by
  simp only [productExp, Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero,
    NormedSpace.exp_zero, mul_one]

def firstInclusion (P Q : Submodule ℝ Mat) : P × Q →L[ℝ] Mat :=
  P.subtypeL.comp (ContinuousLinearMap.fst ℝ P Q)

def secondInclusion (P Q : Submodule ℝ Mat) : P × Q →L[ℝ] Mat :=
  Q.subtypeL.comp (ContinuousLinearMap.snd ℝ P Q)

def sumEquiv (P Q : Submodule ℝ Mat) (hcomp : IsCompl P Q) : (P × Q) ≃L[ℝ] Mat :=
  (Submodule.prodEquivOfIsCompl P Q hcomp).toContinuousLinearEquiv

omit [DecidableEq ι] in
@[simp] theorem sumEquiv_apply (P Q : Submodule ℝ Mat) (hcomp : IsCompl P Q) (z : P × Q) :
    sumEquiv P Q hcomp z = (z.1 : Mat) + (z.2 : Mat) := rfl

theorem productExp_hasStrictFDerivAt (P Q : Submodule ℝ Mat) :
    HasStrictFDerivAt (productExp P Q) (firstInclusion P Q + secondInclusion P Q) 0 := by
  have hf : HasStrictFDerivAt (fun z : P × Q => NormedSpace.exp (z.1 : Mat))
      (firstInclusion P Q) 0 := by
    have he := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Mat)).comp
      (0 : P × Q) (firstInclusion P Q).hasStrictFDerivAt
    simpa only [map_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, firstInclusion,
      ContinuousLinearMap.coe_comp, Function.comp_def, ContinuousLinearMap.coe_fst',
      Submodule.subtypeL_apply] using! he
  have hg : HasStrictFDerivAt (fun z : P × Q => NormedSpace.exp (z.2 : Mat))
      (secondInclusion P Q) 0 := by
    have he := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Mat)).comp
      (0 : P × Q) (secondInclusion P Q).hasStrictFDerivAt
    simpa only [map_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, secondInclusion,
      ContinuousLinearMap.coe_comp, Function.comp_def, ContinuousLinearMap.coe_snd',
      Submodule.subtypeL_apply] using! he
  simpa only [Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero,
    NormedSpace.exp_zero, one_smul, MulOpposite.op_one, add_comm] using! hf.mul' hg

theorem productExp_hasStrictFDerivAt_equiv (P Q : Submodule ℝ Mat)
    (hcomp : IsCompl P Q) :
    HasStrictFDerivAt (productExp P Q) (sumEquiv P Q hcomp : P × Q →L[ℝ] Mat) 0 := by
  convert! productExp_hasStrictFDerivAt P Q using 1

/-- The local product chart is supplied by the actual inverse function theorem,
using the proved derivative X + Y and its complementary-space inverse. -/
def productChart (P Q : Submodule ℝ Mat) (hcomp : IsCompl P Q) :
    OpenPartialHomeomorph (P × Q) Mat :=
  (productExp_hasStrictFDerivAt_equiv P Q hcomp).toOpenPartialHomeomorph (productExp P Q)

@[simp] theorem productChart_apply (P Q : Submodule ℝ Mat) (hcomp : IsCompl P Q)
    (z : P × Q) : productChart P Q hcomp z = productExp P Q z := rfl

theorem productChart_zero_mem_source (P Q : Submodule ℝ Mat) (hcomp : IsCompl P Q) :
    (0 : P × Q) ∈ (productChart P Q hcomp).source :=
  (productExp_hasStrictFDerivAt_equiv P Q hcomp).mem_toOpenPartialHomeomorph_source

theorem productChart_one_mem_target (P Q : Submodule ℝ Mat) (hcomp : IsCompl P Q) :
    (1 : Mat) ∈ (productChart P Q hcomp).target := by
  unfold productChart
  simpa only [productExp_zero] using!
    (productExp_hasStrictFDerivAt_equiv P Q hcomp).image_mem_toOpenPartialHomeomorph_target

/-- Arbitrarily small complementary coordinates cover an actual matrix
neighborhood of the identity. -/
theorem exists_small_product_coordinates (P Q : Submodule ℝ Mat) (hcomp : IsCompl P Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : Mat, ‖U - 1‖ < δ →
      ∃ (X : P) (Y : Q), ‖X‖ < ε ∧ ‖Y‖ < ε ∧
        NormedSpace.exp (X : Mat) * NormedSpace.exp (Y : Mat) = U := by
  have himg : productExp P Q '' Metric.ball (0 : P × Q) ε ∈ 𝓝 (1 : Mat) := by
    have hm := (productExp_hasStrictFDerivAt_equiv P Q hcomp).map_nhds_eq_of_equiv
    rw [productExp_zero] at hm
    rw [← hm]
    exact Filter.image_mem_map (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp himg
  refine ⟨δ, hδ, ?_⟩
  intro U hU
  obtain ⟨z, hz, he⟩ := hd (by simpa only [Metric.mem_ball, dist_eq_norm] using hU)
  have hz' : ‖z‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  exact ⟨z.1, z.2, lt_of_le_of_lt (norm_fst_le z) hz',
    lt_of_le_of_lt (norm_snd_le z) hz', he⟩

/-- The ambient matrix exponential is injective on an actual ball about zero,
again obtained from its proved identity derivative. -/
theorem exists_exp_injective_ball :
    ∃ r : ℝ, 0 < r ∧ Set.InjOn (NormedSpace.exp : Mat → Mat) (Metric.ball 0 r) := by
  have hf : HasStrictFDerivAt (NormedSpace.exp : Mat → Mat)
      (ContinuousLinearEquiv.refl ℝ Mat : Mat →L[ℝ] Mat) 0 :=
    hasStrictFDerivAt_exp_zero
  let e := hf.toOpenPartialHomeomorph (NormedSpace.exp : Mat → Mat)
  have he : (0 : Mat) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he)
  exact ⟨r, hr, e.injOn.mono hsub⟩

/-- Specialization to the actual finite-dimensional matrix flow Lie algebra;
the complement is selected internally. -/
theorem flow_lie_has_product_chart (H : Submonoid Mat) (hclosed : IsClosed (H : Set Mat)) :
    ∃ N : Submodule ℝ Mat,
      IsCompl (ClosedMatrixFlowLie.matrixFlowLieSubalgebra H hclosed).toSubmodule N ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ U : Mat, ‖U - 1‖ < δ →
        ∃ (X : (ClosedMatrixFlowLie.matrixFlowLieSubalgebra H hclosed).toSubmodule) (Y : N),
          ‖X‖ < ε ∧ ‖Y‖ < ε ∧
          NormedSpace.exp (X : Mat) * NormedSpace.exp (Y : Mat) = U := by
  obtain ⟨N, hN⟩ := (ClosedMatrixFlowLie.matrixFlowLieSubalgebra H hclosed).toSubmodule.exists_isCompl
  exact ⟨N, hN, fun _ hε => exists_small_product_coordinates _ N hN hε⟩

end
end AdditiveDichotomyRebuild.ClosedMatrixSubgroupProductChart
