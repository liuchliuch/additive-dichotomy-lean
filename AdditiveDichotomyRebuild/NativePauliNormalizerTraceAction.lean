import AdditiveDichotomyRebuild.NativePauliNormalizerTraceRank
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Apply the trace and rank identities to the actual projective
normalizer. The label action is transported through the already proved
injective map from labels to projective Pauli representatives. -/
namespace AdditiveDichotomyRebuild.NativePauliNormalizerTrace

open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (s : System P ι) (U : MatUnit ι)
variable (hNorm : project U ∈ Subgroup.normalizer
  ((labelProjective s).range : Set (ProjectiveMatrixGroup ι)))

def labelActionOfNormalizer : P ≃* P :=
  let e := MonoidHom.ofInjective (f := labelProjective s) (projective_representatives_injective s)
  e.trans (((labelProjective s).range.normalizerMonoidHom ⟨project U,hNorm⟩).trans e.symm)

theorem labelActionOfNormalizer_realizes :
    RealizesAction s U (labelActionOfNormalizer s U hNorm) := by
  intro p
  let e := MonoidHom.ofInjective (f := labelProjective s) (projective_representatives_injective s)
  let a := (labelProjective s).range.normalizerMonoidHom ⟨project U,hNorm⟩
  rw [map_mul,map_mul,map_inv]
  change project U * labelProjective s p * (project U)⁻¹ = labelProjective s (e.symm (a (e p)))
  rw [MonoidHom.apply_ofInjective_symm]
  rfl

theorem norm_trace_sq_zero_or_fixedProjectiveLabels
    (hU : FiniteFormExtension.IsUnitaryMatrix (U : Mat ι)) :
    ‖Matrix.trace (U : Mat ι)‖^2 = 0 ∨
      ‖Matrix.trace (U : Mat ι)‖^2 =
        (Nat.card (fixedLabels (labelActionOfNormalizer s U hNorm)) : ℝ) :=
  norm_trace_sq_zero_or_fixedLabels s U _ (labelActionOfNormalizer_realizes s U hNorm) hU

variable [Module (ZMod 2) (Additive P)] [FiniteDimensional (ZMod 2) (Additive P)]

/-- A trace of square (2^{N-2}) forces rank two on an actual binary
normalizer with (N)-dimensional projective Pauli label space. -/
theorem rank_labelActionOfNormalizer_sub_id_eq_two
    (hU : FiniteFormExtension.IsUnitaryMatrix (U : Mat ι))
    (hdim : 2 ≤ Module.finrank (ZMod 2) (Additive P))
    (htrace : ‖Matrix.trace (U : Mat ι)‖^2 =
      (2:ℝ) ^ (Module.finrank (ZMod 2) (Additive P)-2)) :
    Module.finrank (ZMod 2)
      (binaryAction (labelActionOfNormalizer s U hNorm) - LinearMap.id).range = 2 :=
  rank_binaryAction_sub_id_of_trace s U _ (labelActionOfNormalizer_realizes s U hNorm)
    hU 2 hdim htrace

end
end AdditiveDichotomyRebuild.NativePauliNormalizerTrace
