import AdditiveDichotomyRebuild.NativePauliNormalizerTrace
import Mathlib.Algebra.Module.ZMod

/-! In the binary case the fixed-label subgroup is the kernel of the
actual label operator minus identity, including for an unsplit scalar lift. -/
namespace AdditiveDichotomyRebuild.NativePauliNormalizerTrace

open NativeExtraspecialOperatorBasis
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {P : Type*} [CommGroup P] [Module (ZMod 2) (Additive P)]

/-- The additive label map made linear over the actual binary field. -/
def binaryAction (σ : P ≃* P) : Additive P →ₗ[ZMod 2] Additive P :=
  σ.toMonoidHom.toAdditive.toZModLinearMap 2

@[simp] theorem binaryAction_apply (σ : P ≃* P) (p : Additive P) :
    binaryAction σ p = Additive.ofMul (σ p.toMul) := rfl

def fixedLabelsEquivKer (σ : P ≃* P) :
    (fixedLabels σ) ≃ (binaryAction σ - LinearMap.id).ker where
  toFun p := ⟨Additive.ofMul p.val, by
    have hp : σ p.val = p.val := p.property
    apply LinearMap.mem_ker.mpr
    change Additive.ofMul (σ p.val) - Additive.ofMul p.val = 0
    rw [hp,sub_self]⟩
  invFun p := ⟨p.val.toMul, by
    have hp := LinearMap.mem_ker.mp p.property
    change binaryAction σ p.val-p.val = 0 at hp
    rw [binaryAction_apply,sub_eq_zero] at hp
    exact congrArg Additive.toMul hp⟩
  left_inv p := Subtype.ext rfl
  right_inv p := Subtype.ext rfl

variable [FiniteDimensional (ZMod 2) (Additive P)]

theorem card_fixedLabels (σ : P ≃* P) :
    Nat.card (fixedLabels σ) = 2 ^ Module.finrank (ZMod 2) (binaryAction σ - LinearMap.id).ker := by
  rw [Nat.card_congr (fixedLabelsEquivKer σ),Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]

variable [Fintype P] [DecidableEq P]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem rank_binaryAction_sub_id_of_trace (s : System P ι) (U : MatUnit ι)
    (σ : P ≃* P) (hσ : RealizesAction s U σ)
    (hU : FiniteFormExtension.IsUnitaryMatrix (U : Mat ι))
    (r : ℕ) (hr : r ≤ Module.finrank (ZMod 2) (Additive P))
    (htrace : ‖Matrix.trace (U : Mat ι)‖^2 =
      (2:ℝ) ^ (Module.finrank (ZMod 2) (Additive P) - r)) :
    Module.finrank (ZMod 2) (binaryAction σ - LinearMap.id).range = r := by
  have h := norm_trace_sq_zero_or_fixedLabels s U σ hσ hU
  rcases h with hzero | hfixed
  · exfalso
    rw [htrace] at hzero
    exact (ne_of_gt (by positivity : 0 < (2:ℝ) ^
      (Module.finrank (ZMod 2) (Additive P) - r))) hzero
  · rw [htrace,card_fixedLabels] at hfixed
    have hn : (2:ℕ) ^ (Module.finrank (ZMod 2) (Additive P)-r) =
        2 ^ Module.finrank (ZMod 2) (binaryAction σ - LinearMap.id).ker := by
      exact_mod_cast hfixed
    have hk := Nat.pow_right_injective (by decide : 2 ≤ 2) hn
    have hdim := (binaryAction σ - LinearMap.id).finrank_range_add_finrank_ker
    omega

end
end AdditiveDichotomyRebuild.NativePauliNormalizerTrace
