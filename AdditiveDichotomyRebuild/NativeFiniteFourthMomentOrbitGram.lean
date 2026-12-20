import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryLineProjection
import CFSG.FeitThompson.Representations.SchurLemmaAlgebraicallyClosed

/-! An invariant trace pairing on a spanning irreducible orbit determines
the scalar of its Gram projection. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Representation
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {G X W : Type*} [Group G] [MulAction G X] [Fintype X]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The orbit Gram matrix scaled by its Schur scalar is an idempotent
with the actual irreducible orbit dimension as its trace. -/
theorem orbitGram_projection
    (σ : Representation ℂ G W) [σ.IsIrreducible] (L : X → W) (B : X → W →ₗ[ℂ] ℂ)
    (hL : ∀ g x, L (g • x) = σ g (L x))
    (hB : ∀ g x v, B (g • x) (σ g v) = B x v)
    (hsum : ∑ x, L x=0)
    (hne : Matrix.trace (fun x y => B x (L y) : Matrix X X ℂ) ≠ 0) :
    let K : Matrix X X ℂ := fun x y => B x (L y)
    ∃ c : ℂ, c ≠ 0 ∧ K.trace = c*(finrank ℂ W:ℂ) ∧
      let P := c⁻¹ • K
      P*P=P ∧ P*rankThreeAllOnes X = 0 ∧ P.trace = (finrank ℂ W:ℂ) ∧
        ∀ (g : G) (x y : X), P (g • x) (g • y)=P x y := by
  classical
  let K : Matrix X X ℂ := fun x y => B x (L y)
  let C : Module.End ℂ W := ∑ x, (B x).smulRight (L x)
  have hC (g : G) : Commute C (σ g) := by
    apply LinearMap.ext
    intro v
    change C (σ g v) = σ g (C v)
    simp only [C,LinearMap.sum_apply,LinearMap.smulRight_apply]
    rw [map_sum]
    calc
      _ = ∑ x, B (g • x) (σ g v) • L (g • x) :=
        (Equiv.sum_comp (MulAction.toPerm g) (fun x => B x (σ g v) • L x)).symm
      _ = _ := by simp only [hB,hL,map_smul]
  obtain ⟨c,hc⟩ := CFSG.FeitThompson.Representation.IsIrreducible.exists_eq_smul_one_of_commute σ C hC
  have htr : K.trace = c*(finrank ℂ W:ℂ) := by
    have he : LinearMap.trace ℂ W C = K.trace := by
      simp only [C,K,Matrix.trace,Matrix.diag,map_sum,LinearMap.trace_smulRight]
    rw [← he,hc,map_smul,LinearMap.trace_one,smul_eq_mul]
  have hc0 : c ≠ 0 := fun h => hne (by simpa only [h,zero_mul] using htr)
  have hsq : K*K = c • K := by
    ext i j
    have he := congrArg (fun w : W => B i w) (LinearMap.congr_fun hc (L j))
    simp only [C,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
      Module.End.one_apply,map_sum,map_smul,smul_eq_mul] at he
    rw [Matrix.mul_apply]
    change (∑ k, B i (L k)*B k (L j)) = c * B i (L j)
    simpa only [mul_comm (B i (L _))] using he
  let P : Matrix X X ℂ := c⁻¹ • K
  refine ⟨c,hc0,htr,?_,?_,?_,?_⟩
  · change (c⁻¹ • K)*(c⁻¹ • K)=c⁻¹ • K
    rw [Matrix.smul_mul,Matrix.mul_smul,hsq,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ hc0,mul_one]
  · ext i j
    change (P*rankThreeAllOnes X) i j=0
    simp only [P,Matrix.mul_apply,Matrix.smul_apply,rankThreeAllOnes,mul_one,
      smul_eq_mul,← Finset.mul_sum,K]
    rw [←map_sum,hsum,map_zero,mul_zero]
  · change Matrix.trace (c⁻¹ • K)=(finrank ℂ W:ℂ)
    rw [Matrix.trace_smul,htr,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hc0,one_mul]
  · intro g i j
    change c⁻¹ * B (g • i) (L (g • j)) = c⁻¹ * B i (L j)
    rw [hL,hB]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
