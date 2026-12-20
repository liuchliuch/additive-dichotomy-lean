import AdditiveDichotomyRebuild.NativePauliRankThreeCoreUnitary
import CFSG.ClassicalGroups.UnitaryFlag.GramForm

/-! A linear Hermitian involution of displacement one over the four
field has the unique transvection parameter on its moving line. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {F V : Type} [Field F] [Finite F] [CharP F 2]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- The rank-one involution of an actual Hermitian form is the literal
transvection at a nonzero isotropic vector. -/
theorem hermitian_rank_one_involution_formula
    (B : V →ₛₗ[(sigmaFour F).toRingHom] V →ₗ[F] F)
    (hB : B.IsSymm) (hnd : B.SeparatingLeft)
    (g : V ≃ₗ[F] V) (hi : Function.Involutive g)
    (hg : ∀ x y, B (g x) (g y) = B x y)
    (hr : finrank F (g.toLinearMap-LinearMap.id).range = 1) :
    ∃ v : V, v ≠ 0 ∧ B v v = 0 ∧ ∀ x, g x = x+B v x • v := by
  let D := g.toLinearMap-LinearMap.id
  have hD (x : V) : D x = g x-x := rfl
  have h0 : D.range ≠ ⊥ := by
    intro hz
    have h := show finrank F D.range = 1 from hr
    rw [hz,finrank_bot] at h
    omega
  obtain ⟨v,hvD,hv⟩ := D.range.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hvD
  have hspan : Submodule.span F {v} = D.range := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvD)
    · rw [finrank_span_singleton hv]
      exact hr.symm
  have hneg (x : V) : -x=x := by
    apply neg_eq_of_add_eq_zero_left
    rw [← two_smul F,show (2:F)=0 from CharP.cast_eq_zero F 2,zero_smul]
  have hSquare (x : V) : D (D x) = 0 := by
    rw [hD (D x),hD x,map_sub,hi x]
    simp only [sub_eq_add_neg,hneg]
    have h2 (v : V) : v+v=0 := by
      rw [← two_smul F,show (2:F)=0 from CharP.cast_eq_zero F 2,zero_smul]
    calc
      x + g x + (g x + x) = (x+x) + (g x+g x) := by abel
      _ = 0 := by rw [h2,h2,zero_add]
  have hSelf (x y : V) : B (D x) y = B x (D y) := by
    have h := hg x (g y)
    rw [hi y] at h
    rw [hD,hD,map_sub,LinearMap.sub_apply,map_sub,h]
  have hIso : B v v = 0 := by
    rw [← hy,hSelf y (D y),hSquare,map_zero]
  have hEval (x : V) : ∃ a : F, D x = a • v := by
    have hx : D x ∈ Submodule.span F {v} := hspan.symm ▸ ⟨x,rfl⟩
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨a,ha.symm⟩
  have hc : B y v ≠ 0 := by
    intro he
    apply hv
    apply hnd
    intro x
    obtain ⟨a,ha⟩ := hEval x
    rw [← hy,hSelf,ha,map_smul,he,smul_zero]
  have hFix : sigmaFour F (B y v) = B y v := by
    change (sigmaFour F).toRingHom (B y v) = B y v
    rw [hB.eq y v,← hy,hSelf]
  have hc1 : B y v = 1 := by
    have hsq : (B y v)^2 = B y v := hFix
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (B y v)*(B y v-1)=0 by linear_combination hsq)).resolve_left hc
  refine ⟨v,hv,hIso,fun x => ?_⟩
  obtain ⟨a,ha⟩ := hEval x
  have hax : B v x = a := by
    rw [← hy,hSelf,ha,map_smul,hc1,smul_eq_mul,mul_one]
  have he : g x-x = B v x • v := by rw [← hD,ha,hax]
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
