import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.OffenderField

/-! A diagonal of a bilinear form in binary dimension at least three
cannot have a nonzero constant value on all nonzero vectors. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable [FiniteDimensional (ZMod 2) V]

theorem diagonal_zero_of_constant_on_nonzero
    (hV : 2 < finrank (ZMod 2) V) (A : LinearMap.BilinForm (ZMod 2) V)
    (hconst : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x x = A y y) : A.IsAlt := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  by_contra hn
  have h1 : A x x = 1 :=
    ((show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) _).resolve_left hn
  let l : V →ₗ[ZMod 2] ZMod 2 := A x + A.flip x
  have hker : l.ker ≤ (ZMod 2) ∙ x := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    by_cases hyx : y = x
    · rw [hyx]
      exact Submodule.mem_span_singleton_self x
    have hxy0 : x + y ≠ 0 := by
      intro h
      have he : x + y + y = 0 + y := congrArg (· + y) h
      have hyy : y + y = 0 := by
        rw [← two_smul (ZMod 2) y, show (2 : ZMod 2) = 0 by decide, zero_smul]
      rw [add_assoc,hyy,add_zero,zero_add] at he
      exact hyx he.symm
    have hy1 : A y y = 1 := (hconst x y hx hy0).symm.trans h1
    have hxy1 : A (x+y) (x+y) = 1 := (hconst x (x+y) hx hxy0).symm.trans h1
    have h := calc
      A (x+y) (x+y) = A x x + A y y + l y := by
        change A (x+y) (x+y) = A x x + A y y + (A x y + A y x)
        simp only [map_add,LinearMap.add_apply]
        abel
      _ = 0 := by rw [h1,hy1,LinearMap.mem_ker.mp hy]; decide
    exact (one_ne_zero (hxy1.symm.trans h)).elim
  have hk := Submodule.finrank_mono hker
  rw [finrank_span_singleton hx] at hk
  have hr : finrank (ZMod 2) l.range ≤ 1 := by
    simpa only [Module.finrank_self] using (Submodule.finrank_le l.range)
  have ht := l.finrank_range_add_finrank_ker
  omega

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
