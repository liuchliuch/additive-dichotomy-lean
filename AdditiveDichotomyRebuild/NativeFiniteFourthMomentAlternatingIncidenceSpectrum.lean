import Mathlib

/-! Transport of eigenvalues between consecutive unsigned subset levels.
The nonzero eigenspaces are transported by incidence; the new zero
eigenspace has the difference of the two levels' dimensions. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private theorem incidence_identity_apply (U : V →ₗ[ℂ] W) (D : W →ₗ[ℂ] V) (A : Module.End ℂ V)
    (c : ℂ) (h : D.comp U = A + c • LinearMap.id) (v : V) :
    D (U v) = A v + c • v := by
  exact LinearMap.congr_fun h v

/-- The up map is injective when the lower-level walk does not have
the one eigenvalue that would cancel the scalar in the incidence identity. -/
theorem incidence_up_injective (U : V →ₗ[ℂ] W) (D : W →ₗ[ℂ] V) (A : Module.End ℂ V)
    (c : ℂ) (h : D.comp U = A + c • LinearMap.id) (hker : A.eigenspace (-c) = ⊥) :
    Function.Injective U := by
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro v hv
  have hv₀ : U v = 0 := LinearMap.mem_ker.mp hv
  have he := incidence_identity_apply U D A c h v
  rw [hv₀, map_zero] at he
  have hAv : v ∈ A.eigenspace (-c) := by
    apply Module.End.mem_eigenspace_iff.mpr
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left he.symm
  rwa [hker] at hAv

/-- The same condition makes the literal down map surjective. -/
theorem incidence_down_surjective [FiniteDimensional ℂ V]
    (U : V →ₗ[ℂ] W) (D : W →ₗ[ℂ] V) (A : Module.End ℂ V)
    (c : ℂ) (h : D.comp U = A + c • LinearMap.id) (hker : A.eigenspace (-c) = ⊥) :
    Function.Surjective D := by
  have hi : Function.Injective (D.comp U) := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro v hv
    have he : D (U v) = 0 := LinearMap.mem_ker.mp hv
    rw [incidence_identity_apply U D A c h] at he
    have hAv : v ∈ A.eigenspace (-c) := by
      apply Module.End.mem_eigenspace_iff.mpr
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left he
    rwa [hker] at hAv
  have hs : Function.Surjective (D.comp U) := LinearMap.injective_iff_surjective.mp hi
  intro v
  obtain ⟨w, hw⟩ := hs v
  exact ⟨U w, hw⟩

/-- Shift every lower-level eigenvalue by the scalar in the incidence
identity. For a nonzero shift, the actual up and down maps give an equivariant
linear equivalence of the two eigenspaces. -/
def incidence_eigenspace_equiv
    (U : V →ₗ[ℂ] W) (D : W →ₗ[ℂ] V) (A : Module.End ℂ V)
    (c lam : ℂ) (h : D.comp U = A + c • LinearMap.id) (hμ : lam + c ≠ 0) :
    A.eigenspace lam ≃ₗ[ℂ] Module.End.eigenspace (U.comp D) (lam + c) := by
  let E := A.eigenspace lam
  let F := Module.End.eigenspace (U.comp D) (lam + c)
  have hup (v : E) : U v.val ∈ F := by
    apply Module.End.mem_eigenspace_iff.mpr
    have hv := Module.End.mem_eigenspace_iff.mp v.property
    change U (D (U v.val)) = (lam + c) • U v.val
    rw [incidence_identity_apply U D A c h, hv, ← add_smul, map_smul]
  have hdown (w : F) : D w.val ∈ E := by
    apply Module.End.mem_eigenspace_iff.mpr
    have hw := Module.End.mem_eigenspace_iff.mp w.property
    change U (D w.val) = (lam + c) • w.val at hw
    have he := congrArg D hw
    rw [incidence_identity_apply U D A c h, map_smul, add_smul] at he
    exact add_right_cancel he
  let f : E →ₗ[ℂ] F := (U.comp E.subtype).codRestrict F hup
  let g : F →ₗ[ℂ] E :=
    ((lam + c)⁻¹ : ℂ) • (D.comp F.subtype).codRestrict E hdown
  refine LinearEquiv.ofLinear f g ?_ ?_
  · apply LinearMap.ext
    intro w
    apply Subtype.ext
    change U ((lam + c)⁻¹ • D w.val) = w.val
    have hw := Module.End.mem_eigenspace_iff.mp w.property
    change U (D w.val) = (lam + c) • w.val at hw
    rw [map_smul, hw, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (lam + c)⁻¹ • D (U v.val) = v.val
    have hv := Module.End.mem_eigenspace_iff.mp v.property
    rw [incidence_identity_apply U D A c h, hv, ← add_smul, smul_smul,
      inv_mul_cancel₀ hμ, one_smul]

/-- The only new eigenspace is the kernel of the down map.
Its dimension is the difference between the two actual levels. -/
theorem incidence_finrank_zero [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (U : V →ₗ[ℂ] W) (D : W →ₗ[ℂ] V) (A : Module.End ℂ V)
    (c : ℂ) (h : D.comp U = A + c • LinearMap.id) (hker : A.eigenspace (-c) = ⊥) :
    finrank ℂ (Module.End.eigenspace (U.comp D) 0) = finrank ℂ W - finrank ℂ V := by
  have hu := incidence_up_injective U D A c h hker
  have hd := incidence_down_surjective U D A c h hker
  have he : Module.End.eigenspace (U.comp D) 0 = D.ker := by
    ext v
    rw [Module.End.mem_eigenspace_iff, zero_smul, LinearMap.mem_ker]
    change U (D v) = 0 ↔ D v = 0
    exact ⟨fun he => hu (he.trans U.map_zero.symm), fun he => he ▸ U.map_zero⟩
  rw [he]
  have hr : D.range = ⊤ := LinearMap.range_eq_top.mpr hd
  have hf := D.finrank_range_add_finrank_ker
  rw [hr, finrank_top] at hf
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
