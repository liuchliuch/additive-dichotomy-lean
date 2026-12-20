import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! In the subdirect product of the three dihedral sectors, the third
simple group splits off when it is distinct from the first two. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

noncomputable section

open scoped commutatorElement

variable {D A B C : Type*} [Group D] [Group A] [Group B] [Group C]

/-- If the projection of the first kernel were zero, the second
simple quotient would factor through the first one. -/
theorem map_ker_eq_top [IsSimpleGroup A] [IsSimpleGroup C]
    (f : D →* A) (g : D →* C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hne : ¬ Nonempty (A ≃* C)) : f.ker.map g = ⊤ := by
  let : (f.ker.map g).Normal := Subgroup.Normal.map (inferInstance : f.ker.Normal) g hg
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (f.ker.map g) with hbot | htop
  · exfalso
    have hker : f.ker ≤ g.ker := (Subgroup.map_eq_bot_iff (f := g) f.ker).mp hbot
    let e := QuotientGroup.quotientKerEquivOfSurjective f hf
    let q := QuotientGroup.lift f.ker g hker
    let p := q.comp e.symm.toMonoidHom
    have hp (x : D) : p (f x) = g x := by
      change q (e.symm (f x)) = g x
      have he : e (QuotientGroup.mk' f.ker x) = f x := rfl
      rw [← he, e.symm_apply_apply]
      rfl
    have hsurj : Function.Surjective p := fun z => by
      obtain ⟨x, hx⟩ := hg z
      exact ⟨f x, (hp x).trans hx⟩
    have hinj : Function.Injective p := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal p.ker with h0 | h1
      · exact (MonoidHom.ker_eq_bot_iff p).mp h0
      · obtain ⟨z, hz⟩ := exists_ne (1 : C)
        obtain ⟨a, rfl⟩ := hsurj z
        exact (hz (by
          have h : a ∈ p.ker := by rw [h1]; trivial
          exact h)).elim
    exact hne ⟨MulEquiv.ofBijective p ⟨hinj, hsurj⟩⟩
  · exact htop

/-- Each element of the third quotient has a preimage in the kernels of
both other projections. The input consists of the actual projections from
the common subgroup, so this applies to subdirect rather than assumed
direct-product images. -/
theorem third_projection_surjective_on_common_kernel
    [IsSimpleGroup A] [IsSimpleGroup B] [IsSimpleGroup C] [Group.IsPerfect C]
    (f : D →* A) (g : D →* B) (h : D →* C)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hh : Function.Surjective h)
    (hA : ¬ Nonempty (A ≃* C)) (hB : ¬ Nonempty (B ≃* C)) :
    Function.Surjective (h.comp (f.ker ⊓ g.ker).subtype) := by
  have hF := map_ker_eq_top f h hf hh hA
  have hG := map_ker_eq_top g h hg hh hB
  have hmap : (f.ker ⊓ g.ker).map h = ⊤ := by
    apply top_unique
    calc
      ⊤ = ⁅f.ker.map h, g.ker.map h⁆ := by
        rw [hF, hG, ← commutator_def, Group.IsPerfect.commutator_eq_top]
      _ = (⁅f.ker, g.ker⁆).map h := (Subgroup.map_commutator f.ker g.ker h).symm
      _ ≤ (f.ker ⊓ g.ker).map h := Subgroup.map_mono (Subgroup.commutator_le_inf f.ker g.ker)
  intro x
  have hx : x ∈ (f.ker ⊓ g.ker).map h := by rw [hmap]; trivial
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨⟨y, hy⟩, rfl⟩

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
