import AdditiveDichotomyRebuild.Reconstruction.NormalOrbitSpan
import CFSG.LocalAnalysis.SignalizerFunctor.LinearInvariantActions
import CFSG.Quasithin.SteinbergCGA7ListedActorSupport
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! Low-dimensional binary constituents have trivial perfect-group action. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module NormalInvariantTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]

/-- A nontrivial perfect normal subgroup of a faithful irreducible binary
linear group has no simple constituent of degree at most two. -/
theorem two_lt_finrank_simple_invariant_of_perfect
    (ρ : G →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ)
    (hI : IsSimpleInvariant ρ (⊤ : Subgroup G) (⊤ : Submodule (ZMod 2) V))
    (N : Subgroup G) [N.Normal] [Group.IsPerfect N] (hN : N ≠ ⊥)
    {P : Submodule (ZMod 2) V} (hP : IsSimpleInvariant ρ N P) :
    2 < finrank (ZMod 2) P := by
  by_contra! hd
  have hpos : 0 < finrank (ZMod 2) P := by
    by_contra! hz
    exact hP.2.1 (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz))
  have hfix (n : N) (x : V) (hx : x ∈ P) : ρ n.val x = x := by
    by_cases he : finrank (ZMod 2) P = 2
    · let stable (a : N) (v : V) (hv : v ∈ P) := hP.1 a.val a.property v hv
      let r := CFSG.SignalizerFunctor.Helpers.invariantLinearRestriction
        (ρ.comp N.subtype) P stable
      obtain ⟨e⟩ := CFSG.Quasithin.SteinbergCG.nonempty_mulEquiv_perm_three he
      let : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
      let : Group.IsSolvable (P ≃ₗ[ZMod 2] P) :=
        Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
      let : Group.IsPerfect r.range := Group.IsPerfect.range r
      have hs : Subsingleton r.range := not_nontrivial_iff_subsingleton.mp
        (fun h => @Group.IsPerfect.not_isSolvable _ _ h inferInstance inferInstance)
      have hr : r n = 1 := congrArg Subtype.val (hs.elim (⟨r n,⟨n,rfl⟩⟩ : r.range) 1)
      have happ := CFSG.SignalizerFunctor.Helpers.invariant_linear_restriction_apply
        (ρ.comp N.subtype) P stable n ⟨x,hx⟩
      change ((r n ⟨x,hx⟩ : P) : V) = ρ n.val x at happ
      rw [hr] at happ
      exact happ.symm
    · by_cases hz : x = 0
      · simp [hz]
      let y : P := ⟨x,hx⟩
      have hy : y ≠ 0 := fun h => hz (congrArg Subtype.val h)
      have hdim : finrank (ZMod 2) P = 1 := by omega
      have hmem := hP.1 n.val n.property x hx
      obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' y hy).mp hdim ⟨ρ n.val x,hmem⟩
      have hc' : c • x = ρ n.val x := congrArg Subtype.val hc
      rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
      · exact (hz ((ρ n.val).injective (by simpa using hc'.symm))).elim
      · simpa using hc'.symm
  have hnormal (a b : G) (hb : b ∈ N) : a * b * a⁻¹ ∈ N :=
    Subgroup.Normal.conj_mem inferInstance b hb a
  have ho := (normal_simple_orbit_spans ρ N hnormal hI P hP).2
  apply hN
  apply eq_bot_iff.mpr
  intro n hn
  rw [Subgroup.mem_bot]
  let F := ((ρ n).toLinearMap - (LinearMap.id : V →ₗ[ZMod 2] V)).ker
  have hle (a : G) : translate ρ a P ≤ F := by
    rintro _ ⟨x,hx,rfl⟩
    have hmem : a⁻¹ * n * a ∈ N := by simpa using hnormal a⁻¹ n hn
    have hfix' : ρ (a⁻¹*n*a) x = x := hfix ⟨_,hmem⟩ x hx
    apply LinearMap.mem_ker.mpr
    change ρ n (ρ a x) - ρ a x = 0
    rw [sub_eq_zero, ← LinearEquiv.mul_apply, ← map_mul,
      show n*a = a*(a⁻¹*n*a) by group, map_mul, LinearEquiv.mul_apply,
      hfix']
  have htop : ⊤ ≤ F := ho ▸ iSup_le hle
  apply hρ
  ext x
  have hx := LinearMap.mem_ker.mp (htop (Submodule.mem_top : x ∈ (⊤ : Submodule (ZMod 2) V)))
  change ρ n x - x = 0 at hx
  rw [map_one]
  exact sub_eq_zero.mp hx

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
