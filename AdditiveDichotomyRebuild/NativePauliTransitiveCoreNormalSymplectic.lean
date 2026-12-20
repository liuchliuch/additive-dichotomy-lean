import AdditiveDichotomyRebuild.NativePauliTransitiveCoreRestriction
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-! An odd-degree constituent of a binary symplectic normal subgroup
forces the subgroup to be elementary abelian. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module CFSG.LocalAnalysis.ComponentInitial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
local notation "GL₂" => LinearMap.GeneralLinearGroup (ZMod 2) V
local notation "End₂" => Module.End (ZMod 2) V

private theorem involutive_of_bilin_diagonal_zero {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {t : GL₂} (ht : t ∈ bilinIsometryGroup B)
    (hz : ∀ x, B x (t.val x) = 0) : t^2 = 1 := by
  let A := B.compRight t.val
  have hA : A.IsAlt := hz
  have hself (x y : V) : B (t.val x) y = B x (t.val y) := by
    have hsym (x y : V) : B x y = B y x := by
      rw [← hB.neg_eq]
      exact CharTwo.neg_eq _
    rw [hsym (t.val x) y]
    change A y x = A x y
    rw [← hA.neg_eq]
    exact CharTwo.neg_eq _
  apply Units.ext
  ext x
  apply sub_eq_zero.mp
  apply hnd.1
  intro y
  change B (t.val (t.val x) - x) y = 0
  rw [map_sub, LinearMap.sub_apply, hself, mem_bilinIsometryGroup.mp ht, sub_self]

variable [FiniteDimensional (ZMod 2) V]

private theorem orbitSpan_isotropic_of_odd {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) {U T : Subgroup GL₂} (hTU : T ≤ U) (hTn : (T.subgroupOf U).Normal)
    (hU : U ≤ bilinIsometryGroup B)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ U, (g : End₂) x = y)
    {x : V} (hx : x ≠ 0) (hodd : Odd (finrank (ZMod 2) (orbitSpan T x))) :
    ∀ u ∈ orbitSpan T x, ∀ v ∈ orbitSpan T x, B u v = 0 := by
  let W := orbitSpan T x
  let C := B.restrict W
  let R := C.ker.map W.subtype
  have hC : C.IsAlt := fun x => hB x.val
  have hRC (u : V) : u ∈ R ↔ ∃ hu : u ∈ W, ∀ v ∈ W, B u v = 0 := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w.property, fun v hv => ?_⟩
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hw) ⟨v,hv⟩
    · rintro ⟨hu, h⟩
      refine ⟨⟨u,hu⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      ext v
      exact h v.val v.property
  have hR : R ≤ W := fun u hu => ((hRC u).mp hu).choose
  have hRne : R ≠ ⊥ := by
    intro hbot
    have hker : C.ker = ⊥ := by
      apply eq_bot_iff.mpr
      intro w hw
      have hmem : w.val ∈ R := ⟨w, hw, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      rw [Submodule.mem_bot]
      exact Subtype.ext hmem
    have hl : C.SeparatingLeft := LinearMap.separatingLeft_iff_ker_eq_bot.mpr hker
    have hnd : C.Nondegenerate := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft hl
    exact (Nat.not_even_iff_odd.mpr hodd) (hC.even_finrank hnd)
  have hstable : OrbitStable T R := by
    intro t ht u hu
    obtain ⟨huW, hu0⟩ := (hRC u).mp hu
    refine (hRC (t.val u)).mpr ⟨orbitSpan_stable T x t ht u huW, fun v hv => ?_⟩
    have hh := mem_bilinIsometryGroup.mp (hU (hTU ht)) u ((t⁻¹ : GL₂).val v)
    change B (t.val u) (t.val ((t⁻¹ : GL₂).val v)) = B u ((t⁻¹ : GL₂).val v) at hh
    rw [show t.val ((t⁻¹ : GL₂).val v) = v from t.toLinearEquiv.apply_symm_apply v] at hh
    exact hh.trans (hu0 _ (orbitSpan_stable T x t⁻¹ (T.inv_mem ht) v hv))
  have hr := (orbitSpan_simple_of_transitive hTU hTn htrans hx hstable hR).resolve_left hRne
  intro u hu v hv
  exact ((hRC u).mp (hr.symm ▸ hu)).2 v hv

/-- A transitive binary symplectic normalizer cannot have an odd-dimensional
simple constituent unless the normalized subgroup is abelian. -/
theorem normal_subgroup_commutative_of_odd_orbitSpan
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate)
    {U T : Subgroup GL₂} (hTU : T ≤ U) (hTn : (T.subgroupOf U).Normal)
    (hU : U ≤ bilinIsometryGroup B)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ U, (g : End₂) x = y)
    {x : V} (hx : x ≠ 0) (hodd : Odd (finrank (ZMod 2) (orbitSpan T x))) :
    ∀ a ∈ T, ∀ b ∈ T, a*b = b*a := by
  have ht (t : GL₂) (ht : t ∈ T) : t = t⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_two]
    apply involutive_of_bilin_diagonal_zero hB hnd (hU (hTU ht))
    intro y
    by_cases hy : y = 0
    · rw [hy, map_zero]
      exact LinearMap.zero_apply _
    have hyodd : Odd (finrank (ZMod 2) (orbitSpan T y)) := by
      rw [finrank_orbitSpan_eq_of_transitive hTU hTn htrans hy hx]
      exact hodd
    exact orbitSpan_isotropic_of_odd hB hTU hTn hU htrans hy hyodd y (mem_orbitSpan T y)
      (t.val y) (orbitSpan_stable T y t ht y (mem_orbitSpan T y))
  intro a ha b hb
  calc
    a*b = (a*b)⁻¹ := ht _ (T.mul_mem ha hb)
    _ = b*a := by rw [mul_inv_rev, ← ht b hb, ← ht a ha]

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
