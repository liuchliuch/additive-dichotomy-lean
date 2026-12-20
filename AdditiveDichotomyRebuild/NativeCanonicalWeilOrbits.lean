import CFSG.LinearAlgebra.LinearGroups.UnitaryTransitivity
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The three natural vector orbits of the special unitary group over four elements. -/

namespace AdditiveDichotomyRebuild.NativeCanonicalWeilOrbits

open CFSG.LinearGroups CFSG.LocalAnalysis.ComponentInitial
open scoped BigOperators

variable {p f : ℕ} {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {h : UnitaryFieldData p f K} {B : V →ₛₗ[h.bar] V →ₗ[K] K}

private theorem complementIsometry (hB : B.IsSymm) (P Q : Submodule K V)
    (hP : (B.domRestrict₁₂ P P).SeparatingLeft) (hQ : (B.domRestrict₁₂ Q Q).SeparatingLeft)
    (hd : Module.finrank K P = Module.finrank K Q) :
    ∃ e : P ≃ₗ[K] Q, ∀ u v : P, B (e u : V) (e v : V) = B (u : V) (v : V) := by
  classical
  obtain ⟨b, hb⟩ := h.exists_orthonormal_basis (hB.domRestrict P) hP
  obtain ⟨c, hc⟩ := h.exists_orthonormal_basis (hB.domRestrict Q) hQ
  let i := finCongr hd
  let e := b.equiv c i
  have he (j : Fin (Module.finrank K P)) : e (b j) = c (i j) := by simp [e]
  refine ⟨e, fun u v => ?_⟩
  have hc' : (fun j => e (b j)) ∈ orthonormalFrames (B.domRestrict₁₂ Q Q) _ := by
    refine mem_orthonormalFrames.mpr fun a b₁ => ?_
    simp only [he, hc, Equiv.apply_eq_iff_eq]
  change (B.domRestrict₁₂ Q Q) (e u) (e v) = (B.domRestrict₁₂ P P) u v
  have hu := congrArg e (b.sum_repr u)
  have hv := congrArg e (b.sum_repr v)
  simp only [map_sum, map_smul] at hu hv
  calc
    _ = (B.domRestrict₁₂ Q Q) (∑ j, b.repr u j • e (b j))
        (∑ j, b.repr v j • e (b j)) := congrArg₂ (fun a b => (B.domRestrict₁₂ Q Q) a b) hu.symm hv.symm
    _ = (B.domRestrict₁₂ P P) (∑ j, b.repr u j • b j)
        (∑ j, b.repr v j • b j) := by
      rw [sesq_sum_smul_of_mem hc', sesq_sum_smul_of_mem (mem_orthonormalFrames.mpr hb)]
    _ = _ := by rw [b.sum_repr, b.sum_repr]

private def residual (P : Submodule K V) (a : V →ₗ[K] V)
    (ha : ∀ v, v - a v ∈ P) : V →ₗ[K] P :=
  (LinearMap.id - a).codRestrict P ha

omit [FiniteDimensional K V] in
private theorem residual_apply (P : Submodule K V) (a : V →ₗ[K] V)
    (ha : ∀ v, v - a v ∈ P) (v : V) : (residual P a ha v : V) = v - a v := rfl

private theorem detCorrect (hB : B.IsSymm) (hBl : B.SeparatingLeft)
    {x y w : V} (hw : B w w = 1) (hwy : B w y = 0) (T : V →ₗ[K] V)
    (hT : ∀ u v, B (T u) (T v) = B u v) (hxy : T x = y) :
    ∃ g : sesqSpecialUnitaryGroup B, (g.val : V →ₗ[K] V) x = y := by
  obtain ⟨b, hb⟩ := h.exists_orthonormal_basis hB hBl
  have hdet := norm_det_of_isometry h b (mem_orthonormalFrames.mpr hb) hT
  let c := (LinearMap.det T)⁻¹
  have hnorm : h.bar c * c = 1 := by
    have hdet' : LinearMap.det T * h.bar (LinearMap.det T) = 1 := hdet
    rw [mul_comm] at hdet'
    simp only [c, map_inv₀, ← mul_inv, hdet', inv_one]
  let R := LinearMap.transvection (B w) ((c - 1) • w)
  have hR (u v : V) : B (R u) (R v) = B u v := by
    simp only [R, LinearMap.transvection.apply, map_add, map_smulₛₗ,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw, map_sub, map_one,
      ← hB.eq w u]
    linear_combination (h.bar (B w u) * B w v) * hnorm
  have hdetR : LinearMap.det R = c := by
    simp [R, map_smul, hw]
  have hRy : R y = y := by simp [R, LinearMap.transvection.apply, hwy]
  have hRT (u v : V) : B ((R ∘ₗ T) u) ((R ∘ₗ T) v) = B u v :=
    (hR (T u) (T v)).trans (hT u v)
  let U := isometryUnit hBl hRT
  have hval : (U.val : V →ₗ[K] V) = R ∘ₗ T := coe_isometryUnit hBl hRT
  refine ⟨⟨U.val, mem_sesqSpecialUnitaryGroup.mpr ⟨U.property, ?_⟩⟩, ?_⟩
  · rw [hval, LinearMap.det_comp, hdetR]
    exact inv_mul_cancel₀ (fun hz => by simp [hz, UnitaryFieldData.norm] at hdet)
  · change (U.val : V →ₗ[K] V) x = y
    rw [hval, LinearMap.comp_apply, hxy, hRy]

/-- Any two unit vectors are conjugate by a determinant-one isometry. -/
theorem exists_specialUnitary_map_norm_one (hB : B.IsSymm) (hBl : B.SeparatingLeft)
    (hn : 2 ≤ Module.finrank K V) {x y : V} (hx : B x x = 1) (hy : B y y = 1) :
    ∃ g : sesqSpecialUnitaryGroup B, (g.val : V →ₗ[K] V) x = y := by
  obtain ⟨hX, hdX⟩ := separatingLeft_ker_of_norm_one h hB hBl hx
  obtain ⟨hY, hdY⟩ := separatingLeft_ker_of_norm_one h hB hBl hy
  obtain ⟨e, he⟩ := complementIsometry hB _ _ hX hY (by omega)
  let a := (B x).smulRight x
  have ha (v : V) : v - a v ∈ (B x).ker := by
    simp [a, map_sub, map_smul, hx]
  let r := residual (B x).ker a ha
  let T := (B x).smulRight y + (B y).ker.subtype.comp (e.toLinearMap.comp r)
  have hdecomp (v : V) : B x v • x + (r v : V) = v := by
    rw [residual_apply]
    change B x v • x + (v - B x v • x) = v
    abel
  have hform {z : V} (hz : B z z = 1) (c d : K) (u v : (B z).ker) :
      B (c • z + u) (d • z + v) = h.bar c * d + B (u : V) v := by
    have hzu : B z (u : V) = 0 := u.property
    have hzv : B z (v : V) = 0 := v.property
    have huz : B (u : V) z = 0 := by rw [← hB.eq z u, hzu, map_zero]
    simp [map_add, map_smulₛₗ, map_smul, smul_eq_mul, hz, hzv, huz, mul_comm]
  have hT (u v : V) : B (T u) (T v) = B u v := by
    change B (B x u • y + (e (r u) : V)) (B x v • y + (e (r v) : V)) = B u v
    rw [hform hy, he, ← hform hx, hdecomp, hdecomp]
  have hrx : r x = 0 := by
    apply Subtype.ext
    rw [residual_apply]
    simp [a, hx]
  have hxy : T x = y := by
    change B x x • y + (e (r x) : V) = y
    simp [hx, hrx]
  obtain ⟨w, hw, hyw⟩ := exists_norm_one_perp_of_norm_one h hB hBl hn hy
  exact detCorrect hB hBl hw (by rw [← hB.eq y w, hyw, map_zero]) T hT hxy

/-- Any two nonzero isotropic vectors are conjugate by a determinant-one isometry. -/
theorem exists_specialUnitary_map_isotropic (hB : B.IsSymm) (hBl : B.SeparatingLeft)
    (hn : 3 ≤ Module.finrank K V) {x y : V} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : B x x = 0) (hy : B y y = 0) :
    ∃ g : sesqSpecialUnitaryGroup B, (g.val : V →ₗ[K] V) x = y := by
  obtain ⟨⟨x', hxx', hx'⟩, hsX⟩ := hermitian_hyperbolic_splitting h hB hBl hx0 hx
  obtain ⟨⟨y', hyy', hy'⟩, hsY⟩ := hermitian_hyperbolic_splitting h hB hBl hy0 hy
  obtain ⟨-, -, -, hX, hdX⟩ := hsX x' hxx' hx'
  obtain ⟨-, -, -, hY, hdY⟩ := hsY y' hyy' hy'
  let X := (Submodule.span K {x, x'}).orthogonalBilin B
  let Y := (Submodule.span K {y, y'}).orthogonalBilin B
  obtain ⟨e, he⟩ := complementIsometry hB X Y hX hY (hdX.trans hdY.symm)
  have hx'x : B x' x = 1 := by rw [← hB.eq x x', hxx', map_one]
  let a := (B x').smulRight x + (B x).smulRight x'
  have ha (v : V) : v - a v ∈ X := by
    rw [show X = (Submodule.span K {x, x'}).orthogonalBilin B from rfl,
      Submodule.mem_orthogonalBilin]
    intro z hz
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hz
    simp only [a, LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smulₛₗ,
      LinearMap.smul_apply, map_sub, smul_eq_mul, hx, hxx', hx'x, hx',
      RingHom.id_apply]
    ring
  let r := residual X a ha
  let T := (B x').smulRight y + (B x).smulRight y' + Y.subtype.comp (e.toLinearMap.comp r)
  have hdecomp (v : V) : (B x' v • x + B x v • x') + (r v : V) = v := by
    rw [residual_apply]
    change (B x' v • x + B x v • x') + (v - (B x' v • x + B x v • x')) = v
    abel
  have hform {z z' : V} (hz : B z z = 0) (hz' : B z' z' = 0) (hzz' : B z z' = 1)
      (c d s t : K) (u v : (Submodule.span K {z, z'}).orthogonalBilin B) :
      B ((c • z + d • z') + u) ((s • z + t • z') + v) =
        h.bar c * t + h.bar d * s + B (u : V) v := by
    have hz'z : B z' z = 1 := by rw [← hB.eq z z', hzz', map_one]
    have hzp : z ∈ Submodule.span K {z, z'} := Submodule.subset_span (by simp)
    have hz'p : z' ∈ Submodule.span K {z, z'} := Submodule.subset_span (by simp)
    have hzu : B z (u : V) = 0 := Submodule.mem_orthogonalBilin.mp u.property z hzp
    have hz'u : B z' (u : V) = 0 := Submodule.mem_orthogonalBilin.mp u.property z' hz'p
    have hzv : B z (v : V) = 0 := Submodule.mem_orthogonalBilin.mp v.property z hzp
    have hz'v : B z' (v : V) = 0 := Submodule.mem_orthogonalBilin.mp v.property z' hz'p
    have huz : B (u : V) z = 0 := by rw [← hB.eq z u, hzu, map_zero]
    have huz' : B (u : V) z' = 0 := by rw [← hB.eq z' u, hz'u, map_zero]
    simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hz, hz', hzz', hz'z, hzv, hz'v, huz, huz', RingHom.id_apply]
    ring
  have hT (u v : V) : B (T u) (T v) = B u v := by
    change B ((B x' u • y + B x u • y') + (e (r u) : V))
      ((B x' v • y + B x v • y') + (e (r v) : V)) = B u v
    rw [hform hy hy' hyy', he, ← hform hx hx' hxx', hdecomp, hdecomp]
  have hrx : r x = 0 := by
    apply Subtype.ext
    rw [residual_apply]
    simp [a, hx, hx'x]
  have hxy : T x = y := by
    change B x' x • y + B x x • y' + (e (r x) : V) = y
    simp [hx, hx'x, hrx]
  obtain ⟨w, hw, hyw⟩ := exists_norm_one_perp_of_isotropic h hB hBl hn hy0 hy
  exact detCorrect hB hBl hw (by rw [← hB.eq y w, hyw, map_zero]) T hT hxy

end AdditiveDichotomyRebuild.NativeCanonicalWeilOrbits
