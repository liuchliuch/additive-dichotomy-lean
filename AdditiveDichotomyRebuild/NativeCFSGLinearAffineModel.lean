import AdditiveDichotomyRebuild.NativeCFSGLinearAffineWeights
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Realize the affine translation and scalar groups in the standard
special linear group over the binary field. -/
namespace AdditiveDichotomyRebuild.NativeCFSGLinearAffineWeights

open Matrix Module
open scoped MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def translation {F : Type} [Field F] [Algebra (ZMod 2) F] (a : F) :
    (ZMod 2 × F) ≃ₗ[ZMod 2] (ZMod 2 × F) where
  toFun x := (x.1, x.2 + x.1 • a)
  invFun x := (x.1, x.2 - x.1 • a)
  map_add' x y := Prod.ext rfl (by
    change (x.2+y.2) + (x.1+y.1) • a = (x.2+x.1 • a) + (y.2+y.1 • a)
    rw [add_smul]
    abel)
  map_smul' r x := Prod.ext rfl (by
    change r • x.2 + (r * x.1) • a = r • (x.2 + x.1 • a)
    rw [smul_add, mul_smul])
  left_inv x := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv x := Prod.ext rfl (sub_add_cancel _ _)

private def translations {F : Type} [Field F] [Algebra (ZMod 2) F] :
    Multiplicative F →* ((ZMod 2 × F) ≃ₗ[ZMod 2] (ZMod 2 × F)) where
  toFun a := translation a.toAdd
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact Prod.ext rfl (by change x.2 + x.1 • (0:F) = x.2; rw [smul_zero, add_zero])
  map_mul' a b := by
    apply LinearEquiv.ext
    intro x
    refine Prod.ext rfl ?_
    change x.2 + x.1 • (a.toAdd+b.toAdd) = x.2 + x.1 • b.toAdd + x.1 • a.toAdd
    rw [smul_add]
    abel

private def dilation {F : Type} [Field F] [Algebra (ZMod 2) F] (r : Fˣ) :
    (ZMod 2 × F) ≃ₗ[ZMod 2] (ZMod 2 × F) where
  toFun x := (x.1, (↑r⁻¹:F) * x.2)
  invFun x := (x.1, (↑r:F) * x.2)
  map_add' x y := Prod.ext rfl (mul_add _ _ _)
  map_smul' s x := Prod.ext rfl (by
    change (↑r⁻¹:F) * (s • x.2) = s • ((↑r⁻¹:F) * x.2)
    rw [Algebra.smul_def, Algebra.smul_def]
    ring)
  left_inv x := Prod.ext rfl (by
    change (r:F) * ((↑r⁻¹:F) * x.2) = x.2
    rw [← mul_assoc, Units.mul_inv, one_mul])
  right_inv x := Prod.ext rfl (by
    change (↑r⁻¹:F) * ((r:F) * x.2) = x.2
    rw [← mul_assoc, Units.inv_mul, one_mul])

private theorem translation_mul_dilation {F : Type} [Field F] [Algebra (ZMod 2) F]
    (r : Fˣ) (a : F) : translation a * dilation r = dilation r * translation ((r:F)*a) := by
  apply LinearEquiv.ext
  intro x
  refine Prod.ext rfl ?_
  change (↑r⁻¹:F) * x.2 + x.1 • a = (↑r⁻¹:F) * (x.2 + x.1 • ((r:F)*a))
  rw [mul_add, Algebra.smul_def, Algebra.smul_def]
  congr 1
  calc
    algebraMap (ZMod 2) F x.1 * a =
        ((↑r⁻¹:F) * (r:F)) * (algebraMap (ZMod 2) F x.1 * a) := by rw [Units.inv_mul, one_mul]
    _ = _ := by ring

private theorem translation_one_ne_one {F : Type} [Field F] [Algebra (ZMod 2) F] :
    translation (1:F) ≠ (1 : (ZMod 2 × F) ≃ₗ[ZMod 2] (ZMod 2 × F)) := by
  intro h
  have he := congrArg (fun f : (ZMod 2 × F) ≃ₗ[ZMod 2] (ZMod 2 × F) => (f (1,0)).2) h
  change (0:F) + (1 : ZMod 2) • (1:F) = 0 at he
  simp only [zero_add,one_smul,one_ne_zero] at he

private def binarySLtoGL (n : ℕ) : SL(n, ZMod 2) ≃* GL (Fin n) (ZMod 2) :=
  MulEquiv.ofBijective SpecialLinearGroup.toGL ⟨SpecialLinearGroup.toGL_injective, by
    intro g
    have h : g.det = 1 := by
      apply Units.ext
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (g.det : ZMod 2) with h | h
      · exact (g.det.ne_zero h).elim
      · exact h
    have hd : g.val.det = 1 := congrArg Units.val h
    exact ⟨⟨g.val,hd⟩, Units.ext rfl⟩⟩

theorem binary_special_linear_finrank_lower {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {m : ℕ} (hm : 0 < m) (hK : (2 : K) ≠ 0)
    (σ : SL(m+1, ZMod 2) →* Module.End K V) (hσ : Function.Injective σ) :
    (2:ℕ)^m-1 ≤ finrank K V := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 m
  have hd : finrank (ZMod 2) (ZMod 2 × F) = m+1 := by
    rw [Module.finrank_prod, Module.finrank_self, GaloisField.finrank 2 hm.ne', Nat.add_comm]
  let b := Module.finBasisOfFinrankEq (ZMod 2) (ZMod 2 × F) hd
  let e : ((ZMod 2 × F) ≃ₗ[ZMod 2] (ZMod 2 × F)) ≃* SL(m+1,ZMod 2) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).symm.trans
      ((Matrix.GeneralLinearGroup.toLin' b).symm.trans (binarySLtoGL _).symm)
  have hT (r : Fˣ) (a : F) :
      (e.toMonoidHom.comp translations) (Multiplicative.ofAdd a) * e (dilation r) =
        e (dilation r) * (e.toMonoidHom.comp translations) (Multiplicative.ofAdd ((r : F)*a)) := by
    exact (map_mul e _ _).symm.trans ((congrArg e (translation_mul_dilation r a)).trans (map_mul e _ _))
  have ht : (e.toMonoidHom.comp translations) (Multiplicative.ofAdd (1:F)) ≠ 1 := by
    intro h
    exact translation_one_ne_one (e.injective (h.trans e.map_one.symm))
  have h := affine_finrank_lower hK (e.toMonoidHom.comp translations) (fun r => e (dilation r)) hT ht σ hσ
  rwa [GaloisField.card 2 m hm.ne'] at h

end
end AdditiveDichotomyRebuild.NativeCFSGLinearAffineWeights
