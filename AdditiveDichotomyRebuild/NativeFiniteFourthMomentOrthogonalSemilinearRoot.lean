import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalSemilinearDataQuotient
import CFSG.ClassicalGroups.Orthogonal.Eichler

/-! Geometric orthogonal outer automorphisms send the standard
singular-plane root line to the root line of its image plane. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalSemilinearRoot

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Matrix
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {d : ℕ} (Q : QuadraticForm K (Fin d → K))
variable (g : similarityPairs Q)

theorem polar_semilinear_similarity (x y : Fin d → K) :
    polar Q (coordinateSemilinearMap g.val x) (coordinateSemilinearMap g.val y) =
      (multiplier Q g : K)*g.val.right (polar Q x y) := by
  change Q (_+_) - Q _ - Q _ = _
  rw [← map_add, multiplier_spec, multiplier_spec, multiplier_spec]
  change _ = (multiplier Q g : K)*g.val.right (Q (x+y)-Q x-Q y)
  rw [map_sub,map_sub]
  ring

/-- Conjugation of an actual long-root operator by a semilinear
similitude transports its two singular directions and rescales its
field parameter by the inverse similitude multiplier. -/
theorem semilinear_similarity_eichler
    {u w : Fin d → K} (hu : Q u = 0) (hw : Q w = 0) (huw : polar Q u w = 0)
    (t : K) (x : Fin d → K) :
    coordinateSemilinearMap g.val (eichler Q u (t • w) x) =
      eichler Q (coordinateSemilinearMap g.val u)
        (((multiplier Q g : K)⁻¹*g.val.right t) • coordinateSemilinearMap g.val w)
        (coordinateSemilinearMap g.val x) := by
  let C := coordinateSemilinearMap g.val
  let μ : Kˣ := multiplier Q g
  let a := (μ : K)⁻¹*g.val.right t
  have hCu : Q (C u) = 0 := by rw [show C u = coordinateSemilinearMap g.val u from rfl,
    multiplier_spec,hu,map_zero,mul_zero]
  have hCw : Q (C w) = 0 := by rw [show C w = coordinateSemilinearMap g.val w from rfl,
    multiplier_spec,hw,map_zero,mul_zero]
  have hP : polar Q (C u) (C w) = 0 := by
    change polar Q (coordinateSemilinearMap g.val u) (coordinateSemilinearMap g.val w) = _
    rw [polar_semilinear_similarity Q g,huw,map_zero,mul_zero]
  have hPt : polar Q u (t • w) = 0 := by rw [polar_smul_right_eq,huw,mul_zero]
  have hPa : polar Q (C u) (a • C w) = 0 := by rw [polar_smul_right_eq,hP,mul_zero]
  have hQtw : Q (t • w) = 0 := by rw [QuadraticMap.map_smul,hw,smul_zero]
  have hQaw : Q (a • C w) = 0 := by rw [QuadraticMap.map_smul,hCw,smul_zero]
  have hCoef (b : K) : ((μ : K)*g.val.right b)*a = g.val.right b*g.val.right t := by
    dsimp [a]
    field_simp [μ.ne_zero] <;> ring
  change C (eichler Q u (t • w) x) = eichler Q (C u) (a • C w) (C x)
  rw [eichler_apply hu hPt,eichler_apply hCu hPa,hQtw,hQaw,zero_mul,zero_mul,add_zero,add_zero,
    map_sub,map_add]
  have hSmul (b : K) (v : Fin d → K) : C (b • v) = g.val.right b • C v :=
    coordinateSemilinearMap_smul g.val b v
  have hxU : polar Q (C x) (C u) = (μ : K)*g.val.right (polar Q x u) :=
    polar_semilinear_similarity Q g x u
  have hxW : polar Q (C x) (C w) = (μ : K)*g.val.right (polar Q x w) :=
    polar_semilinear_similarity Q g x w
  rw [hSmul _ (t • w),hSmul _ w,hSmul _ u,polar_smul_right_eq,polar_smul_right_eq,hxU,hxW,
    smul_smul,smul_smul,mul_comm a ((μ : K)*g.val.right (polar Q x w)),
    hCoef,hCoef,map_mul]
  rw [mul_comm (g.val.right t) (g.val.right (polar Q x w))]

/-- A parameterized root matrix is transported by Axiom's literal
matrix conjugation to the parameterized root on the image plane. -/
theorem matrixConjugation_eichler
    {u w : Fin d → K} (hu : Q u = 0) (hw : Q w = 0) (huw : polar Q u w = 0)
    (t : K) :
    matrixConjugation g.val (matrixLinearIso.symm (eichler Q u (t • w))) =
      matrixLinearIso.symm (eichler Q (coordinateSemilinearMap g.val u)
        (((multiplier Q g : K)⁻¹*g.val.right t) • coordinateSemilinearMap g.val w)) := by
  apply matrixLinearIso.injective
  apply LinearEquiv.ext
  intro x
  change matrixLinearEquiv (matrixConjugation g.val (matrixLinearIso.symm (eichler Q u (t • w)))) x = _
  rw [matrixConjugation_vector]
  change coordinateSemilinearMap g.val
      ((matrixLinearIso (matrixLinearIso.symm (eichler Q u (t • w))))
        ((coordinateSemilinearMap g.val).symm x)) = _
  rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,
    semilinear_similarity_eichler Q g hu hw huw,AddEquiv.apply_symm_apply]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalSemilinearRoot
