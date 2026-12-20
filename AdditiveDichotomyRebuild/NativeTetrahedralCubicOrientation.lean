import AdditiveDichotomyRebuild.NativeTetrahedralRotationLabels
import AdditiveDichotomyRebuild.NativeCyclicWeilCanonicalCubic

/-! The actual canonical cubic and the tetrahedral rotation generate
the same collective conjugation action, with their ordinary phases specified. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics Matrix ProjectiveTower TensorFrameReflection
open NativeCanonicalWeilCenter NativeCanonicalWeilTypes NativeCyclicChargeNormalizer
open NativeTetrahedral.BlockAlignment
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem canonicalCubicUnary_eq_tetrahedralCubic_square :
    canonicalCubicUnary = cubicRotation^2 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [cubicRotation,rotation,canonicalCubicUnary,Matrix.mul_apply,Matrix.one_apply,
      Fin.sum_univ_two,pauliX,pauliY,pauliZ,Complex.mul_re,Complex.mul_im,Complex.div_re,
      Complex.div_im,Complex.normSq_apply]

/-- Exact commuting with the settled canonical cubic implies exact
commuting with the original tetrahedral collective rotation. -/
theorem commutes_collectiveRotation_of_canonicalCubic {n : ℕ} (W : AmbientGroup n)
    (h : Commute W (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)) :
    Commute W (collectiveRotationUnit n) := by
  have hW : Commute W.val (tensorPower canonicalCubicUnary n) := congrArg Units.val h.eq
  have hPow : (tensorPower canonicalCubicUnary n)^2=(-1:ℂ)^n•tensorPower rotation n := by
    rw [pow_two,←tensorPower_mul,←pow_two,canonicalCubicUnary_eq_tetrahedralCubic_square,←pow_mul]
    rw [show (2:ℕ)*2=3+1 by decide,pow_succ,cubicRotation_cube,one_mul,cubicRotation,
      ←neg_one_smul ℂ rotation,BulkMultiplicityOccurrence.tensorPower_smul]
  have hSq := (hW.pow_right 2).eq
  rw [hPow,Matrix.mul_smul,Matrix.smul_mul] at hSq
  apply Units.ext
  exact smul_right_injective (QubitMatrix n) (pow_ne_zero n (by norm_num : (-1:ℂ)≠0)) hSq

end
end AdditiveDichotomyRebuild.NativeTetrahedral
