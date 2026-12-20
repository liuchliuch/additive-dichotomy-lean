import AdditiveDichotomyRebuild.NativeTetrahedralFourOrbits

/-! The seven full-support width-four orbits are generated from products
of the placed three-wire orbits. The short multiplication table is
verified over Gaussian integers and transferred to the physical matrices. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 10000

private def fourGaussian (i : Fin 22) : Matrix (Bits 4) (Bits 4) GaussianInt :=
  ∑ p ∈ fourOrbit i, gaussianTensor p

@[simp] private theorem fourGaussian_map (i : Fin 22) :
    gaussianToComplex (fourGaussian i) = fourOrbitMatrix i := by
  simp only [fourGaussian, map_sum, gaussianToComplex_tensor, fourOrbitMatrix]

private def J : GaussianInt := ⟨0, 1⟩

theorem fourProduct_i_map : GaussianInt.toComplex J = Complex.I := by
  simp [J, GaussianInt.toComplex_def']

structure FourProductRule where
  left : Fin 22
  right : Fin 22
  terms : Fin 3 → GaussianInt × Fin 22

def fourProductRule : Fin 7 → FourProductRule :=
  ![⟨7, 10, ![(1,15), (J,11), (-J,14)]⟩,
    ⟨1, 6, ![(1,15), (1,16), (1,17)]⟩,
    ⟨1, 11, ![(1,12), (-J,18), (J,19)]⟩,
    ⟨2, 9, ![(1,14), (-J,16), (J,19)]⟩,
    ⟨4, 7, ![(1,12), (-J,16), (J,20)]⟩,
    ⟨3, 9, ![(1,11), (-J,20), (J,17)]⟩,
    ⟨1, 13, ![(1,14), (-J,21), (J,20)]⟩]

private theorem productRule_gaussian (i : Fin 7) :
    fourGaussian (fourProductRule i).left * fourGaussian (fourProductRule i).right =
      ∑ j, ((fourProductRule i).terms j).1 • fourGaussian ((fourProductRule i).terms j).2 := by
  fin_cases i <;> exact gaussianChecked (by decide +kernel)

theorem fourProductRule_complex (i : Fin 7) :
    fourOrbitMatrix (fourProductRule i).left * fourOrbitMatrix (fourProductRule i).right =
      ∑ j, GaussianInt.toComplex ((fourProductRule i).terms j).1 •
        fourOrbitMatrix ((fourProductRule i).terms j).2 := by
  simpa only [map_mul, map_sum, gaussianToComplex_smul, fourGaussian_map] using
    congrArg (gaussianToComplex (n := 4)) (productRule_gaussian i)

end
end AdditiveDichotomyRebuild.NativeTetrahedral
