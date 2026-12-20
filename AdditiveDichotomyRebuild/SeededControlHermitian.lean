import AdditiveDichotomyRebuild.SeededControlRecipe

namespace AdditiveDichotomyRebuild.SeededControlRecipe
open GateSemantics ComputationalSlicing HomogeneousPowerActivation
noncomputable section

/-- Every operation in the shared finite syntax preserves actual Hermiticity. -/
theorem hermitian {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s} {A : QubitMatrix n}
    (hS : S.conjTranspose=S) (r : SeededControlRecipe G S A) : A.conjTranspose=A := by
  induction r with
  | seed => exact hS
  | identity n => exact Matrix.conjTranspose_one
  | add _ _ ihA ihB => simp only [Matrix.conjTranspose_add, ihA, ihB]
  | scale c _ ih =>
      simp only [Matrix.conjTranspose_smul, ih, Complex.star_def, Complex.conj_ofReal]
  | bracket _ _ ihA ihB => exact TransverseControlReduction.hermitianBracket_hermitian ihA ihB
  | place p _ ih => rw [place_conjTranspose, ih]
  | nativeConjugate a _ ih =>
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ih, mul_assoc]
  | compress t z _ ih => exact computationalSlice_hermitian ih t z
  | orderedCompress p z _ ih =>
      simp only [orderedCompression, Matrix.conjTranspose_submatrix, ih]

end
end AdditiveDichotomyRebuild.SeededControlRecipe
