import AdditiveDichotomyRebuild.NativeTetrahedralBinaryGroup
import AdditiveDichotomyRebuild.FiniteCharacterAsymptotics
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! Twelve explicit elements of the actual collective tetrahedral group
give independent matrices from width four onward. The one-qubit trace
pairings are checked over Gaussian integers, before taking tensor powers. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics PauliSamplingCoordinates UnarySymmetryGroups TensorFrameReflection
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Index := Fin 4 × Fin 3
private abbrev GMat := Matrix Bit Bit GaussianInt

private def halfX : binaryTetrahedralGroup :=
  ⟨tetrahedralHalfTurn 1, Subgroup.subset_closure (by simp [binaryTetrahedralGenerators])⟩

private def halfZ : binaryTetrahedralGroup :=
  ⟨tetrahedralHalfTurn 3, Subgroup.subset_closure (by simp [binaryTetrahedralGenerators])⟩

private def turn : binaryTetrahedralGroup :=
  ⟨tetrahedralThirdTurn, Subgroup.subset_closure (by simp [binaryTetrahedralGenerators])⟩

private def representatives (i : Index) : binaryTetrahedralGroup :=
  (![1, halfX, halfX * halfZ, halfZ] : Fin 4 → binaryTetrahedralGroup) i.1 * turn ^ i.2.val

private def unaryRep (i : Index) : UnaryMatrix := matrix (representatives i).val

private def gi : GaussianInt := ⟨0, 1⟩
private def gx : GMat := !![0, gi; gi, 0]
private def gz : GMat := !![gi, 0; 0, -gi]
private def gr : GMat := 1 - gx - gx * gz - gz

private def gaussianRep (i : Index) : GMat :=
  ((2 : GaussianInt) ^ (2 - i.2.val)) •
    ((![1, gx, gx * gz, gz] : Fin 4 → GMat) i.1 * gr ^ i.2.val)

private def gaussianMap : GMat →+* UnaryMatrix where
  toFun A := A.map GaussianInt.toComplex
  map_zero' := by ext; simp
  map_one' := Matrix.map_one _ (map_zero _) (map_one _)
  map_add' _ _ := by ext; simp
  map_mul' _ _ := Matrix.map_mul

private theorem gaussianMap_smul (z : GaussianInt) (A : GMat) :
    gaussianMap (z • A) = GaussianInt.toComplex z • gaussianMap A := by
  ext y x
  exact map_mul GaussianInt.toComplex z (A y x)

private theorem gaussianMap_gx : gaussianMap gx = matrix halfX.val := by
  change gaussianMap gx = Complex.I • unaryPauli 1
  ext y x
  fin_cases y <;> fin_cases x <;>
    simp [gaussianMap, gx, gi, GaussianInt.toComplex_def', unaryPauli, pauliX]

private theorem gaussianMap_gz : gaussianMap gz = matrix halfZ.val := by
  change gaussianMap gz = Complex.I • unaryPauli 3
  ext y x
  fin_cases y <;> fin_cases x <;>
    simp [gaussianMap, gz, gi, GaussianInt.toComplex_def', unaryPauli, pauliZ]

private theorem gaussianMap_gr : gaussianMap gr = (2 : ℂ) • matrix turn.val := by
  rw [gr, map_sub, map_sub, map_sub, map_one, map_mul, gaussianMap_gx, gaussianMap_gz]
  change (1 : UnaryMatrix) - Complex.I • pauliX -
    (Complex.I • pauliX) * (Complex.I • pauliZ) - Complex.I • pauliZ = (2 : ℂ) • rotation
  have hxy : (Complex.I • pauliX) * (Complex.I • pauliZ) = Complex.I • pauliY := by
    ext y x
    fin_cases y <;> fin_cases x <;>
      norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
  rw [hxy, rotation, smul_smul]
  norm_num
  module

private theorem gaussianMap_rep (i : Index) :
    gaussianMap (gaussianRep i) = (4 : ℂ) • unaryRep i := by
  rcases i with ⟨a,j⟩
  have hq : gaussianMap ((![1, gx, gx * gz, gz] : Fin 4 → GMat) a) =
      matrix ((![1, halfX, halfX * halfZ, halfZ] : Fin 4 → binaryTetrahedralGroup) a).val := by
    fin_cases a <;> simp [gaussianMap_gx, gaussianMap_gz, matrix_one, matrix_mul]
  unfold gaussianRep
  simp only [gaussianMap_smul, map_mul, map_pow, gaussianMap_gr, hq]
  simp only [map_ofNat, smul_pow, Matrix.mul_smul, smul_smul]
  have hj : (2 : ℂ) ^ (2 - j.val) * (2 : ℂ) ^ j.val = 4 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : j.val ≤ 2)]
    norm_num
  rw [hj]
  congr 1

private def gaussianPair (i j : Index) : GaussianInt :=
  Matrix.trace ((gaussianRep i).conjTranspose * gaussianRep j)

private theorem gaussianPair_offDiag : ∀ (i j : Index), i ≠ j →
    gaussianPair i j = 0 ∨ gaussianPair i j = 16 ∨ gaussianPair i j = -16 := by
  decide +kernel

private theorem unary_trace_pair {i j : Index} (hij : i ≠ j) :
    ‖Matrix.trace ((unaryRep i).conjTranspose * unaryRep j)‖ ≤ 1 := by
  have htrace (A : GMat) : GaussianInt.toComplex (Matrix.trace A) =
      Matrix.trace (gaussianMap A) := by
    simp [Matrix.trace, gaussianMap, Matrix.diag]
  have hstar (A : GMat) : gaussianMap A.conjTranspose = (gaussianMap A).conjTranspose := by
    ext y x
    exact GaussianInt.toComplex_star (A x y)
  have hval := htrace ((gaussianRep i).conjTranspose * gaussianRep j)
  rw [map_mul, hstar, gaussianMap_rep, gaussianMap_rep, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul] at hval
  change GaussianInt.toComplex (gaussianPair i j) =
    star (4 : ℂ) * (4 * Matrix.trace ((unaryRep i).conjTranspose * unaryRep j)) at hval
  have hscaled : GaussianInt.toComplex (gaussianPair i j) =
      16 * Matrix.trace ((unaryRep i).conjTranspose * unaryRep j) := by
    simpa [← mul_assoc, show (4 : ℂ) * 4 = 16 by norm_num] using hval
  rcases gaussianPair_offDiag i j hij with h | h | h
  · rw [h, map_zero] at hscaled
    rw [((mul_eq_zero.mp hscaled.symm).resolve_left (by norm_num)), norm_zero]
    norm_num
  · have h' : Matrix.trace ((unaryRep i).conjTranspose * unaryRep j) = 1 := by
      rw [h, map_ofNat] at hscaled
      linear_combination (-1 / 16 : ℂ) * hscaled
    rw [h', norm_one]
  · have h' : Matrix.trace ((unaryRep i).conjTranspose * unaryRep j) = -1 := by
      rw [h, map_neg, map_ofNat] at hscaled
      linear_combination (-1 / 16 : ℂ) * hscaled
    rw [h', norm_neg, norm_one]

private def collectiveRep (n : ℕ) (i : Index) : QubitMatrix n :=
  collectiveTetrahedral n (representatives i)

private def gram (n : ℕ) : Matrix Index Index ℂ := fun i j =>
  Matrix.trace ((collectiveRep n i).conjTranspose * collectiveRep n j)

private theorem gram_eq (n : ℕ) (i j : Index) : gram n i j =
    (Matrix.trace ((unaryRep i).conjTranspose * unaryRep j)) ^ n := by
  change Matrix.trace ((tensorPower (unaryRep i) n).conjTranspose * tensorPower (unaryRep j) n) = _
  rw [← tensorPower_conjTranspose, ← tensorPower_mul, FiniteCharacterAsymptotics.trace_tensorPower]

private theorem gram_det_ne_zero (n : ℕ) (hn : 4 ≤ n) : (gram n).det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have hdiag : ‖gram n i i‖ = (2 : ℝ) ^ n := by
    rw [gram_eq]
    unfold unaryRep
    rw [(matrix_unitary (representatives i).val).1, Matrix.trace_one, Fintype.card_fin]
    norm_num
  rw [hdiag]
  calc
    ∑ j ∈ Finset.univ.erase i, ‖gram n i j‖ ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [gram_eq, norm_pow]
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (unary_trace_pair
        (Finset.mem_erase.mp hj).1.symm) n
    _ = 11 := by
      simp [Finset.card_erase_of_mem, Fintype.card_prod]
    _ < (2 : ℝ) ^ n := by
      calc
        11 < (2 : ℝ) ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn

private theorem independent_collectiveRep (n : ℕ) (hn : 4 ≤ n) :
    LinearIndependent ℂ (collectiveRep n) := by
  rw [Fintype.linearIndependent_iff]
  intro z hz i
  have hzero : gram n *ᵥ z = 0 := by
    ext j
    have h := congrArg (fun A : QubitMatrix n =>
      Matrix.trace ((collectiveRep n j).conjTranspose * A)) hz
    simpa only [Matrix.mulVec, dotProduct, gram, Pi.zero_apply, Matrix.mul_sum,
      Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_comm,
      mul_zero, Matrix.trace_zero] using h
  have h := Matrix.mulVec_injective_of_det_ne_zero (gram_det_ne_zero n hn)
    (hzero.trans (Matrix.mulVec_zero _).symm)
  exact congrFun h i

/-- A lower bound on the actual gauge part of a sufficiently large odd
block, available independently of the classification of the core. -/
theorem gaugeSpan_finrank_ge_twelve (n : ℕ) (hn : 4 ≤ n) :
    12 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (collectiveTetrahedral n))) := by
  let S := Submodule.span ℂ (Set.range (collectiveTetrahedral n))
  let v : Index → S := fun i => ⟨collectiveRep n i, Submodule.subset_span ⟨_,rfl⟩⟩
  have hv : LinearIndependent ℂ v :=
    LinearIndependent.of_comp S.subtype (independent_collectiveRep n hn)
  simpa [Fintype.card_prod] using hv.fintype_card_le_finrank

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
