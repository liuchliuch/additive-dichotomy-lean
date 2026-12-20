import AdditiveDichotomyRebuild.NativeMatrixFormFixedGram
import AdditiveDichotomyRebuild.NativeMatrixJordanDiagonal

/-! Diagonal normalization of the ordinary symmetric matrix Jordan space. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeExtraspecialOperatorBasis
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "A" => Matrix ι ι ℂ
local notation "Sym" => formFixedMatrices (1 : MatUnit ι)
local notation "E" => jordanMatrixUnit

private theorem mem_formFixed_identity (M : A) : M ∈ Sym ↔ M.transpose = M := by
  rw [mem_formFixedMatrices, formAdjoint_apply]
  simp

/-- The displayed diagonal matrix unit as an element of the symmetric
Jordan space. -/
def symmetricJordanDiagonalUnit (i : ι) : Sym :=
  ⟨E i i, (mem_formFixed_identity _).mpr (by
    simp only [jordanMatrixUnit, Matrix.transpose_single])⟩

private def symmetricJordanPairUnit (i j : ι) : Sym :=
  ⟨E i j + E j i, (mem_formFixed_identity _).mpr (by
    simp only [jordanMatrixUnit, Matrix.transpose_add, Matrix.transpose_single, add_comm])⟩

local notation "D₀" => symmetricJordanDiagonalUnit
local notation "S" => symmetricJordanPairUnit

private theorem symmetricJordanPair_swap (i j : ι) : (S i j : Sym) = S j i := by
  apply Subtype.ext
  exact add_comm (E i j) (E j i)

private theorem symmetricJordanPair_diag (i : ι) : (S i i : Sym) = (2:ℂ) • D₀ i := by
  apply Subtype.ext
  change E i i+E i i = (2:ℂ) • E i i
  rw [two_smul]

private theorem symmetricJordan_diag_pair {i j : ι} (hij : i ≠ j) :
    formFixedJordan 1 (D₀ i) (S i j) = S i j := by
  apply Subtype.ext
  change E i i*(E i j+E j i)+(E i j+E j i)*E i i = E i j+E j i
  simp only [Matrix.mul_add, Matrix.add_mul, jordanMatrixUnit_composable,
    jordanMatrixUnit_uncomposable i i j i hij,
    jordanMatrixUnit_uncomposable i j i i hij.symm, add_zero, zero_add]

private theorem symmetricJordan_pair_sq {i j : ι} (hij : i ≠ j) :
    formFixedJordan 1 (S i j) (S i j) = (2:ℂ) • (D₀ i + D₀ j) := by
  apply Subtype.ext
  change (E i j+E j i)*(E i j+E j i)+(E i j+E j i)*(E i j+E j i) =
    (2:ℂ) • (E i i+E j j)
  simp only [Matrix.mul_add, Matrix.add_mul, jordanMatrixUnit_composable,
    jordanMatrixUnit_uncomposable i j i j hij.symm,
    jordanMatrixUnit_uncomposable j i j i hij, add_zero, zero_add, two_smul]
  abel

private theorem symmetricJordan_pair_triple {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : formFixedJordan 1 (S i j) (S j k) = S i k := by
  apply Subtype.ext
  change (E i j+E j i)*(E j k+E k j)+(E j k+E k j)*(E i j+E j i)=E i k+E k i
  simp only [Matrix.mul_add, Matrix.add_mul, jordanMatrixUnit_composable,
    jordanMatrixUnit_uncomposable i j k j hjk,
    jordanMatrixUnit_uncomposable j i j k hij,
    jordanMatrixUnit_uncomposable j i k j hik,
    jordanMatrixUnit_uncomposable j k i j hik.symm,
    jordanMatrixUnit_uncomposable j k j i hjk.symm,
    jordanMatrixUnit_uncomposable k j i j hij.symm, add_zero, zero_add]

private theorem symmetricJordan_smul (u v : ℂ) (M N : Sym) :
    formFixedJordan 1 (u • M) (v • N) = (u*v) • formFixedJordan 1 M N := by
  apply Subtype.ext
  change (u • M.val)*(v • N.val)+(v • N.val)*(u • M.val) =
    (u*v) • (M.val*N.val+N.val*M.val)
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, mul_comm v u]

private theorem symmetricJordan_pair_image (Φ : Sym ≃ₗ[ℂ] Sym)
    (hJ : ∀ M N, Φ (formFixedJordan 1 M N) = formFixedJordan 1 (Φ M) (Φ N))
    (hD : ∀ i, Φ (D₀ i)=D₀ i) {i j : ι} (hij : i ≠ j) :
    Φ (S i j) = (Φ (S i j)).val i j • S i j := by
  let M := (Φ (S i j)).val
  have hji : formFixedJordan 1 (D₀ j) (S i j)=S i j := by
    rw [symmetricJordanPair_swap i j]
    exact symmetricJordan_diag_pair hij.symm
  have hmi : E i i*M+M*E i i=M := by
    have ht := hJ (D₀ i) (S i j)
    rw [symmetricJordan_diag_pair hij, hD i] at ht
    exact (congrArg (fun X : Sym => X.val) ht).symm
  have hmj : E j j*M+M*E j j=M := by
    have ht := hJ (D₀ j) (S i j)
    rw [hji, hD j] at ht
    exact (congrArg (fun X : Sym => X.val) ht).symm
  have hsupp : M = E i i*M*E j j + E j j*M*E i i := by
    calc
      M = M*E j j+E j j*M := by rw [add_comm, hmj]
      _ = (E i i*M+M*E i i)*E j j+E j j*(E i i*M+M*E i i) := by rw [hmi]
      _ = E i i*M*E j j+M*(E i i*E j j)+(E j j*E i i)*M+E j j*M*E i i := by
        noncomm_ring
      _ = _ := by
        simp only [jordanMatrixUnit_uncomposable i i j j hij,
          jordanMatrixUnit_uncomposable j j i i hij.symm,
          Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hM : M.transpose=M :=
    (mem_formFixed_identity M).mp (Φ (S i j)).property
  have hsym : M j i = M i j := congrArg (fun X : A => X i j) hM
  apply Subtype.ext
  change M = M i j • (E i j+E j i)
  rw [smul_add]
  simpa only [jordanMatrixUnit, Matrix.single_mul_mul_single, one_mul, mul_one,
    Matrix.smul_single, smul_eq_mul, hsym] using hsupp

private def symmetricJordanProjection : A →ₗ[ℂ] Sym :=
  ((1/2:ℂ) • ((LinearMap.id : Module.End ℂ A) +
    (Matrix.transposeLinearEquiv ι ι ℂ ℂ).toLinearMap)).codRestrict _
      (fun M => (mem_formFixed_identity _).mpr (by
        change ((1/2:ℂ) • (M+M.transpose)).transpose=(1/2:ℂ) • (M+M.transpose)
        rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]))

private theorem symmetricJordanProjection_unit (i j : ι) :
    symmetricJordanProjection (E i j) = (1/2:ℂ) • S i j := by
  apply Subtype.ext
  change (1/2:ℂ) • (E i j+(E i j).transpose) = (1/2:ℂ) • (E i j+E j i)
  rw [show (E i j).transpose=E j i by
    simp only [jordanMatrixUnit, Matrix.transpose_single]]

private theorem diagonal_sandwich_jordanUnit (c : ι → ℂ) (i j : ι) :
    Matrix.diagonal c*E i j*Matrix.diagonal c = (c i*c j) • E i j := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : i=k <;> by_cases hl : j=l <;>
    simp [Matrix.smul_apply,
      jordanMatrixUnit, Matrix.single_apply, hk, hl, smul_eq_mul]

/-- A complex linear Jordan equivalence on symmetric matrices that fixes
the diagonal units is implemented by diagonal similarity. The diagonal
entries constructed in the proof are all signs. -/
theorem matrix_symmetric_jordan_diagonal_similarity (Φ : Sym ≃ₗ[ℂ] Sym)
    (hJ : ∀ M N, Φ (formFixedJordan 1 M N) = formFixedJordan 1 (Φ M) (Φ N))
    (hD : ∀ i, Φ (D₀ i)=D₀ i) :
    ∃ D : MatUnit ι, ∀ M : Sym, (Φ M).val = (D:A)*M.val*(↑D⁻¹:A) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · letI := hι
    exact ⟨1, fun M => Matrix.ext fun i _ => isEmptyElim i⟩
  let i₀ : ι := Classical.choice hι
  let coeff (i j : ι) : ℂ := if i=j then 1 else (Φ (S i j)).val i j
  have hCoeffDiag (i : ι) : coeff i i=1 := if_pos rfl
  have hCoeff (i j : ι) : Φ (S i j) = coeff i j • S i j := by
    by_cases hij : i=j
    · subst j
      rw [hCoeffDiag, symmetricJordanPair_diag, map_smul, hD, one_smul]
    · simpa only [coeff, if_neg hij] using symmetricJordan_pair_image Φ hJ hD hij
  have hCoeffSymm (i j : ι) : coeff i j=coeff j i := by
    by_cases hij : i=j
    · subst j
      rfl
    · simp only [coeff, if_neg hij, if_neg (Ne.symm hij), symmetricJordanPair_swap j i]
      have ht := (mem_formFixed_identity _).mp (Φ (S i j)).property
      exact congrArg (fun X : A => X j i) ht
  have hCoeffSq (i j : ι) : coeff i j*coeff i j=1 := by
    by_cases hij : i=j
    · subst j
      simp only [hCoeffDiag, mul_one]
    · have ht : (2:ℂ) • (D₀ i + D₀ j) =
          (coeff i j*coeff i j) • ((2:ℂ) • (D₀ i + D₀ j)) := by
        calc
          _ = Φ (formFixedJordan 1 (S i j) (S i j)) := by
            rw [symmetricJordan_pair_sq hij, map_smul, map_add, hD i, hD j]
          _ = _ := by rw [hJ, hCoeff i j, symmetricJordan_smul, symmetricJordan_pair_sq hij]
      have he := congrArg (fun X : Sym => X.val i i) ht
      simp [symmetricJordanDiagonalUnit, jordanMatrixUnit, Matrix.smul_apply,
        Matrix.add_apply, Matrix.single_apply, hij, Ne.symm hij, smul_eq_mul] at he
      exact he
  have hCoeffMul (i j k : ι) : coeff i j*coeff j k=coeff i k := by
    by_cases hij : i=j
    · subst j
      rw [hCoeffDiag, one_mul]
    by_cases hjk : j=k
    · subst k
      rw [hCoeffDiag, mul_one]
    by_cases hik : i=k
    · subst k
      rw [hCoeffSymm j i, hCoeffDiag, hCoeffSq]
    have ht : coeff i k • S i k = (coeff i j*coeff j k) • S i k := by
      calc
        _ = Φ (formFixedJordan 1 (S i j) (S j k)) := by rw [symmetricJordan_pair_triple hij hjk hik, hCoeff]
        _ = _ := by rw [hJ, hCoeff i j, hCoeff j k, symmetricJordan_smul, symmetricJordan_pair_triple hij hjk hik]
    have he := congrArg (fun X : Sym => X.val i k) ht.symm
    simpa [symmetricJordanPairUnit, jordanMatrixUnit, Matrix.smul_apply, Matrix.add_apply,
      Matrix.single_apply, hik, Ne.symm hik, smul_eq_mul] using he
  let c (i : ι) := coeff i i₀
  have hc (i j : ι) : c i*c j=coeff i j := by
    change coeff i i₀*coeff j i₀=coeff i j
    calc
      _ = coeff i i₀*coeff i₀ j := by rw [hCoeffSymm j i₀]
      _ = _ := hCoeffMul i i₀ j
  have hd : Matrix.diagonal c*Matrix.diagonal c=1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hcc : (fun i : ι => c i*c i)=(1 : ι → ℂ) :=
      funext fun i => hCoeffSq i i₀
    rw [hcc,Matrix.diagonal_one']
  let D : MatUnit ι :=
    { val := Matrix.diagonal c
      inv := Matrix.diagonal c
      val_inv := hd
      inv_val := hd }
  have hPair (i j : ι) :
      (Φ (S i j)).val = Matrix.diagonal c*(S i j).val*Matrix.diagonal c := by
    rw [hCoeff]
    change coeff i j • (E i j+E j i) = Matrix.diagonal c*(E i j+E j i)*Matrix.diagonal c
    rw [smul_add, Matrix.mul_add, Matrix.add_mul, diagonal_sandwich_jordanUnit c i j,
      diagonal_sandwich_jordanUnit c j i, hc i j, hc j i, hCoeffSymm j i]
  let p : A →ₗ[ℂ] Sym := symmetricJordanProjection
  let T : A →ₗ[ℂ] A := (LinearMap.mulRight ℂ (Matrix.diagonal c)).comp
    (LinearMap.mulLeft ℂ (Matrix.diagonal c))
  have hExt : (formFixedMatrices (1 : MatUnit ι)).subtype.comp (Φ.toLinearMap.comp p) =
      T.comp ((formFixedMatrices (1 : MatUnit ι)).subtype.comp p) := by
    apply (Matrix.stdBasis ℂ ι ι).ext
    rintro ⟨i,j⟩
    rw [Matrix.stdBasis_eq_single]
    change (Φ (symmetricJordanProjection (E i j))).val =
      Matrix.diagonal c*(symmetricJordanProjection (E i j)).val*Matrix.diagonal c
    rw [symmetricJordanProjection_unit, map_smul]
    change (1/2:ℂ) • (Φ (S i j)).val =
      Matrix.diagonal c*((1/2:ℂ) • (S i j).val)*Matrix.diagonal c
    rw [Matrix.mul_smul, Matrix.smul_mul, hPair]
  refine ⟨D, fun M => ?_⟩
  have hp : p M.val=M := by
    apply Subtype.ext
    change (1/2:ℂ) • (M.val+M.val.transpose)=M.val
    rw [(mem_formFixed_identity _).mp M.property, ←two_smul ℂ M.val, smul_smul]
    norm_num
  have hM := LinearMap.congr_fun hExt M.val
  change (Φ (p M.val)).val = Matrix.diagonal c*(p M.val).val*Matrix.diagonal c at hM
  rw [hp] at hM
  exact hM

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
