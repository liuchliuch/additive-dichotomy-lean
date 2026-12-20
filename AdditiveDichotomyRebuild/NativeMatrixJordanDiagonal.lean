import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryFamilyComparison
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! A complex matrix Jordan map fixing the diagonal units acts by one
common orientation on all off-diagonal units. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ

/-- The ordinary matrix unit in the displayed coordinates. -/
def jordanMatrixUnit (i j : ι) : A := Matrix.single i j 1
local notation "E" => jordanMatrixUnit

@[simp] theorem jordanMatrixUnit_composable (i j k : ι) : E i j*E j k=E i k := by
  simp [jordanMatrixUnit]

@[simp] theorem jordanMatrixUnit_uncomposable (i j k l : ι) (h : j≠k) : E i j*E k l=0 := by
  simp [jordanMatrixUnit,h]

private theorem nonzero_matrixUnit (i j : ι) : E i j≠0 := by
  intro h
  simpa [jordanMatrixUnit,Matrix.single_apply] using congrArg (fun M : A => M i j) h

private def Direct (F : A ≃ₗ[ℂ] A) (i j : ι) : Prop := ∃ z : ℂ, z≠0 ∧ F (E i j)=z • E i j
private def Reverse (F : A ≃ₗ[ℂ] A) (i j : ι) : Prop := ∃ z : ℂ, z≠0 ∧ F (E i j)=z • E j i

private theorem offDiagonal_orientations
    (F : A ≃ₗ[ℂ] A)
    (hJ : ∀ M N, F (M*N+N*M)=F M*F N+F N*F M)
    (hD : ∀ i, F (E i i)=E i i) {i j : ι} (hij : i≠j) : Direct F i j ∨ Reverse F i j := by
  let M := F (E i j)
  have hmi : E i i*M+M*E i i=M := by
    have h := (hJ (E i i) (E i j)).symm
    simpa only [M,hD,jordanMatrixUnit_composable,jordanMatrixUnit_uncomposable i j i i hij.symm,
      add_zero] using h
  have hmj : E j j*M+M*E j j=M := by
    have h := (hJ (E j j) (E i j)).symm
    simpa only [M,hD,jordanMatrixUnit_composable,jordanMatrixUnit_uncomposable j j i j hij.symm,
      zero_add] using h
  have hc : M=E i i*M*E j j+E j j*M*E i i := by
    calc
      M=M*E j j+E j j*M := by rw [add_comm,hmj]
      _=(E i i*M+M*E i i)*E j j+E j j*(E i i*M+M*E i i) := by rw [hmi]
      _=E i i*M*E j j+M*(E i i*E j j)+(E j j*E i i)*M+E j j*M*E i i := by
        noncomm_ring
      _=_ := by
        simp only [jordanMatrixUnit_uncomposable i i j j hij,
          jordanMatrixUnit_uncomposable j j i i hij.symm,
          Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]
  let a := M i j
  let b := M j i
  have hc' : M=a • E i j+b • E j i := by
    simpa only [a,b,jordanMatrixUnit,Matrix.single_mul_mul_single,one_mul,mul_one,
      Matrix.smul_single,smul_eq_mul] using hc
  have hz : M*M=0 := by
    have h := hJ (E i j) (E i j)
    rw [jordanMatrixUnit_uncomposable i j i j hij.symm,zero_add,map_zero] at h
    have h₂ : (2:ℂ) • (M*M)=0 := by rw [two_smul]; exact h.symm
    exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)
  have hprod : a*b=0 := by
    have h := congrArg (fun X : A => X i i) hz
    rw [hc'] at h
    simpa [jordanMatrixUnit,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.single_mul_single_same,Matrix.single_mul_single_of_ne,hij,hij.symm,
      Matrix.single_apply,Matrix.smul_apply,smul_eq_mul,smul_smul] using h
  have hm₀ : M≠0 := fun h => nonzero_matrixUnit i j (F.injective (h.trans (map_zero F).symm))
  rcases mul_eq_zero.mp hprod with ha | hb
  · right
    refine ⟨b,fun hb => hm₀ (by simp [hc',ha,hb]),?_⟩
    simpa only [ha,zero_smul,zero_add] using hc'
  · left
    refine ⟨a,fun ha => hm₀ (by simp [hc',ha,hb]),?_⟩
    simpa only [hb,zero_smul,add_zero] using hc'

private theorem direct_reverse_indices
    (F : A ≃ₗ[ℂ] A)
    (hJ : ∀ M N, F (M*N+N*M)=F M*F N+F N*F M)
    (hD : ∀ i, F (E i i)=E i i) {i j : ι} (hij : i≠j) (hf : Direct F i j) : Direct F j i := by
  rcases offDiagonal_orientations F hJ hD hij.symm with hd | ⟨b,hb,hB⟩
  · exact hd
  · obtain ⟨a,ha,hA⟩ := hf
    have h := hJ (E i j) (E j i)
    rw [jordanMatrixUnit_composable,jordanMatrixUnit_composable,map_add,hD,hD,hA,hB,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
      jordanMatrixUnit_uncomposable i j i j hij.symm] at h
    simp only [smul_zero,add_zero,zero_add] at h
    exfalso
    simpa [jordanMatrixUnit,Matrix.single_apply,hij,hij.symm] using congrArg (fun X : A => X i i) h

private theorem direct_triple
    (F : A ≃ₗ[ℂ] A)
    (hJ : ∀ M N, F (M*N+N*M)=F M*F N+F N*F M)
    (hD : ∀ i, F (E i i)=E i i) {i j k : ι} (hij : i≠j) (hjk : j≠k) (hik : i≠k)
    (hf : Direct F i j) : Direct F j k ∧ Direct F i k := by
  obtain ⟨a,ha,hA⟩ := hf
  have ht := hJ (E i j) (E j k)
  rw [jordanMatrixUnit_composable,jordanMatrixUnit_uncomposable j k i j hik.symm,add_zero,hA] at ht
  rcases offDiagonal_orientations F hJ hD hjk with ⟨b,hb,hB⟩ | ⟨b,hb,hB⟩
  · refine ⟨⟨b,hb,hB⟩,b*a,mul_ne_zero hb ha,?_⟩
    simpa only [hB,Matrix.smul_mul,Matrix.mul_smul,jordanMatrixUnit_composable,
      jordanMatrixUnit_uncomposable j k i j hik.symm,smul_zero,add_zero,smul_smul] using ht
  · exfalso
    apply nonzero_matrixUnit i k
    apply F.injective
    simpa only [hB,Matrix.smul_mul,Matrix.mul_smul,jordanMatrixUnit_uncomposable i j k j hjk,
      jordanMatrixUnit_uncomposable k j i j hij.symm,smul_zero,add_zero,map_zero] using ht

omit [Fintype ι] [DecidableEq ι] in
private theorem direct_from_base_indices {Dct : ι→ι→Prop} {i₀ j₀ : ι} (h₀ : i₀≠j₀)
    (hbase : Dct i₀ j₀) (hflip : ∀ i j, i≠j → Dct i j → Dct j i)
    (htrip : ∀ i j k, i≠j → j≠k → i≠k → Dct i j → Dct j k ∧ Dct i k) :
    ∀ i j, i≠j → Dct i j := by
  classical
  have ha (k : ι) (hk : i₀≠k) : Dct i₀ k := by
    by_cases he : j₀=k
    · simpa only [he] using hbase
    · exact (htrip i₀ j₀ k h₀ he hk hbase).2
  intro i j hij
  by_cases hi : i₀=i
  · subst i
    exact ha j hij
  · by_cases hj : i₀=j
    · subst j
      exact hflip _ _ hi (ha i hi)
    · exact (htrip i₀ i j hi hij hj (ha i hi)).1

/-- All matrix units have one orientation after the target diagonal is
fixed. -/
theorem matrix_jordan_same_orientation
    (F : A ≃ₗ[ℂ] A)
    (hJ : ∀ M N, F (M*N+N*M)=F M*F N+F N*F M)
    (hD : ∀ i, F (E i i)=E i i) [Nontrivial ι] :
    (∀ i j, i≠j → Direct F i j) ∨ (∀ i j, i≠j → Reverse F i j) := by
  classical
  let i₀ : ι := Classical.choice (inferInstance : Nonempty ι)
  obtain ⟨j₀,h₀⟩ := exists_ne i₀
  rcases offDiagonal_orientations F hJ hD h₀.symm with hf | hr
  · exact Or.inl (direct_from_base_indices h₀.symm hf
      (fun _ _ hij => direct_reverse_indices F hJ hD hij)
      (fun _ _ _ hij hjk hik => direct_triple F hJ hD hij hjk hik))
  · let F' := F.trans (Matrix.transposeLinearEquiv ι ι ℂ ℂ)
    have hd (i : ι) : F' (E i i)=E i i := by
      change (F (E i i))ᵀ=E i i
      rw [hD]
      simp [jordanMatrixUnit,Matrix.transpose_single]
    have hj (M N : A) : F' (M*N+N*M)=F' M*F' N+F' N*F' M := by
      change (F (M*N+N*M))ᵀ=(F M)ᵀ*(F N)ᵀ+(F N)ᵀ*(F M)ᵀ
      rw [hJ,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul,add_comm]
    have hf' : Direct F' i₀ j₀ := by
      obtain ⟨a,ha,h⟩ := hr
      refine ⟨a,ha,?_⟩
      change (F (E i₀ j₀))ᵀ=a • E i₀ j₀
      rw [h,Matrix.transpose_smul]
      simp [jordanMatrixUnit,Matrix.transpose_single]
    have hAll := direct_from_base_indices h₀.symm hf'
      (fun _ _ hij => direct_reverse_indices F' hj hd hij)
      (fun _ _ _ hij hjk hik => direct_triple F' hj hd hij hjk hik)
    right
    intro i j hij
    obtain ⟨a,ha,h⟩ := hAll i j hij
    refine ⟨a,ha,?_⟩
    change (F (E i j))ᵀ=a • E i j at h
    simpa [jordanMatrixUnit,Matrix.transpose_smul,Matrix.transpose_single] using congrArg Matrix.transpose h

private theorem direct_diagonal_similarity
    (F : A ≃ₗ[ℂ] A)
    (hJ : ∀ M N, F (M*N+N*M)=F M*F N+F N*F M)
    (hD : ∀ i, F (E i i)=E i i) [Nonempty ι] (hAll : ∀ i j, i≠j → Direct F i j) :
    ∃ D : Aˣ, ∀ M, F M=(D:A)*M*(↑D⁻¹:A) := by
  classical
  let coeff (i j : ι) := F (E i j) i j
  have hCoeffDiag (i : ι) : coeff i i=1 := by
    change F (E i i) i i = 1
    rw [hD]
    simp [jordanMatrixUnit,Matrix.single_apply]
  have hCoeff (i j : ι) : F (E i j)=coeff i j • E i j := by
    by_cases h : i=j
    · subst j
      rw [hCoeffDiag,one_smul,hD]
    · obtain ⟨a,-,ha⟩ := hAll i j h
      have he : coeff i j=a := by
        have hh := congrArg (fun M : A => M i j) ha
        simpa [coeff,jordanMatrixUnit,Matrix.single_apply,Matrix.smul_apply] using hh
      rw [he,ha]
  have hCoeffMul (i j k : ι) : coeff i j*coeff j k=coeff i k := by
    by_cases hij : i=j
    · subst j
      simp [hCoeffDiag]
    · by_cases hjk : j=k
      · subst k
        simp [hCoeffDiag]
      · by_cases hik : i=k
        · subst k
          have h := hJ (E i j) (E j i)
          rw [jordanMatrixUnit_composable,jordanMatrixUnit_composable,map_add,hD,hD,hCoeff,hCoeff,
            Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
            jordanMatrixUnit_composable,jordanMatrixUnit_composable,smul_smul,smul_smul] at h
          have ht := congrArg (fun M : A => M i i) h
          simpa [jordanMatrixUnit,Matrix.single_apply,Matrix.add_apply,Matrix.smul_apply,
            smul_eq_mul,hij,Ne.symm hij,hCoeffDiag,eq_comm] using ht.symm
        · have h := hJ (E i j) (E j k)
          rw [jordanMatrixUnit_composable,jordanMatrixUnit_uncomposable j k i j (Ne.symm hik),add_zero,
            hCoeff,hCoeff,hCoeff,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
            jordanMatrixUnit_composable,jordanMatrixUnit_uncomposable j k i j (Ne.symm hik),
            smul_zero,smul_zero,add_zero,smul_smul] at h
          have ht := congrArg (fun M : A => M i k) h
          simpa [jordanMatrixUnit,Matrix.single_apply,Matrix.smul_apply,smul_eq_mul] using ht.symm
  let i₀ : ι := Classical.choice inferInstance
  let c (i : ι) := coeff i i₀
  let ci (i : ι) := coeff i₀ i
  have hc (i : ι) : c i*ci i=1 := (hCoeffMul i i₀ i).trans (hCoeffDiag i)
  have hci (i : ι) : ci i*c i=1 := (mul_comm _ _).trans (hc i)
  let D : Aˣ :=
    { val := Matrix.diagonal c
      inv := Matrix.diagonal ci
      val_inv := by simp only [Matrix.diagonal_mul_diagonal,hc,Matrix.diagonal_one]
      inv_val := by simp only [Matrix.diagonal_mul_diagonal,hci,Matrix.diagonal_one] }
  let Ψ : A→ₗ[ℂ] A := (LinearMap.mulRight ℂ (↑D⁻¹:A)).comp (LinearMap.mulLeft ℂ (D:A))
  have he : F.toLinearMap=Ψ := by
    apply (Matrix.stdBasis ℂ ι ι).ext
    rintro ⟨i,j⟩
    rw [Matrix.stdBasis_eq_single]
    change F (E i j)=Matrix.diagonal c*E i j*Matrix.diagonal ci
    rw [hCoeff]
    ext k l
    simp [D,jordanMatrixUnit,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.single_apply,
      Matrix.smul_apply,smul_eq_mul,c,ci,hCoeffMul]
    split_ifs with h
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · rfl
  exact ⟨D,fun M => LinearMap.congr_fun he M⟩

/-- Once the coordinate diagonal is fixed, the entire Jordan map is
conjugation by an invertible diagonal matrix, possibly after transpose. -/
theorem matrix_jordan_diagonal_similarity
    (F : A ≃ₗ[ℂ] A)
    (hJ : ∀ M N, F (M*N+N*M)=F M*F N+F N*F M)
    (hD : ∀ i, F (E i i)=E i i) [Nontrivial ι] :
    (∃ D : Aˣ, ∀ M, F M=(D:A)*M*(↑D⁻¹:A)) ∨
      (∃ D : Aˣ, ∀ M, (F M)ᵀ=(D:A)*M*(↑D⁻¹:A)) := by
  rcases matrix_jordan_same_orientation F hJ hD with hf | hr
  · exact Or.inl (direct_diagonal_similarity F hJ hD hf)
  · let F' := F.trans (Matrix.transposeLinearEquiv ι ι ℂ ℂ)
    have hd (i : ι) : F' (E i i)=E i i := by
      change (F (E i i))ᵀ=E i i
      rw [hD]
      simp [jordanMatrixUnit,Matrix.transpose_single]
    have hj (M N : A) : F' (M*N+N*M)=F' M*F' N+F' N*F' M := by
      change (F (M*N+N*M))ᵀ=(F M)ᵀ*(F N)ᵀ+(F N)ᵀ*(F M)ᵀ
      rw [hJ,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul,add_comm]
    have hf' (i j : ι) (hij : i≠j) : Direct F' i j := by
      obtain ⟨a,ha,h⟩ := hr i j hij
      refine ⟨a,ha,?_⟩
      change (F (E i j))ᵀ=a • E i j
      rw [h,Matrix.transpose_smul]
      simp [jordanMatrixUnit,Matrix.transpose_single]
    exact Or.inr (direct_diagonal_similarity F' hj hd hf')

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
