import AdditiveDichotomyRebuild.NativeMatrixFormFixedGram
import AdditiveDichotomyRebuild.NativeMatrixJordanConjugacy
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Basis.SMul

/-! Orthogonal idempotents give simultaneous unit-form bases for a
symmetric form-fixed Jordan equivalence. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix Module NativeExtraspecialOperatorBasis
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [local instance] Classical.propDecidable

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Inverse tensor convention of the form on the column vectors. -/
def matrixInverseBilin (B : MatUnit ι) : LinearMap.BilinForm ℂ (ι→ℂ) :=
  (↑B⁻¹:Mat ι).toBilin'

private theorem matrixInverseBilin_nondegenerate (B : MatUnit ι) : (matrixInverseBilin B).Nondegenerate := by
  change ((↑B⁻¹:Mat ι).toBilin').Nondegenerate
  exact LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero'
    (↑B⁻¹ : Mat ι) (Matrix.isUnits_det_units (B⁻¹)).ne_zero

private theorem matrixInverseBilin_isSymm (B : MatUnit ι) (hB : (B:Mat ι).transpose=(B:Mat ι)) :
    (matrixInverseBilin B).IsSymm := by
  apply Matrix.isSymm_toBilin'_iff_isSymm.mpr
  change (↑B⁻¹:Mat ι).transpose=(↑B⁻¹:Mat ι)
  rw [Matrix.coe_units_inv,Matrix.transpose_nonsing_inv,hB]

/-- The form-adjoint equality is ordinary self-adjointness for the
inverse bilinear tensor on vectors. -/
theorem mem_formFixedMatrices_iff_selfadjoint (B : MatUnit ι) (M : Mat ι) :
    M ∈ formFixedMatrices B ↔
      (matrixInverseBilin B).compLeft (Matrix.toLinAlgEquiv' M)=
        (matrixInverseBilin B).compRight (Matrix.toLinAlgEquiv' M) := by
  let F := (↑B⁻¹:Mat ι)
  have h : formAdjoint B M=M ↔ M.transpose*F=F*M := by
    rw [formAdjoint_apply]
    constructor
    · intro he
      have hh := congrArg (F * ·) he
      rwa [←Matrix.mul_assoc,←Matrix.mul_assoc (↑B⁻¹:Mat ι) (B:Mat ι),Units.inv_mul,Matrix.one_mul] at hh
    · intro he
      change M.transpose*(↑B⁻¹:Mat ι)=(↑B⁻¹:Mat ι)*M at he
      rw [Matrix.mul_assoc,he,←Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]
  rw [mem_formFixedMatrices,h,←(LinearMap.BilinForm.toMatrix').injective.eq_iff,
    LinearMap.BilinForm.toMatrix'_compLeft,LinearMap.BilinForm.toMatrix'_compRight]
  have hL : (Matrix.toLinAlgEquiv' M).toMatrix'=M := LinearMap.toMatrix'_toLin' M
  simp only [matrixInverseBilin,LinearMap.BilinForm.toMatrix'_toBilin',hL,F]

private theorem bilinear_basis_rescale {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V]
    (β : LinearMap.BilinForm ℂ V) (hβ : β.Nondegenerate) (b : Basis I ℂ V)
    (ho : ∀ i j, i≠j→β (b i) (b j)=0) :
    ∃ (c : I→ℂˣ), ∀ i j, β ((b.unitsSMul c) i) ((b.unitsSMul c) j)=if i=j then 1 else 0 := by
  classical
  have hn (i : I) : β (b i) (b i)≠0 := by
    intro he
    have hzero : β (b i)=0 := by
      apply b.ext
      intro j
      change β (b i) (b j)=0
      by_cases hij : i=j
      · rwa [←hij]
      · exact ho i j hij
    exact b.ne_zero i (hβ.1 _ (fun y => LinearMap.congr_fun hzero y))
  choose c hc using fun i => IsAlgClosed.exists_pow_nat_eq (β (b i) (b i))⁻¹ (n:=2) (by decide)
  have hc₀ (i : I) : c i≠0 := by
    intro he
    have hh := hc i
    rw [he,zero_pow (by decide)] at hh
    exact (inv_ne_zero (hn i)) hh.symm
  let u (i : I) := Units.mk0 (c i) (hc₀ i)
  refine ⟨u,fun i j => ?_⟩
  rw [Basis.unitsSMul_apply,Basis.unitsSMul_apply]
  change β ((c i)•b i) ((c j)•b j)=_
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl,←mul_assoc,←pow_two,hc,inv_mul_cancel₀ (hn i)]
  · rw [if_neg hij,ho i j hij,mul_zero,mul_zero]

/-- Choose unit-form coordinates in the original symmetric column space. -/
theorem symmetric_form_unit_basis (B : MatUnit ι) (hB : (B:Mat ι).transpose=(B:Mat ι)) :
    ∃ b : Basis ι ℂ (ι→ℂ), LinearMap.BilinForm.toMatrix b (matrixInverseBilin B)=1 := by
  classical
  let β := matrixInverseBilin B
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := β) (LinearMap.BilinForm.isSymm_iff.mp (matrixInverseBilin_isSymm B hB))
  let e : Fin (finrank ℂ (ι→ℂ))≃ι := (finCongr (show finrank ℂ (ι→ℂ)=Fintype.card ι from Module.finrank_fintype_fun_eq_card ℂ)).trans
    (Fintype.equivFin ι).symm
  let a := b.reindex e
  have ho (i j : ι) (hij : i≠j) : β (a i) (a j)=0 := by
    simpa only [a,Basis.reindex_apply] using hb (e.symm.injective.ne hij)
  obtain ⟨c,hc⟩ := bilinear_basis_rescale β (matrixInverseBilin_nondegenerate B) a ho
  refine ⟨a.unitsSMul c,?_⟩
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply,hc,Matrix.one_apply]
  by_cases hij : i=j <;> simp [hij]

/-- In a unit-form basis the original fixed matrices are exactly the
ordinary symmetric matrices. -/
def formFixedSymmetricCoordinates (B : MatUnit κ) (b : Basis ι ℂ (κ→ℂ))
    (hb : LinearMap.BilinForm.toMatrix b (matrixInverseBilin B)=1) :
    formFixedMatrices B≃ₗ[ℂ]formFixedMatrices (1:MatUnit ι) := by
  let Q := (Matrix.toLinAlgEquiv' (R:=ℂ) (n:=κ)).trans (LinearMap.toMatrixAlgEquiv b)
  have hQ (M : Mat κ) : M∈formFixedMatrices B ↔ Q M∈formFixedMatrices (1:MatUnit ι) := by
    rw [mem_formFixedMatrices_iff_selfadjoint,←(LinearMap.BilinForm.toMatrix b).injective.eq_iff,
      LinearMap.BilinForm.toMatrix_compLeft,LinearMap.BilinForm.toMatrix_compRight,hb,Matrix.mul_one,Matrix.one_mul,
      mem_formFixedMatrices]
    change (Q M).transpose=Q M ↔ formAdjoint 1 (Q M)=Q M
    rw [formAdjoint_apply,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one]
  refine
    { toFun := fun M => ⟨Q M.val,(hQ M.val).mp M.property⟩
      invFun := fun M => ⟨Q.symm M.val,(hQ _).mpr (by
        rw [Q.apply_symm_apply]
        exact M.property)⟩
      left_inv := fun M => Subtype.ext (Q.symm_apply_apply M.val)
      right_inv := fun M => Subtype.ext (Q.apply_symm_apply M.val)
      map_add' := fun M N => Subtype.ext (map_add Q M.val N.val)
      map_smul' := fun c M => Subtype.ext (map_smul Q c M.val) }

@[simp] theorem formFixedSymmetricCoordinates_val (B : MatUnit κ) (b : Basis ι ℂ (κ→ℂ))
    (hb : LinearMap.BilinForm.toMatrix b (matrixInverseBilin B)=1) (M : formFixedMatrices B) :
    (formFixedSymmetricCoordinates B b hb M).val=LinearMap.toMatrixAlgEquiv b (Matrix.toLinAlgEquiv' M.val) := rfl

/-- Coordinate changes are literal Jordan equivalences on the two fixed spaces. -/
theorem formFixedSymmetricCoordinates_jordan (B : MatUnit κ) (b : Basis ι ℂ (κ→ℂ))
    (hb : LinearMap.BilinForm.toMatrix b (matrixInverseBilin B)=1) (M N : formFixedMatrices B) :
    let Q := formFixedSymmetricCoordinates B b hb
    Q (formFixedJordan B M N)=formFixedJordan 1 (Q M) (Q N) := by
  apply Subtype.ext
  simp only [formFixedSymmetricCoordinates_val]
  let Q := (Matrix.toLinAlgEquiv' (R:=ℂ) (n:=κ)).trans (LinearMap.toMatrixAlgEquiv b)
  change Q (M.val*N.val+N.val*M.val)=Q M.val*Q N.val+Q N.val*Q M.val
  rw [map_add,map_mul,map_mul]

/-- Pairwise orthogonal self-adjoint idempotents give a unit-form basis
in which they themselves are the diagonal coordinate projections. -/
theorem symmetric_form_idempotent_coord_basis (B : MatUnit κ)
    (P : ι→formFixedMatrices B) (hd : Fintype.card ι=Fintype.card κ)
    (hP : ∀ i, (P i).val*(P i).val=(P i).val)
    (hOrth : ∀ i j, i≠j→(P i).val*(P j).val=0) (hN : ∀ i, (P i).val≠0) :
    ∃ b : Basis ι ℂ (κ→ℂ), LinearMap.BilinForm.toMatrix b (matrixInverseBilin B)=1 ∧
      ∀ i, LinearMap.toMatrixAlgEquiv b (Matrix.toLinAlgEquiv' (P i).val)=jordanMatrixUnit i i := by
  classical
  let L (i : ι) := Matrix.toLinAlgEquiv' (P i).val
  let β := matrixInverseBilin B
  obtain ⟨b,hb⟩ := matrix_orthogonal_idempotent_basis (fun i => (P i).val) hd hP hOrth hN
  have hba (i j : ι) (hij : i≠j) : β (b i) (b j)=0 := by
    have he := (mem_formFixedMatrices_iff_selfadjoint B _).mp (P i).property
    have h := LinearMap.congr_fun (LinearMap.congr_fun he (b i)) (b j)
    change β (L i (b i)) (b j)=β (b i) (L i (b j)) at h
    rw [show L i (b i)=b i by simpa [L] using hb i i,show L i (b j)=0 by simpa [L,hij] using hb i j,map_zero] at h
    exact h
  obtain ⟨c,hc⟩ := bilinear_basis_rescale β (matrixInverseBilin_nondegenerate B) b hba
  let a := b.unitsSMul c
  refine ⟨a,?_,?_⟩
  · change LinearMap.BilinForm.toMatrix (b.unitsSMul c) β=1
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,hc,Matrix.one_apply]
    by_cases hij : i=j <;> simp [hij]
  · intro i
    have ha (j : ι) : L i (a j)=if i=j then a j else 0 := by
      change L i (b.unitsSMul c j)=_
      rw [Basis.unitsSMul_apply,Units.smul_def,map_smul,
        show L i (b j)=if i=j then b j else 0 from hb i j]
      split_ifs with hij <;> simp [a,Basis.unitsSMul_apply,Units.smul_def]
    ext j k
    rw [LinearMap.toMatrixAlgEquiv_apply]
    change a.repr (L i (a k)) j=_
    rw [ha]
    by_cases hik : i=k
    · subst k
      simp [jordanMatrixUnit,Matrix.single_apply,Basis.repr_self,Finsupp.single_apply,eq_comm]
    · simp [jordanMatrixUnit,Matrix.single_apply,hik]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
