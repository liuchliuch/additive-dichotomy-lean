import AdditiveDichotomyRebuild.NativeMatrixSymmetricJordanCoordinates
import AdditiveDichotomyRebuild.NativeMatrixSymmetricJordanDiagonal

/-! An arbitrary Jordan equivalence of nondegenerate symmetric forms
comes from a simultaneous similarity in the recorded actual bases. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Matrix NativeExtraspecialOperatorBasis
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Conjugate the full symmetric fixed-matrix equivalence in normalized
forms, keeping the source and target column bases visible. -/
theorem matrix_symmetric_form_jordan_similarity [Nontrivial ι]
    (B : MatUnit ι) (C : MatUnit κ) (hd : Fintype.card ι=Fintype.card κ)
    (hB : (B:Mat ι).transpose=(B:Mat ι)) (hC : (C:Mat κ).transpose=(C:Mat κ))
    (Φ : formFixedMatrices B≃ₗ[ℂ]formFixedMatrices C)
    (hΦ : ∀ M N, Φ (formFixedJordan B M N)=formFixedJordan C (Φ M) (Φ N)) :
    ∃ (b : Basis ι ℂ (ι→ℂ)) (c : Basis ι ℂ (κ→ℂ)) (D : MatUnit ι),
      ∀ M : formFixedMatrices B,
        LinearMap.toMatrixAlgEquiv c (Matrix.toLinAlgEquiv' (Φ M).val)=
          (D:Mat ι)*LinearMap.toMatrixAlgEquiv b (Matrix.toLinAlgEquiv' M.val)*(↑D⁻¹:Mat ι) := by
  classical
  obtain ⟨b,hb⟩ := symmetric_form_unit_basis B hB
  let QB := formFixedSymmetricCoordinates B b hb
  let E := symmetricJordanDiagonalUnit (ι:=ι)
  let T (i : ι) := QB.symm (E i)
  let P (i : ι) := Φ (T i)
  have hQB (i : ι) : QB (T i)=E i := QB.apply_symm_apply _
  have hi (i : ι) : formFixedJordan B (T i) (T i)=T i+T i := by
    apply QB.injective
    rw [formFixedSymmetricCoordinates_jordan B b hb,map_add,hQB]
    apply Subtype.ext
    change jordanMatrixUnit i i*jordanMatrixUnit i i+jordanMatrixUnit i i*jordanMatrixUnit i i=_
    rw [jordanMatrixUnit_composable]
    rfl
  have hP (i : ι) : (P i).val*(P i).val=(P i).val := by
    have he := hΦ (T i) (T i)
    rw [hi,map_add] at he
    have hh := congrArg Subtype.val he
    change (P i).val+(P i).val=(P i).val*(P i).val+(P i).val*(P i).val at hh
    have hzero : (2:ℂ)•((P i).val*(P i).val-(P i).val)=0 := by
      rw [two_smul]
      linear_combination (norm := abel) -hh
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
  have hTi (i j : ι) (hij : i≠j) : formFixedJordan B (T i) (T j)=0 := by
    apply QB.injective
    rw [formFixedSymmetricCoordinates_jordan B b hb,map_zero,hQB,hQB]
    apply Subtype.ext
    change jordanMatrixUnit i i*jordanMatrixUnit j j+jordanMatrixUnit j j*jordanMatrixUnit i i=0
    rw [jordanMatrixUnit_uncomposable i i j j hij,jordanMatrixUnit_uncomposable j j i i hij.symm,zero_add]
  have hOrtho (i j : ι) (hij : i≠j) : (P i).val*(P j).val=0 := by
    have he := (hΦ (T i) (T j)).symm
    rw [hTi i j hij,map_zero] at he
    exact idempotent_anticommuting_zero (P i).val (P j).val (hP i) (congrArg Subtype.val he)
  have hne (i : ι) : (P i).val≠0 := by
    intro he
    have hzero : T i=0 := Φ.injective ((Subtype.ext he : P i=0).trans (map_zero Φ).symm)
    have h := congrArg QB hzero
    rw [hQB,map_zero] at h
    have he := congrArg (fun M : formFixedMatrices (1:MatUnit ι) => M.val i i) h
    change jordanMatrixUnit i i i i=0 at he
    simp [jordanMatrixUnit,Matrix.single_apply] at he
  obtain ⟨c,hc,hPdiag⟩ := symmetric_form_idempotent_coord_basis C P hd hP hOrtho hne
  let QC := formFixedSymmetricCoordinates C c hc
  let Ψ := QB.symm.trans (Φ.trans QC)
  have hΨ (M N : formFixedMatrices (1:MatUnit ι)) :
      Ψ (formFixedJordan 1 M N)=formFixedJordan 1 (Ψ M) (Ψ N) := by
    have h : QB.symm (formFixedJordan 1 M N)=formFixedJordan B (QB.symm M) (QB.symm N) := by
      apply QB.injective
      rw [QB.apply_symm_apply,formFixedSymmetricCoordinates_jordan B b hb,QB.apply_symm_apply,QB.apply_symm_apply]
    change QC (Φ (QB.symm (formFixedJordan 1 M N)))=formFixedJordan 1 (QC (Φ (QB.symm M))) (QC (Φ (QB.symm N)))
    rw [h,hΦ,formFixedSymmetricCoordinates_jordan C c hc]
  have hΨD (i : ι) : Ψ (E i)=E i := by
    apply Subtype.ext
    change (QC (P i)).val=jordanMatrixUnit i i
    rw [formFixedSymmetricCoordinates_val,hPdiag]
  obtain ⟨D,hD⟩ := matrix_symmetric_jordan_diagonal_similarity Ψ hΨ hΨD
  refine ⟨b,c,D,fun M => ?_⟩
  have h := hD (QB M)
  change (QC (Φ (QB.symm (QB M)))).val=(D:Mat ι)*(QB M).val*(↑D⁻¹:Mat ι) at h
  rw [QB.symm_apply_apply,formFixedSymmetricCoordinates_val,formFixedSymmetricCoordinates_val] at h
  exact h

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
