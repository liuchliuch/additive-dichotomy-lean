import AdditiveDichotomyRebuild.NativeCyclicWeilCoordinateImage

/-! The literal canonical coordinate block subgroup inside the full
orthonormal special unitary group. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Matrix GateSemantics MonomialCircuitEstimator
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open CFSG.LieType.Universal.Unitary
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {F : Type} [Field F] {n : ℕ}

private abbrev CoordinateSplit (S : Finset (Fin n)) :=
  Fin S.card ⊕ OffWire (supportPlacement S)

private def coordinateSplit (S : Finset (Fin n)) : CoordinateSplit S ≃ Fin n :=
  placementWireEquiv (supportPlacement S)

private def blockIdentity (S : Finset (Fin n)) (A : Matrix (Fin S.card) (Fin S.card) F) :
    Matrix (CoordinateSplit S) (CoordinateSplit S) F :=
  Matrix.fromBlocks A 0 0 (1 : Matrix (OffWire (supportPlacement S)) _ F)

def extendSupportMatrix (S : Finset (Fin n)) (A : Matrix (Fin S.card) (Fin S.card) F) :
    Matrix (Fin n) (Fin n) F :=
  (blockIdentity S A).submatrix (coordinateSplit S).symm (coordinateSplit S).symm

private theorem blockIdentity_one (S : Finset (Fin n)) :
    blockIdentity S (1 : Matrix (Fin S.card) _ F) = 1 := by
  classical
  ext (i | i) (j | j) <;> simp [blockIdentity,Matrix.one_apply]

private theorem blockIdentity_mul (S : Finset (Fin n))
    (A B : Matrix (Fin S.card) (Fin S.card) F) :
    blockIdentity S A * blockIdentity S B = blockIdentity S (A*B) := by
  simp [blockIdentity,Matrix.fromBlocks_multiply]

def extendSupportMatrixHom (S : Finset (Fin n)) :
    Matrix (Fin S.card) (Fin S.card) F →* Matrix (Fin n) (Fin n) F where
  toFun := extendSupportMatrix S
  map_one' := by rw [extendSupportMatrix,blockIdentity_one,Matrix.submatrix_one_equiv]
  map_mul' A B := by
    rw [extendSupportMatrix,extendSupportMatrix,extendSupportMatrix,
      Matrix.submatrix_mul_equiv,blockIdentity_mul]

theorem extendSupportMatrix_injective (S : Finset (Fin n)) :
    Function.Injective (extendSupportMatrix S (F := F)) := by
  intro A B he
  ext i j
  have h := congrFun (congrFun he (supportPlacement S i)) (supportPlacement S j)
  have hsplit (k : Fin S.card) :
      (coordinateSplit S).symm (supportPlacement S k) = Sum.inl k :=
    (coordinateSplit S).symm_apply_apply (Sum.inl k)
  simpa only [extendSupportMatrix,Matrix.submatrix_apply,hsplit,blockIdentity,Matrix.fromBlocks_apply₁₁] using h

private theorem offWire_inv (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) :
    ∃ j : OffWire (supportPlacement S), (coordinateSplit S).symm i = Sum.inr j := by
  have hv : i ∉ Set.range (supportPlacement S) := by rw [supportPlacement_range]; exact hi
  exact ⟨⟨i,hv⟩,(coordinateSplit S).symm_apply_apply (Sum.inr ⟨i,hv⟩)⟩

theorem extendSupportMatrix_supported (S : Finset (Fin n))
    (A : Matrix (Fin S.card) (Fin S.card) F) : HasCoordinateSupport S (extendSupportMatrix S A) := by
  classical
  intro i j h
  rw [← Matrix.submatrix_one_equiv (coordinateSplit S).symm]
  change blockIdentity S A ((coordinateSplit S).symm i) ((coordinateSplit S).symm j) =
    (1 : Matrix (CoordinateSplit S) _ F) ((coordinateSplit S).symm i) ((coordinateSplit S).symm j)
  rcases h with hi | hj
  · obtain ⟨u,hu⟩ := offWire_inv S hi
    rw [hu]
    rcases (coordinateSplit S).symm j with v|v <;> simp [blockIdentity,Matrix.one_apply]
  · obtain ⟨u,hu⟩ := offWire_inv S hj
    rw [hu]
    rcases (coordinateSplit S).symm i with v|v <;> simp [blockIdentity,Matrix.one_apply]

theorem extendSupportMatrix_det (S : Finset (Fin n)) (A : Matrix (Fin S.card) (Fin S.card) F) :
    (extendSupportMatrix S A).det = A.det := by
  classical
  rw [extendSupportMatrix,Matrix.det_submatrix_equiv_self,blockIdentity,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

theorem extendSupportMatrix_conjTr {σ : F ≃+* F}
    (S : Finset (Fin n)) (A : Matrix (Fin S.card) (Fin S.card) F) :
    conjTr σ (extendSupportMatrix S A) = extendSupportMatrix S (conjTr σ A) := by
  classical
  have hb : ((blockIdentity S A).map σ)ᵀ = blockIdentity S (conjTr σ A) := by
    unfold blockIdentity conjTr
    rw [Matrix.fromBlocks_map,Matrix.fromBlocks_transpose]
    simp
  have hs := congrArg (fun M : Matrix (CoordinateSplit S) (CoordinateSplit S) F =>
    M.submatrix (coordinateSplit S).symm (coordinateSplit S).symm) hb
  exact hs

/-- The standard subgroup supported on exactly the chosen coordinates. -/
def extendSupportSUid (S : Finset (Fin n)) (σ : F ≃+* F) :
    SUid σ S.card →* SUid σ n := by
  let h := extendSupportMatrixHom (F := F) S
  let f := (Units.map h).comp (SUid σ S.card).subtype
  refine f.codRestrict (SUid σ n) (fun A => ?_)
  have hdet := A.property.1
  have hU := A.property.2
  change (extendSupportMatrix S A.val.val).det = 1 ∧
    conjTr σ (extendSupportMatrix S A.val.val) * extendSupportMatrix S A.val.val = 1
  refine ⟨(extendSupportMatrix_det S _).trans hdet,?_⟩
  rw [extendSupportMatrix_conjTr]
  change h (conjTr σ A.val.val) * h A.val.val = 1
  rw [← map_mul,hU,map_one]

theorem extendSupportSUid_injective (S : Finset (Fin n)) (σ : F ≃+* F) :
    Function.Injective (extendSupportSUid S σ) := by
  intro A B h
  apply Subtype.ext
  apply Units.ext
  apply extendSupportMatrix_injective S
  exact congrArg (fun X : SUid σ n => X.val.val) h

theorem extendSupportSUid_supported (S : Finset (Fin n)) (σ : F ≃+* F) (g : SUid σ S.card) :
    HasCoordinateSupport S (extendSupportSUid S σ g).val.val :=
  extendSupportMatrix_supported S _

theorem extendSupportMatrix_mulVec_on (S : Finset (Fin n))
    (A : Matrix (Fin S.card) (Fin S.card) F) (x : Fin n → F) (i : Fin S.card) :
    (extendSupportMatrix S A *ᵥ x) (supportPlacement S i) =
      (A *ᵥ (x ∘ supportPlacement S)) i := by
  classical
  rw [extendSupportMatrix,Matrix.submatrix_mulVec_equiv,blockIdentity,Matrix.fromBlocks_mulVec]
  have hi : (coordinateSplit S).symm (supportPlacement S i) = Sum.inl i :=
    (coordinateSplit S).symm_apply_apply (Sum.inl i)
  simp only [Function.comp_apply, hi, Sum.elim_inl, Matrix.zero_mulVec, add_zero]
  rfl

theorem extendSupportMatrix_mulVec_off (S : Finset (Fin n))
    (A : Matrix (Fin S.card) (Fin S.card) F) (x : Fin n → F) (i : Fin n) (hi : i ∉ S) :
    (extendSupportMatrix S A *ᵥ x) i = x i := by
  classical
  obtain ⟨u,hu⟩ := offWire_inv S hi
  rw [extendSupportMatrix,Matrix.submatrix_mulVec_equiv,blockIdentity,Matrix.fromBlocks_mulVec]
  have hv : (coordinateSplit S) (Sum.inr u) = i := hu ▸ (coordinateSplit S).apply_symm_apply i
  simp only [Function.comp_apply,hu,Sum.elim_inr,Matrix.zero_mulVec,Matrix.one_mulVec,zero_add,
    Equiv.symm_symm,hv]

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
