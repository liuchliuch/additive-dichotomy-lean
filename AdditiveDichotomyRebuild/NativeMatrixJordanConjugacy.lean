import AdditiveDichotomyRebuild.NativeMatrixJordanDiagonal

/-! Normalize the diagonal of a full matrix Jordan equivalence, then
apply the coordinate matrix-unit calculation. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "A" => Matrix ι ι ℂ
local notation "B" => Matrix κ κ ℂ
local notation "E" => jordanMatrixUnit

theorem idempotent_anticommuting_zero (P Q : B) (hp : P*P=P)
    (h : P*Q+Q*P=0) : P*Q=0 := by
  have he : P*(P*Q+Q*P)*P=(2:ℂ) • (P*Q*P) := by
    calc
      _=(P*P)*Q*P+P*Q*(P*P) := by noncomm_ring
      _=_ := by rw [hp,two_smul]
  rw [h,Matrix.mul_zero,Matrix.zero_mul] at he
  have hz : P*Q*P=0 := (smul_eq_zero.mp he.symm).resolve_left (by norm_num)
  have hm : P*(P*Q+Q*P)=P*Q := by
    calc
      _=(P*P)*Q+P*Q*P := by noncomm_ring
      _=_ := by rw [hp,hz,add_zero]
  rwa [h,Matrix.mul_zero,eq_comm] at hm

/-- Nonzero pairwise orthogonal idempotents with as many labels as the
column dimension have common coordinate eigenvectors. -/
theorem matrix_orthogonal_idempotent_basis (P : ι→B)
    (hcard : Fintype.card ι=Fintype.card κ)
    (hP : ∀ i, P i*P i=P i) (hOrth : ∀ i j, i≠j→P i*P j=0) (hne : ∀ i, P i≠0) :
    ∃ b : Basis ι ℂ (κ→ℂ), ∀ i j,
      Matrix.toLinAlgEquiv' (P i) (b j)=if i=j then b j else 0 := by
  classical
  let L := Matrix.toLinAlgEquiv' (n:=κ) (R:=ℂ)
  have hw (i : ι) : ∃ v : κ→ℂ, L (P i) v≠0 := by
    by_contra! h
    apply hne i
    apply L.injective
    rw [map_zero]
    exact LinearMap.ext h
  choose v hv using hw
  let w (i : ι) := L (P i) (v i)
  have hProj (i j : ι) : L (P i) (w j)=if i=j then w j else 0 := by
    change L (P i) (L (P j) (v j))=_
    rw [←show L (P i*P j) (v j)=L (P i) (L (P j) (v j)) by rw [map_mul]; rfl]
    by_cases hij : i=j
    · subst j
      simp only [hP,ite_true,w]
    · rw [hOrth i j hij,map_zero,LinearMap.zero_apply,ite_eq_right hij]
  have hLI : LinearIndependent ℂ w := by
    refine linearIndependent_iff'.mpr fun s c hs i hi => ?_
    have h := congrArg (L (P i)) hs
    simp only [map_sum,map_smul,map_zero,hProj,smul_ite,smul_zero] at h
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by simp [Ne.symm hj])] at h
    exact (smul_eq_zero.mp (by simpa only [ite_true] using h)).resolve_right (hv i)
  have hspan : Submodule.span ℂ (Set.range w)=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hLI,Module.finrank_fintype_fun_eq_card,hcard]
  let b := Basis.mk hLI (by rw [hspan])
  have hb (j : ι) : b j=w j := Basis.mk_apply hLI _ j
  refine ⟨b,fun i j => ?_⟩
  simpa only [L,hb] using hProj i j

/-- Put the images of the diagonal matrix units in a single actual basis
of the target column space. -/
theorem matrix_jordan_diagonal_basis (Φ : A ≃ₗ[ℂ] B)
    (hcard : Fintype.card ι=Fintype.card κ)
    (hJ : ∀ M N, Φ (M*N+N*M)=Φ M*Φ N+Φ N*Φ M) :
    ∃ b : Basis ι ℂ (κ→ℂ), ∀ i,
      LinearMap.toMatrixAlgEquiv b (Matrix.toLinAlgEquiv' (Φ (E i i)))=E i i := by
  classical
  let P (i : ι) := Φ (E i i)
  let L := Matrix.toLinAlgEquiv' (n:=κ) (R:=ℂ)
  have hP (i : ι) : P i*P i=P i := by
    have he := hJ (E i i) (E i i)
    rw [jordanMatrixUnit_composable,map_add] at he
    have h : (2:ℂ) • (P i*P i-P i)=0 := by
      rw [two_smul]
      change _ = _
      linear_combination (norm := abel) -he
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by norm_num))
  have hOrth (i j : ι) (hij : i≠j) : P i*P j=0 := by
    have he := hJ (E i i) (E j j)
    rw [jordanMatrixUnit_uncomposable i i j j hij,jordanMatrixUnit_uncomposable j j i i hij.symm,
      zero_add,map_zero] at he
    exact idempotent_anticommuting_zero (P i) (P j) (hP i) he.symm
  have hne (i : ι) : P i≠0 := by
    intro he
    have hzero := Φ.injective (he.trans (map_zero Φ).symm)
    simpa [jordanMatrixUnit,Matrix.single_apply] using congrArg (fun M : A => M i i) hzero
  obtain ⟨b,hProj⟩ := matrix_orthogonal_idempotent_basis P hcard hP hOrth hne
  refine ⟨b,fun i => ?_⟩
  ext j k
  rw [LinearMap.toMatrixAlgEquiv_apply]
  change b.repr (Matrix.toLinAlgEquiv' (P i) (b k)) j=E i i j k
  rw [hProj]
  by_cases hik : i=k
  · subst k
    simp [jordanMatrixUnit,Matrix.single_apply,Basis.repr_self,Finsupp.single_apply,eq_comm]
  · simp [jordanMatrixUnit,Matrix.single_apply,hik]

/-- The literal linear or transpose-linear similarity of full complex
matrix Jordan algebras. The target basis records the actual coordinates. -/
theorem matrix_jordan_basis_conjugacy [Nontrivial ι] (Φ : A ≃ₗ[ℂ] B)
    (hcard : Fintype.card ι=Fintype.card κ)
    (hJ : ∀ M N, Φ (M*N+N*M)=Φ M*Φ N+Φ N*Φ M) :
    ∃ (b : Basis ι ℂ (κ→ℂ)) (D : Aˣ),
      ((∀ M, LinearMap.toMatrixAlgEquiv b (Matrix.toLinAlgEquiv' (Φ M))=(D:A)*M*(↑D⁻¹:A)) ∨
       (∀ M, (LinearMap.toMatrixAlgEquiv b (Matrix.toLinAlgEquiv' (Φ M)))ᵀ=(D:A)*M*(↑D⁻¹:A))) := by
  obtain ⟨b,hb⟩ := matrix_jordan_diagonal_basis Φ hcard hJ
  let Q := (Matrix.toLinAlgEquiv' (R:=ℂ) (n:=κ)).trans (LinearMap.toMatrixAlgEquiv b)
  let F := Φ.trans Q.toLinearEquiv
  have hF (M N : A) : F (M*N+N*M)=F M*F N+F N*F M := by
    change Q (Φ (M*N+N*M))=Q (Φ M)*Q (Φ N)+Q (Φ N)*Q (Φ M)
    rw [hJ,map_add,map_mul,map_mul]
  rcases matrix_jordan_diagonal_similarity F hF hb with ⟨D,hD⟩ | ⟨D,hD⟩
  · exact ⟨b,D,Or.inl hD⟩
  · exact ⟨b,D,Or.inr hD⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
