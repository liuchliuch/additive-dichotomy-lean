import AdditiveDichotomyRebuild.NativeMatrixFormFixedSandwich
import AdditiveDichotomyRebuild.NativeMatrixUnitaryFormTripleTrace

/-! Labeled involutions recover the Jordan product on the two fixed
matrix spaces from their pair traces and conjugation actions. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Matrix NativeExtraspecialOperatorBasis
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype X]

private theorem linearMap_eq_of_spanning {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {Y : Type*} (v : Y→V)
    (hv : Submodule.span ℂ (Set.range v)=⊤) (f g : V→ₗ[ℂ]W) (h : ∀ y, f (v y)=g (v y)) : f=g := by
  have he : Submodule.span ℂ (Set.range v)≤(f-g).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact LinearMap.mem_ker.mpr (by change f (v y)-g (v y)=0; rw [h,sub_self])
  apply LinearMap.ext
  intro w
  rw [hv] at he
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (he (Submodule.mem_top : w∈(⊤:Submodule ℂ V))))

private def fixedJordanLeft (B : MatUnit ι) (M : formFixedMatrices B) :
    formFixedMatrices B→ₗ[ℂ]formFixedMatrices B where
  toFun := formFixedJordan B M
  map_add' X Y := by
    apply Subtype.ext
    change M.val*(X.val+Y.val)+(X.val+Y.val)*M.val=_
    rw [Matrix.mul_add,Matrix.add_mul]
    change _=(M.val*X.val+X.val*M.val)+(M.val*Y.val+Y.val*M.val)
    abel
  map_smul' c X := by
    apply Subtype.ext
    change M.val*(c•X.val)+(c•X.val)*M.val=c•(M.val*X.val+X.val*M.val)
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_add]

private theorem formFixedJordan_comm (B : MatUnit ι) (M N : formFixedMatrices B) :
    formFixedJordan B M N=formFixedJordan B N M := Subtype.ext (add_comm _ _)

/-- On the identity-charge dimension and sign, a matched labeled family
with the root conjugation relations determines the whole fixed Jordan algebra. -/
theorem psu_form_root_jordan_equiv
    (B : MatUnit ι) (C : MatUnit κ) {d a : ℕ} (ha : 8∣a) {s : ℤ} (hs : s=1 ∨ s= -1)
    (hD : 3*(d:ℤ)=4*(a:ℤ)+2*s) (hι : Fintype.card ι=d) (hκ : Fintype.card κ=d)
    (hB : (B:Mat ι).transpose=(s:ℂ)•(B:Mat ι)) (hC : (C:Mat κ).transpose=(s:ℂ)•(C:Mat κ))
    (R : X→formFixedMatrices B) (S : X→formFixedMatrices C) (orth : X→X→Prop) (third : X→X→X)
    (hSpan : Submodule.span ℂ (insert (formFixedOne B) (Set.range R))=⊤)
    (hR₂ : ∀ i, (R i).val^2=1) (hS₂ : ∀ i, (S i).val^2=1)
    (hRtr : ∀ i, (R i).val.trace=(d:ℂ)-2*(a:ℂ)) (hStr : ∀ i, (S i).val.trace=(d:ℂ)-2*(a:ℂ))
    (hGram : ∀ i j, ((R i).val*(R j).val).trace=((S i).val*(S j).val).trace)
    (hOrth : ∀ {i j}, i≠j→ orth i j→((R i).val*(R j).val).trace=(d:ℂ)-(a:ℂ))
    (hcR : ∀ i j, orth i j→ Commute (R i).val (R j).val) (hcS : ∀ i j, orth i j→ Commute (S i).val (S j).val)
    (hRconj : ∀ i j, (R i).val*(R j).val*(R i).val=(R (third i j)).val)
    (hSconj : ∀ i j, (S i).val*(S j).val*(S i).val=(S (third i j)).val)
    (hRJ : ∀ i j, ¬orth i j→(R i).val*(R j).val+(R j).val*(R i).val= -(1:Mat ι)-(R i).val-(R j).val-(R (third i j)).val)
    (hSJ : ∀ i j, ¬orth i j→(S i).val*(S j).val+(S j).val*(S i).val= -(1:Mat κ)-(S i).val-(S j).val-(S (third i j)).val) :
    ∃ Φ : formFixedMatrices B≃ₗ[ℂ]formFixedMatrices C,
      Φ (formFixedOne B)=formFixedOne C ∧ (∀ i, Φ (R i)=S i) ∧
      ∀ M N, Φ (formFixedJordan B M N)=formFixedJordan C (Φ M) (Φ N) := by
  classical
  have hs₂ : (s:ℂ)^2=1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hBi := formAdjoint_involutive B hs₂ hB
  have hCi := formAdjoint_involutive C hs₂ hC
  let R₀ : Option X→formFixedMatrices B := fun i => i.elim (formFixedOne B) R
  let S₀ : Option X→formFixedMatrices C := fun i => i.elim (formFixedOne C) S
  have hSpan₀ : Submodule.span ℂ (Set.range R₀)=⊤ := by
    have hrange : Set.range R₀=insert (formFixedOne B) (Set.range R) := by
      ext M
      constructor
      · rintro ⟨i,rfl⟩
        cases i with
        | none => exact Set.mem_insert _ _
        | some j => exact Set.mem_insert_of_mem _ ⟨j,rfl⟩
      · rintro (rfl | ⟨j,rfl⟩)
        · exact ⟨none,rfl⟩
        · exact ⟨some j,rfl⟩
    rwa [hrange]
  have hDim : finrank ℂ (formFixedMatrices B)=finrank ℂ (formFixedMatrices C) := by
    have hb := finrank_formFixedMatrices B hs₂ hB
    have hc := finrank_formFixedMatrices C hs₂ hC
    rw [hι] at hb
    rw [hκ] at hc
    exact_mod_cast hb.trans hc.symm
  have hGram₀ (i j : Option X) : ((R₀ i).val*(R₀ j).val).trace=((S₀ i).val*(S₀ j).val).trace := by
    cases i <;> cases j <;> simp [R₀,S₀,formFixedOne,hι,hκ,hRtr,hStr,hGram]
  obtain ⟨Φ,hΦ,hΦG⟩ := formFixed_gram_trace_isometry B C hBi hCi R₀ S₀ hSpan₀ hDim hGram₀
  have hOp (i : X) : Φ.conj (formFixedSandwich B (R i))=formFixedSandwich C (S i) := by
    have hComm : Φ.toLinearMap.comp (formFixedSandwich B (R i))=
        (formFixedSandwich C (S i)).comp Φ.toLinearMap := by
      apply linearMap_eq_of_spanning R₀ hSpan₀
      intro j
      change Φ (formFixedSandwich B (R i) (R₀ j))=formFixedSandwich C (S i) (Φ (R₀ j))
      rw [hΦ]
      cases j with
      | none =>
        have h₁ : formFixedSandwich B (R i) (formFixedOne B)=formFixedOne B := by
          apply Subtype.ext
          change (R i).val*1*(R i).val=1
          rw [Matrix.mul_one,←pow_two,hR₂]
        have h₂ : formFixedSandwich C (S i) (formFixedOne C)=formFixedOne C := by
          apply Subtype.ext
          change (S i).val*1*(S i).val=1
          rw [Matrix.mul_one,←pow_two,hS₂]
        change Φ (formFixedSandwich B (R i) (formFixedOne B))=formFixedSandwich C (S i) (formFixedOne C)
        rw [h₁,h₂]
        exact hΦ none
      | some j =>
        have h₁ : formFixedSandwich B (R i) (R j)=R (third i j) := Subtype.ext (hRconj i j)
        have h₂ : formFixedSandwich C (S i) (S j)=S (third i j) := Subtype.ext (hSconj i j)
        change Φ (formFixedSandwich B (R i) (R j))=formFixedSandwich C (S i) (S j)
        rw [h₁,h₂]
        exact hΦ (some (third i j))
    apply LinearMap.ext
    intro M
    obtain ⟨N,rfl⟩ := Φ.surjective M
    rw [LinearEquiv.conj_apply_apply,Φ.symm_apply_apply]
    exact LinearMap.congr_fun hComm N
  have hSquared (i j k : X) (hij : orth i j) (hjk : orth j k) (hki : orth k i) :
      ((R i).val*(R j).val*(R k).val).trace^2=((S i).val*(S j).val*(S k).val).trace^2 := by
    let R₃ := formFixedCommutingTriple B (R i) (R j) (R k) (hcR i j hij) (hcR k i hki).symm (hcR j k hjk)
    let S₃ := formFixedCommutingTriple C (S i) (S j) (S k) (hcS i j hij) (hcS k i hki).symm (hcS j k hjk)
    have hR₃ : R₃.val^2=1 := by
      change ((R i).val*(R j).val*(R k).val)^2=1
      rw [((hcR k i hki).symm.mul_left (hcR j k hjk)).mul_pow,(hcR i j hij).mul_pow,hR₂,hR₂,hR₂,one_mul,one_mul]
    have hS₃ : S₃.val^2=1 := by
      change ((S i).val*(S j).val*(S k).val)^2=1
      rw [((hcS k i hki).symm.mul_left (hcS j k hjk)).mul_pow,(hcS i j hij).mul_pow,hS₂,hS₂,hS₂,one_mul,one_mul]
    have he : Φ.conj (formFixedSandwich B R₃)=formFixedSandwich C S₃ := by
      dsimp only [R₃,S₃]
      rw [formFixedSandwich_commutingTriple,formFixedSandwich_commutingTriple]
      simp only [Module.End.mul_eq_comp,LinearEquiv.conj_comp,hOp]
    have h := LinearMap.trace_conj' (formFixedSandwich B R₃) Φ
    rw [he,formFixedSandwich_involution_trace C hs₂ hC S₃ hS₃,
      formFixedSandwich_involution_trace B hs₂ hB R₃ hR₃,hι,hκ] at h
    change R₃.val.trace^2=S₃.val.trace^2
    linear_combination -2*h
  have hTriple := psu_form_root_triple_trace_eq ha hs hD hι hκ (fun i => (R i).val) (fun i =>(S i).val) orth third
    hR₂ hS₂ hRtr hStr hGram hOrth hcR hcS hRJ hSJ hSquared
  have hTriple₀ (i j k : Option X) : formRootTripleTrace (R₀ i).val (R₀ j).val (R₀ k).val=
      formRootTripleTrace (S₀ i).val (S₀ j).val (S₀ k).val := by
    cases i with
    | none =>
      cases j <;> cases k <;>
        simp [R₀,S₀,formRootTripleTrace,formFixedOne,Matrix.add_mul,Matrix.trace_add,hι,hκ,hRtr,hStr,hGram]
    | some i =>
      cases j with
      | none =>
        cases k <;>
          simp [R₀,S₀,formRootTripleTrace,formFixedOne,Matrix.add_mul,Matrix.trace_add,hι,hκ,hRtr,hStr,hGram]
      | some j =>
        cases k with
        | none =>
          simp [R₀,S₀,formRootTripleTrace,formFixedOne,Matrix.add_mul,Matrix.trace_add,hι,hκ,hRtr,hStr,hGram]
        | some k => exact hTriple i j k
  have hJ (i j : Option X) : Φ (formFixedJordan B (R₀ i) (R₀ j))=formFixedJordan C (S₀ i) (S₀ j) := by
    apply sub_eq_zero.mp
    let P := Φ (formFixedJordan B (R₀ i) (R₀ j))-formFixedJordan C (S₀ i) (S₀ j)
    change P=0
    apply formFixed_trace_separates C hCi P
    let f : formFixedMatrices B→ₗ[ℂ]ℂ :=
      { toFun := fun M => (P.val*(Φ M).val).trace
        map_add' := fun _ _ => by simp [Matrix.mul_add,Matrix.trace_add]
        map_smul' := fun _ _ => by simp [Matrix.mul_smul,Matrix.trace_smul] }
    have hf : f=0 := by
      apply linearMap_eq_of_spanning R₀ hSpan₀
      intro k
      change (P.val*(Φ (R₀ k)).val).trace=0
      change (((Φ (formFixedJordan B (R₀ i) (R₀ j))).val-
          (formFixedJordan C (S₀ i) (S₀ j)).val)*(Φ (R₀ k)).val).trace=0
      rw [Matrix.sub_mul,Matrix.trace_sub,hΦG,hΦ]
      exact sub_eq_zero.mpr (hTriple₀ i j k)
    intro M
    obtain ⟨N,rfl⟩ := Φ.surjective M
    exact LinearMap.congr_fun hf N
  have hExtend (i : Option X) (N : formFixedMatrices B) :
      Φ (formFixedJordan B (R₀ i) N)=formFixedJordan C (S₀ i) (Φ N) := by
    have h : Φ.toLinearMap.comp (fixedJordanLeft B (R₀ i))=
        (fixedJordanLeft C (S₀ i)).comp Φ.toLinearMap := by
      apply linearMap_eq_of_spanning R₀ hSpan₀
      intro j
      change Φ (formFixedJordan B (R₀ i) (R₀ j))=
        formFixedJordan C (S₀ i) (Φ (R₀ j))
      rw [hΦ]
      exact hJ i j
    exact LinearMap.congr_fun h N
  refine ⟨Φ,hΦ none,fun i => hΦ (some i),?_⟩
  intro M N
  have he : Φ.toLinearMap.comp (fixedJordanLeft B N)=
      (fixedJordanLeft C (Φ N)).comp Φ.toLinearMap := by
    apply linearMap_eq_of_spanning R₀ hSpan₀
    intro i
    change Φ (formFixedJordan B N (R₀ i))=formFixedJordan C (Φ N) (Φ (R₀ i))
    rw [formFixedJordan_comm B N,formFixedJordan_comm C (Φ N),hΦ]
    exact hExtend i N
  rw [formFixedJordan_comm B M,formFixedJordan_comm C (Φ M)]
  exact LinearMap.congr_fun he M

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
