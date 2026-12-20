import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryJordanComparison

/-! The full unitary transvection data determine the Jordan algebra of
an actual source and that of a second family with the same labeled Gram. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {X ι κ : Type*} [Fintype X] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "A" => Matrix ι ι ℂ
local notation "B" => Matrix κ κ ℂ

private theorem rootSynthesis_range {J : Type*} [Fintype J] (R : X → Matrix J J ℂ) :
    (rootSynthesis R).range = Submodule.span ℂ (Set.range R) := by
  classical
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [rootSynthesis_apply]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨Pi.single j 1,?_⟩
    simp [Pi.single_apply]

/-- A labeled family of the same matrix degree and Gram as a spanning
source spans its own algebra. No moment condition on the target is needed. -/
theorem root_gram_spans_target (R : X → A) (S : X → B)
    (hcard : Fintype.card ι=Fintype.card κ)
    (hR : Submodule.span ℂ (Set.range R)=⊤)
    (hG : ∀ i j, (R i*R j).trace=(S i*S j).trace) :
    Submodule.span ℂ (Set.range S)=⊤ := by
  let f := rootSynthesis R
  let g := rootSynthesis S
  have hker : g.ker ≤ f.ker := by
    intro v hv
    change g v=0 at hv
    change f v=0
    let L : A →ₗ[ℂ] ℂ := matrixTraceBilin (f v)
    have hL : Submodule.span ℂ (Set.range R) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change (f v*R j).trace=0
      have he : (f v*R j).trace=(g v*S j).trace := by
        simp only [f,g,rootSynthesis_apply,Matrix.sum_mul,Matrix.smul_mul,
          Matrix.trace_sum,Matrix.trace_smul,hG]
      rw [he,hv,Matrix.zero_mul,Matrix.trace_zero]
    rw [hR] at hL
    exact matrixTraceBilin_nondegenerate.1 _ (fun M =>
      hL (show M ∈ (⊤ : Submodule ℂ A) from Submodule.mem_top))
  have hf : f.range=⊤ := (rootSynthesis_range R).trans hR
  have hd : finrank ℂ A=finrank ℂ B := by rw [Module.finrank_matrix,Module.finrank_matrix,hcard]
  have hfRank := f.finrank_range_add_finrank_ker
  have hgRank := g.finrank_range_add_finrank_ker
  rw [hf,finrank_top,hd] at hfRank
  have hk := Submodule.finrank_mono hker
  have hb := Submodule.finrank_le g.range
  have heq : finrank ℂ g.range=finrank ℂ B := by omega
  exact (rootSynthesis_range S).symm.trans (Submodule.eq_top_of_finrank_eq heq)

/-- The Jordan comparison applies to a canonical root family with directly
computed traces, equivariance and Jordan products. -/
theorem unitary_root_families_jordan_equiv
    (R : X → A) (S : X → B) (opposite : X → X → Prop) (third : X → X → X)
    (hcard : Fintype.card ι=Fintype.card κ)
    (hR : Submodule.span ℂ (Set.range R)=⊤)
    (htrace : ∀ i, (R i).trace=(S i).trace)
    (hGram : ∀ i j, (R i*R j).trace=(S i*S j).trace)
    (hR₂ : ∀ i, R i*R i=1) (hS₂ : ∀ i, S i*S i=1)
    (hRherm : ∀ i, (R i).IsHermitian)
    (hRthird : ∀ i j, opposite i j → R i*R j*R i=R (third i j))
    (hSthird : ∀ i j, opposite i j → S i*S j*S i=S (third i j))
    (hRJ : ∀ i j, opposite i j → R i*R j+R j*R i=-(1:A)-R i-R j-R i*R j*R i)
    (hSJ : ∀ i j, opposite i j → S i*S j+S j*S i=-(1:B)-S i-S j-S i*S j*S i)
    (b : ℕ) (hb : 0<b) (hproj : ∀ i, (axialPositiveProjector (R i)).trace=(b:ℂ))
    (hdim : ∀ i, Fintype.card ι^2 ≤
      finrank ℂ (Submodule.span ℂ ({1,R i} ∪ Set.range (fun j : {j // opposite i j} => R j.val) : Set A))+(b^2-1)) :
    ∃ Φ : A ≃ₗ[ℂ] B,
      Φ 1=1 ∧ (∀ i, Φ (R i)=S i) ∧ (∀ M N, (Φ M*Φ N).trace=(M*N).trace) ∧
      ∀ M N, Φ (M*N+N*M)=Φ M*Φ N+Φ N*Φ M := by
  classical
  have hS := root_gram_spans_target R S hcard hR hGram
  obtain ⟨Φ,hΦ,hΦ₁,hΦtr⟩ := root_gram_trace_isometry R S hR hS htrace hGram
  have hAxial (i : X) (M : A) :
      Φ (matrixJordanLeft (R i) M)=matrixJordanLeft (S i) (Φ M) := by
    let Y := {j : X // opposite i j}
    let T := R i
    let T' := S i
    let D (j : Y) := R j.val
    let D' (j : Y) := S j.val
    let P := Submodule.span ℂ ({1,T} ∪ Set.range D : Set A)
    let P' := Submodule.span ℂ ({1,T'} ∪ Set.range D' : Set B)
    have hΦP : P.map Φ.toLinearMap=P' := by
      dsimp only [P,P',T,T',D,D']
      rw [Submodule.map_span,Set.image_union,Set.image_insert_eq,Set.image_singleton,← Set.range_comp]
      simp only [LinearEquiv.coe_coe,hΦ₁,hΦ]
      rw [show (Φ : A → B) ∘ (fun j : {j // opposite i j} => R j.val) =
        (fun j : {j // opposite i j} => S j.val) from funext (fun j => hΦ j.val)]
    have hDim : finrank ℂ P=finrank ℂ P' := by
      rw [←hΦP]
      exact (Submodule.equivMapOfInjective Φ.toLinearMap Φ.injective P).finrank_eq
    have hPdim : Fintype.card κ^2 ≤ finrank ℂ P'+(b^2-1) := by
      rw [←hcard,←hDim]
      exact hdim i
    have hproj' : (axialPositiveProjector T').trace=(b:ℂ) := by
      have he := hproj i
      simp only [axialPositiveProjector,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_one,
        hcard,htrace] at he
      simpa only [T',axialPositiveProjector,Matrix.trace_smul,Matrix.trace_add,
        Matrix.trace_one] using he
    have hC := opposition_orthogonal_eq_axialCorner D T (hR₂ i) b hb (hproj i)
      (fun j => hRJ i j.val j.property) (hdim i)
    have hC' := opposition_orthogonal_eq_axialCorner D' T' (hS₂ i) b hb hproj'
      (fun j => hSJ i j.val j.property) hPdim
    exact unitary_axis_jordan_comparison Φ T T' D D' hΦ₁ (hΦ i) (fun j => hΦ j.val) hΦtr
      (hR₂ i) (hS₂ i) (hRherm i) (fun j => hRJ i j.val j.property) (fun j => hSJ i j.val j.property)
      (fun j => by rw [show T*D j*T=R (third i j.val) from hRthird i j.val j.property,
        hΦ,show T'*D' j*T'=S (third i j.val) from hSthird i j.val j.property]) hC hC' M
  refine ⟨Φ,hΦ₁,hΦ,hΦtr,?_⟩
  intro M N
  let H := Φ.toLinearMap.comp (matrixJordanLeft N)-(matrixJordanLeft (Φ N)).comp Φ.toLinearMap
  have hTop : Submodule.span ℂ (Set.range R) ≤ H.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change Φ (matrixJordanLeft N (R i))-matrixJordanLeft (Φ N) (Φ (R i))=0
    have he := hAxial i N
    simp only [matrixJordanLeft_apply] at he ⊢
    rw [hΦ i,add_comm (N*R i),add_comm (Φ N*S i),he,sub_self]
  rw [hR] at hTop
  have he := hTop (show M ∈ (⊤ : Submodule ℂ A) from Submodule.mem_top)
  change Φ (matrixJordanLeft N M)-matrixJordanLeft (Φ N) (Φ M)=0 at he
  rw [sub_eq_zero,matrixJordanLeft_apply,matrixJordanLeft_apply,map_smul,
      add_comm (N*M),add_comm (Φ N*Φ M)] at he
  exact (smul_right_injective B (by norm_num : (1/2:ℂ) ≠ 0)) he

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
