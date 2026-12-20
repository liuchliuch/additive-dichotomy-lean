import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryOppositionComplement
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryRootGramIsometry

/-! Matching nonorthogonal root products and the positive-corner
complement determine every Jordan product of a fixed root. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
open scoped BigOperators Matrix ComplexOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "A" => Matrix ι ι ℂ
local notation "A'" => Matrix κ κ ℂ

def matrixJordanLeft {J : Type*} [Fintype J] (T : Matrix J J ℂ) :
    Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ :=
  (1/2:ℂ) • (LinearMap.mulLeft ℂ T+LinearMap.mulRight ℂ T)

@[simp] theorem matrixJordanLeft_apply {J : Type*} [Fintype J] (T M : Matrix J J ℂ) :
    matrixJordanLeft T M=(1/2:ℂ) • (T*M+M*T) := rfl

/-- The trace corner of a Hermitian root is closed under adjoints. -/
theorem axialCorner_conjTranspose_mem (T M : A) (hT : T*T=1) (hh : T.IsHermitian)
    (hM : M ∈ axialTracelessPositiveCorner T) : Mᴴ ∈ axialTracelessPositiveCorner T := by
  obtain ⟨⟨hl,hr⟩,ht⟩ := (mem_axialTracelessPositiveCorner T M hT).mp hM
  apply (mem_axialTracelessPositiveCorner T Mᴴ hT).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa only [Matrix.conjTranspose_mul,show Tᴴ=T from hh] using congrArg Matrix.conjTranspose hr
  · simpa only [Matrix.conjTranspose_mul,show Tᴴ=T from hh] using congrArg Matrix.conjTranspose hl
  · rw [Matrix.trace_conjTranspose,ht,star_zero]

/-- The opposition span and its actual positive corner decompose the
full matrix space once the trace-annihilator equality is available. -/
theorem opposition_sup_axialCorner_eq_top (S : Submodule ℂ A) (T : A)
    (hT : T*T=1) (hh : T.IsHermitian)
    (hC : matrixTraceBilin.orthogonal S=axialTracelessPositiveCorner T) :
    S ⊔ axialTracelessPositiveCorner T=⊤ := by
  let C := axialTracelessPositiveCorner T
  have hd : Disjoint S C := by
    rw [Submodule.disjoint_def]
    intro M hM hMC
    have hs := axialCorner_conjTranspose_mem T M hT hh hMC
    rw [←hC] at hs
    exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (hs M hM)
  have hdim := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B:=matrixTraceBilin) S
  rw [hC,matrixTraceBilin_nondegenerate.ker_eq_bot,inf_bot_eq,finrank_bot,add_zero] at hdim
  exact Submodule.eq_top_of_disjoint S C hdim.ge hd

/-- A unital trace comparison that agrees on the nonorthogonal products
intertwines the Jordan action of the fixed root on the entire algebra. -/
theorem unitary_axis_jordan_comparison (Φ : A ≃ₗ[ℂ] A') (T : A) (T' : A')
    (R : X→A) (R' : X→A') (hΦ₁ : Φ 1=1) (hΦT : Φ T=T') (hΦR : ∀ i, Φ (R i)=R' i)
    (hΦtr : ∀ M N, (Φ M*Φ N).trace=(M*N).trace)
    (hT : T*T=1) (hT' : T'*T'=1) (hh : T.IsHermitian)
    (hR : ∀ i, T*R i+R i*T=-(1:A)-T-R i-T*R i*T)
    (hR' : ∀ i, T'*R' i+R' i*T'=-(1:A')-T'-R' i-T'*R' i*T')
    (hthird : ∀ i, Φ (T*R i*T)=T'*R' i*T')
    (hC : matrixTraceBilin.orthogonal (Submodule.span ℂ ({1,T} ∪ Set.range R : Set A))=
      axialTracelessPositiveCorner T)
    (hC' : matrixTraceBilin.orthogonal (Submodule.span ℂ ({1,T'} ∪ Set.range R' : Set A'))=
      axialTracelessPositiveCorner T') :
    ∀ M, Φ (matrixJordanLeft T M)=matrixJordanLeft T' (Φ M) := by
  let S := Submodule.span ℂ ({1,T} ∪ Set.range R : Set A)
  let S' := Submodule.span ℂ ({1,T'} ∪ Set.range R' : Set A')
  let C := axialTracelessPositiveCorner T
  let C' := axialTracelessPositiveCorner T'
  let D := Φ.toLinearMap.comp (matrixJordanLeft T)-(matrixJordanLeft T').comp Φ.toLinearMap
  have hΦS : S.map Φ.toLinearMap=S' := by
    dsimp only [S,S']
    rw [Submodule.map_span,Set.image_union,Set.image_insert_eq,Set.image_singleton,← Set.range_comp]
    simp only [LinearEquiv.coe_coe,hΦ₁,hΦT]
    rw [show (Φ : A → A') ∘ R = R' from funext hΦR]
  have hS : S ≤ D.ker := by
    apply Submodule.span_le.mpr
    intro M hM
    apply LinearMap.mem_ker.mpr
    change Φ (matrixJordanLeft T M)-matrixJordanLeft T' (Φ M)=0
    rw [sub_eq_zero]
    rcases hM with h | ⟨i,rfl⟩
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · simp only [matrixJordanLeft_apply,Matrix.mul_one,Matrix.one_mul,hΦ₁,map_smul,map_add,hΦT]
      · simp only [matrixJordanLeft_apply,hT,map_smul,map_add,hΦ₁,hΦT,hT']
    · have h := congrArg Φ (hR i)
      simp only [map_sub,map_neg,hΦ₁,hΦT,hΦR,hthird] at h
      simp only [matrixJordanLeft_apply,map_smul,hΦR]
      rw [h,hR']
  have hCC (M : A) (hM : M ∈ C) : Φ M ∈ C' := by
    change Φ M ∈ axialTracelessPositiveCorner T'
    rw [←hC']
    intro N hN
    change N ∈ S' at hN
    rw [←hΦS] at hN
    obtain ⟨B,hB,rfl⟩ := hN
    change (Φ B*Φ M).trace=0
    rw [hΦtr]
    change M ∈ axialTracelessPositiveCorner T at hM
    rw [←hC] at hM
    exact hM B hB
  have hP : C ≤ D.ker := by
    intro M hM
    obtain ⟨⟨hl,hr⟩,-⟩ := (mem_axialTracelessPositiveCorner T M hT).mp hM
    obtain ⟨⟨hl',hr'⟩,-⟩ := (mem_axialTracelessPositiveCorner T' (Φ M) hT').mp (hCC M hM)
    change Φ (matrixJordanLeft T M)-matrixJordanLeft T' (Φ M)=0
    rw [matrixJordanLeft_apply,matrixJordanLeft_apply,
      unitary_jordan_positive_corner_identity T M hr hl,
      unitary_jordan_positive_corner_identity T' (Φ M) hr' hl',sub_self]
  have hAll : (⊤ : Submodule ℂ A) ≤ D.ker := by
    rw [←opposition_sup_axialCorner_eq_top S T hT hh hC]
    exact sup_le hS hP
  intro M
  have h := hAll (show M ∈ (⊤ : Submodule ℂ A) from Submodule.mem_top)
  exact sub_eq_zero.mp h

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
