import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.PosDef
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryCornerDimension

/-! The dimension bound on opposite roots makes their trace annihilator
exactly the traceless positive corner of the fixed root. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ

/-- The nondegenerate trace form on the actual source matrix space. -/
def matrixTraceBilin : LinearMap.BilinForm ℂ A where
  toFun M := (Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mulLeft ℂ M)
  map_add' M N := by
    apply LinearMap.ext
    intro U
    change ((M+N)*U).trace=(M*U).trace+(N*U).trace
    rw [Matrix.add_mul,Matrix.trace_add]
  map_smul' c M := by
    apply LinearMap.ext
    intro U
    change ((c • M)*U).trace=c • (M*U).trace
    rw [Matrix.smul_mul,Matrix.trace_smul]

@[simp] theorem matrixTraceBilin_apply (M N : A) : matrixTraceBilin M N=(M*N).trace := rfl

theorem matrixTraceBilin_nondegenerate : (matrixTraceBilin (ι:=ι)).Nondegenerate := by
  constructor
  · intro M h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro N
    rw [Matrix.zero_mul,Matrix.trace_zero]
    exact h N
  · intro M h
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro N
    rw [Matrix.mul_zero,Matrix.trace_zero]
    exact h N

/-- The positive projector of a literal root. -/
def axialPositiveProjector (T : A) : A := (1/2:ℂ) • (1+T)

/-- The trace-zero part of the positive matrix corner of an axis. -/
def axialTracelessPositiveCorner (T : A) : Submodule ℂ A :=
  (matrixSandwich (axialPositiveProjector T) (axialPositiveProjector T)).range ⊓
    (Matrix.traceLinearMap ι ℂ ℂ).ker

private theorem axialProjector_fixes (T : A) (hT : T*T=1) :
    T*axialPositiveProjector T=axialPositiveProjector T ∧
      axialPositiveProjector T*T=axialPositiveProjector T := by
  constructor
  · simp only [axialPositiveProjector,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,hT]
    rw [add_comm T]
  · simp only [axialPositiveProjector,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,hT]
    rw [add_comm T]

theorem axialPositiveProjector_idempotent (T : A) (hT : T*T=1) :
    axialPositiveProjector T * axialPositiveProjector T = axialPositiveProjector T := by
  let P := axialPositiveProjector T
  change P*P=P
  rw [show P*P = ((1/2:ℂ) • (1+T))*P from rfl,Matrix.smul_mul,Matrix.add_mul,
    Matrix.one_mul,show T*P=P from (axialProjector_fixes T hT).1]
  module

theorem mem_axialTracelessPositiveCorner (T M : A) (hT : T*T=1) :
    M ∈ axialTracelessPositiveCorner T ↔ (T*M=M ∧ M*T=M) ∧ M.trace=0 := by
  let P := axialPositiveProjector T
  change (M ∈ (matrixSandwich P P).range ∧ M.trace=0) ↔ _
  rw [matrixCorner_mem_iff P M (axialPositiveProjector_idempotent T hT)]
  constructor
  · rintro ⟨⟨hl,hr⟩,ht⟩
    refine ⟨⟨?_,?_⟩,ht⟩
    · calc
        T*M=T*(P*M) := by rw [hl]
        _=M := by rw [←Matrix.mul_assoc,(axialProjector_fixes T hT).1,hl]
    · calc
        M*T=(M*P)*T := by rw [hr]
        _=M := by rw [Matrix.mul_assoc,(axialProjector_fixes T hT).2,hr]
  · rintro ⟨⟨hl,hr⟩,ht⟩
    refine ⟨⟨?_,?_⟩,ht⟩
    · change ((1/2:ℂ) • (1+T))*M=M
      rw [Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,hl]
      module
    · change M*((1/2:ℂ) • (1+T))=M
      rw [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,hr]
      module

/-- Once the opposition span has the required dimension, its trace
annihilator is the actual traceless positive corner. -/
theorem opposition_orthogonal_eq_axialCorner {X : Type*} (R : X→A) (T : A)
    (hT : T*T=1) (b : ℕ) (hb : 0 < b) (htr : (axialPositiveProjector T).trace=(b:ℂ))
    (hOpp : ∀ i, T*R i+R i*T=-(1:A)-T-R i-T*R i*T)
    (hdim : Fintype.card ι ^ 2 ≤ finrank ℂ (Submodule.span ℂ ({1,T} ∪ Set.range R : Set A))+(b^2-1)) :
    matrixTraceBilin.orthogonal (Submodule.span ℂ ({1,T} ∪ Set.range R : Set A)) =
      axialTracelessPositiveCorner T := by
  let C := axialTracelessPositiveCorner T
  let S := Submodule.span ℂ ({1,T} ∪ Set.range R : Set A)
  have hi : C ≤ matrixTraceBilin.orthogonal S := by
    intro M hM
    obtain ⟨⟨hTM,hMT⟩,htrM⟩ := (mem_axialTracelessPositiveCorner T M hT).mp hM
    let g : A →ₗ[ℂ] ℂ := matrixTraceBilin M
    have hker : S ≤ g.ker := by
      apply Submodule.span_le.mpr
      intro N hN
      change (M*N).trace=0
      rcases hN with hN | ⟨i,rfl⟩
      · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hN
        rcases hN with rfl | rfl <;> simp [hMT,htrM]
      · exact nonorthogonal_positive_corner_trace_zero T (R i) M (hOpp i) hMT hTM htrM
    intro N hN
    change (N*M).trace=0
    rw [Matrix.trace_mul_comm]
    exact hker hN
  symm
  apply Submodule.eq_of_le_of_finrank_le hi
  rw [LinearMap.BilinForm.finrank_orthogonal matrixTraceBilin_nondegenerate]
  change finrank ℂ A - finrank ℂ S ≤ finrank ℂ C
  have hc : finrank ℂ C=b^2-1 := matrixCorner_traceZero_finrank _
    (axialPositiveProjector_idempotent T hT) b hb htr
  rw [hc,Module.finrank_matrix,finrank_self,mul_one,←pow_two]
  change Fintype.card ι ^ 2 ≤ finrank ℂ S+(b^2-1) at hdim
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
