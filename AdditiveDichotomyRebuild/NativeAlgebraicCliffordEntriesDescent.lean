import AdditiveDichotomyRebuild.CollectiveAlgebraicFrame

/-! Algebraic descent for actual complex homogeneous matrix equations.
One coefficient functional is used for every equation simultaneously. -/
namespace AdditiveDichotomyRebuild.NativeAlgebraicCliffordEntriesDescent
open CollectiveConservation
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- A nonzero complex kernel vector for algebraic coefficients has a nonzero
algebraic kernel vector, with no finiteness requirement on the row type. -/
theorem complex_kernel_descent {J I : Type*} [Fintype I]
    (A : J → I → ℂ) (hA : ∀ j i, IsAlgebraic ℚ (A j i))
    (v : I → ℂ) (hv : v ≠ 0)
    (hker : ∀ j, ∑ i, A j i * v i = 0) :
    ∃ w : I → ℂ, w ≠ 0 ∧ (∀ i, IsAlgebraic ℚ (w i)) ∧
      ∀ j, ∑ i, A j i * w i = 0 := by
  classical
  let K : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ
  let b := Module.Basis.ofVectorSpace K ℂ
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    apply hv
    funext i
    exact (by simpa only [not_exists, not_not] using h : ∀ i, v i = 0) i
  have hb : b.repr (v i₀) ≠ 0 := by
    intro he
    apply hi₀
    apply b.repr.injective
    simpa using he
  obtain ⟨k, hk⟩ : ∃ k, b.repr (v i₀) k ≠ 0 := by
    by_contra h
    apply hb
    apply Finsupp.ext
    intro k
    exact (by simpa only [not_exists, not_not] using h : ∀ k, b.repr (v i₀) k = 0) k
  let φ : ℂ →ₗ[K] K := (Finsupp.lapply k).comp b.repr.toLinearMap
  let w : I → ℂ := fun i => (φ (v i) : ℂ)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro hw
    apply hk
    apply Subtype.ext
    exact congrFun hw i₀
  · intro i
    exact mem_algebraicClosure_iff.mp (φ (v i)).property
  · intro j
    let a : I → K := fun i => ⟨A j i, mem_algebraicClosure_iff.mpr (hA j i)⟩
    have hzero : ∑ i, a i • v i = 0 := hker j
    have he := congrArg φ hzero
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at he
    have he' := congrArg (fun t : K => (t : ℂ)) he
    simpa [a, w] using he'

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Coefficients of the literal matrix equation `B P = Q B`. -/
def intertwinerCoefficient (P Q : Matrix I I ℂ) (yx uv : I × I) : ℂ :=
  (if uv.1 = yx.1 then P uv.2 yx.2 else 0) -
    (if uv.2 = yx.2 then Q yx.1 uv.1 else 0)

theorem intertwinerCoefficient_sum (P Q B : Matrix I I ℂ) (yx : I × I) :
    (∑ uv : I × I, intertwinerCoefficient P Q yx uv * B uv.1 uv.2) =
      (B * P - Q * B) yx.1 yx.2 := by
  classical
  simp only [intertwinerCoefficient, sub_mul, Fintype.sum_prod_type,
    Finset.sum_sub_distrib, ite_mul, zero_mul, Matrix.sub_apply, Matrix.mul_apply]
  rw [Finset.sum_comm (f := fun i j => if i = yx.1 then P j yx.2 * B i j else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- An actual nonzero intertwiner for algebraic matrix families descends to
an actual nonzero algebraic intertwiner for exactly the same families. -/
theorem matrix_intertwiner_descent {J : Type*} (P Q : J → Matrix I I ℂ)
    (hP : ∀ j, AlgebraicMatrix (P j)) (hQ : ∀ j, AlgebraicMatrix (Q j))
    (C : Matrix I I ℂ) (hC : C ≠ 0) (hcomm : ∀ j, C * P j = Q j * C) :
    ∃ B : Matrix I I ℂ, B ≠ 0 ∧ AlgebraicMatrix B ∧ ∀ j, B * P j = Q j * B := by
  classical
  let A : (J × (I × I)) → (I × I) → ℂ :=
    fun e => intertwinerCoefficient (P e.1) (Q e.1) e.2
  have hA : ∀ e i, IsAlgebraic ℚ (A e i) := by
    intro e i
    dsimp only [A, intertwinerCoefficient]
    apply IsAlgebraic.sub
    · split_ifs
      · exact hP e.1 i.2 e.2.2
      · exact isAlgebraic_zero
    · split_ifs
      · exact hQ e.1 e.2.1 i.1
      · exact isAlgebraic_zero
  have hv : (fun i : I × I => C i.1 i.2) ≠ 0 := by
    intro hz
    apply hC
    ext y x
    exact congrFun hz (y, x)
  obtain ⟨w, hw, hwa, hwk⟩ := complex_kernel_descent A hA
    (fun i : I × I => C i.1 i.2) hv (by
      intro e
      rw [intertwinerCoefficient_sum, hcomm e.1, sub_self]
      rfl)
  refine ⟨fun y x => w (y, x), ?_, fun y x => hwa (y, x), ?_⟩
  · intro hz
    apply hw
    funext i
    exact congrFun (congrFun hz i.1) i.2
  · intro j
    apply sub_eq_zero.mp
    ext y x
    have he := hwk (j, (y, x))
    change (∑ uv : I × I, intertwinerCoefficient (P j) (Q j) (y, x) uv *
      (fun y x => w (y, x)) uv.1 uv.2) = 0 at he
    rw [intertwinerCoefficient_sum (P j) (Q j) (fun y x => w (y, x)) (y, x)] at he
    exact he

end
end AdditiveDichotomyRebuild.NativeAlgebraicCliffordEntriesDescent
