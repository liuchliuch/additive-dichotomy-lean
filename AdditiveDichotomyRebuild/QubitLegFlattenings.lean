import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic

/-!
# Four qubit-leg flattenings of a two-qubit operator

Each flattening uses one input or output qubit as its row index and the other
three qubits as its column index. The resulting matrices have size 2 by 8. The
operator realignment groups the indices in pairs and has size 4 by 4.

Each flattening of a unitary or an outer product of Bell vectors has rank two.
-/

namespace AdditiveDichotomyRebuild.QubitLegFlattenings

open scoped BigOperators Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
noncomputable section

abbrev Bit := Fin 2
abbrev PairMatrix := Matrix (Bit × Bit) (Bit × Bit) ℂ
abbrev Triple := Bit × Bit × Bit

inductive Leg where
  | outputFirst | outputSecond | inputFirst | inputSecond
  deriving DecidableEq, Fintype

@[simp] theorem card_leg : Fintype.card Leg = 4 := by decide

/-- All four actual one-qubit versus three-qubit flattenings. Input legs
are not conjugated: this is a linear reordering of the sixteen entries. -/
def flatten (A : PairMatrix) : Leg → Matrix Bit Triple ℂ
  | .outputFirst => fun i z => A (i, z.1) (z.2.1, z.2.2)
  | .outputSecond => fun i z => A (z.1, i) (z.2.1, z.2.2)
  | .inputFirst => fun i z => A (z.2.1, z.2.2) (i, z.1)
  | .inputSecond => fun i z => A (z.2.1, z.2.2) (z.1, i)

/-- The affine determinantal varieties include zero. At a nonzero matrix,
membership is equivalent to one of the four actual ranks being exactly one. -/
def RankOneLegLocus (A : PairMatrix) : Prop :=
  ∃ leg : Leg, Matrix.rank (flatten A leg) ≤ 1

theorem flatten_injective (leg : Leg) : Function.Injective (fun A => flatten A leg) := by
  intro A B h
  ext ⟨i,a⟩ ⟨j,b⟩
  cases leg with
  | outputFirst => exact congrArg (fun F => F i (a,j,b)) h
  | outputSecond => exact congrArg (fun F => F a (i,j,b)) h
  | inputFirst => exact congrArg (fun F => F j (b,i,a)) h
  | inputSecond => exact congrArg (fun F => F b (j,i,a)) h

@[simp] theorem flatten_zero (leg : Leg) : flatten 0 leg = 0 := by cases leg <;> rfl
@[simp] theorem flatten_smul (c : ℂ) (A : PairMatrix) (leg : Leg) :
    flatten (c • A) leg = c • flatten A leg := by cases leg <;> rfl

theorem rank_pos_of_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} (hA : A ≠ 0) : 0 < Matrix.rank A := by
  by_contra h
  have hr : Module.finrank ℂ (LinearMap.range A.mulVecLin) = 0 := Nat.eq_zero_of_not_pos h
  have hz : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  have hmap : A.mulVecLin = 0 := LinearMap.range_eq_bot.mp hz
  apply hA
  apply Matrix.mulVec_injective
  funext x
  simpa only [Matrix.mulVecLin_apply, LinearMap.zero_apply, Matrix.zero_mulVec] using
    congrArg (fun f : (n → ℂ) →ₗ[ℂ] (m → ℂ) => f x) hmap

theorem flatten_rank_le_two (A : PairMatrix) (leg : Leg) :
    Matrix.rank (flatten A leg) ≤ 2 := Matrix.rank_le_card_height _

theorem rankOneLegLocus_iff {A : PairMatrix} (hA : A ≠ 0) :
    RankOneLegLocus A ↔ ∃ leg : Leg, Matrix.rank (flatten A leg) = 1 := by
  constructor
  · rintro ⟨leg, hleg⟩
    have hp : 0 < Matrix.rank (flatten A leg) := rank_pos_of_ne_zero (fun hz => hA
      (flatten_injective leg (hz.trans (flatten_zero leg).symm)))
    exact ⟨leg, by omega⟩
  · rintro ⟨leg, hleg⟩
    exact ⟨leg, hleg.le⟩

theorem rank_flatten_smul {c : ℂ} (hc : c ≠ 0) (A : PairMatrix) (leg : Leg) :
    Matrix.rank (flatten (c • A) leg) = Matrix.rank (flatten A leg) := by
  rw [flatten_smul]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)

/-- Every column has its first output qubit in the same ray. -/
theorem first_output_support_rank {A : PairMatrix} {v : Bit → ℂ}
    (h : ∀ a j b, ∃ c : ℂ, ∀ i, A (i,a) (j,b) = c * v i) :
    Matrix.rank (flatten A .outputFirst) ≤ 1 := by
  classical
  choose c hc using h
  have he : flatten A .outputFirst = Matrix.vecMulVec v (fun z => c z.1 z.2.1 z.2.2) := by
    ext i z
    exact (hc z.1 z.2.1 z.2.2 i).trans (mul_comm _ _)
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

theorem second_output_support_rank {A : PairMatrix} {v : Bit → ℂ}
    (h : ∀ a j b, ∃ c : ℂ, ∀ i, A (a,i) (j,b) = c * v i) :
    Matrix.rank (flatten A .outputSecond) ≤ 1 := by
  classical
  choose c hc using h
  have he : flatten A .outputSecond = Matrix.vecMulVec v (fun z => c z.1 z.2.1 z.2.2) := by
    ext i z
    exact (hc z.1 z.2.1 z.2.2 i).trans (mul_comm _ _)
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

theorem input_first_adjoint (A : PairMatrix) :
    flatten A .inputFirst = (flatten A.conjTranspose .outputFirst).map star := by
  ext i z
  simp [flatten, Matrix.conjTranspose_apply, Matrix.map_apply]

theorem input_second_adjoint (A : PairMatrix) :
    flatten A .inputSecond = (flatten A.conjTranspose .outputSecond).map star := by
  ext i z
  simp [flatten, Matrix.conjTranspose_apply, Matrix.map_apply]

/-- Adjoint transport preserves the actual flattened rank. -/
theorem input_first_rank_adjoint (A : PairMatrix) :
    Matrix.rank (flatten A .inputFirst) = Matrix.rank (flatten A.conjTranspose .outputFirst) := by
  rw [input_first_adjoint]
  have he := Matrix.rank_conjTranspose (flatten A.conjTranspose .outputFirst)
  rw [Matrix.conjTranspose, Matrix.transpose_map, Matrix.rank_transpose] at he
  exact he

theorem input_second_rank_adjoint (A : PairMatrix) :
    Matrix.rank (flatten A .inputSecond) = Matrix.rank (flatten A.conjTranspose .outputSecond) := by
  rw [input_second_adjoint]
  have he := Matrix.rank_conjTranspose (flatten A.conjTranspose .outputSecond)
  rw [Matrix.conjTranspose, Matrix.transpose_map, Matrix.rank_transpose] at he
  exact he

/-! ## Unitary operators have rank two on every leg -/

theorem flatten_output_first_gram (A : PairMatrix) (i j : Bit) :
    (flatten A .outputFirst * (flatten A .outputFirst).conjTranspose) i j =
      ∑ a : Bit, (A * A.conjTranspose) (i,a) (j,a) := by
  simp only [flatten, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]

theorem flatten_output_second_gram (A : PairMatrix) (i j : Bit) :
    (flatten A .outputSecond * (flatten A .outputSecond).conjTranspose) i j =
      ∑ a : Bit, (A * A.conjTranspose) (a,i) (a,j) := by
  simp only [flatten, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]

theorem rank_eq_two_of_gram {F : Matrix Bit Triple ℂ}
    (hF : F * F.conjTranspose = (2 : ℂ) • (1 : Matrix Bit Bit ℂ)) :
    Matrix.rank F = 2 := by
  have hr := Matrix.rank_mul_le_left F F.conjTranspose
  rw [hF, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)), Matrix.rank_one] at hr
  exact le_antisymm (Matrix.rank_le_card_height F) hr

theorem unitary_output_first_rank {A : PairMatrix}
    (hA : A * A.conjTranspose = 1) : Matrix.rank (flatten A .outputFirst) = 2 := by
  apply rank_eq_two_of_gram
  ext i j
  rw [flatten_output_first_gram]
  simp [hA, Matrix.one_apply]

theorem unitary_output_second_rank {A : PairMatrix}
    (hA : A * A.conjTranspose = 1) : Matrix.rank (flatten A .outputSecond) = 2 := by
  apply rank_eq_two_of_gram
  ext i j
  rw [flatten_output_second_gram]
  simp [hA, Matrix.one_apply]

/-- This applies to every actual unitary operator, including every product
unitary and product-unitary followed by the literal SWAP. -/
theorem unitary_all_leg_rank_two {A : PairMatrix}
    (hleft : A.conjTranspose * A = 1) (hright : A * A.conjTranspose = 1) (leg : Leg) :
    Matrix.rank (flatten A leg) = 2 := by
  cases leg with
  | outputFirst => exact unitary_output_first_rank hright
  | outputSecond => exact unitary_output_second_rank hright
  | inputFirst =>
      rw [input_first_rank_adjoint]
      exact unitary_output_first_rank (by simpa using hleft)
  | inputSecond =>
      rw [input_second_rank_adjoint]
      exact unitary_output_second_rank (by simpa using hleft)

theorem scalar_unitary_disjoint {A : PairMatrix} {c : ℂ} (hc : c ≠ 0)
    (hleft : A.conjTranspose * A = 1) (hright : A * A.conjTranspose = 1) :
    ¬ RankOneLegLocus (c • A) := by
  rintro ⟨leg, hr⟩
  rw [rank_flatten_smul hc, unitary_all_leg_rank_two hleft hright] at hr
  omega

/-! ## Bell-to-Bell operators, with literal matrix-vectorization entries -/

/-- |vec(B)><vec(C)|, with no normalization scalar hidden in the definition. -/
def bellCross (B C : Matrix Bit Bit ℂ) : PairMatrix :=
  fun y x => B y.1 y.2 * star (C x.1 x.2)

@[simp] theorem bellCross_adjoint (B C : Matrix Bit Bit ℂ) :
    (bellCross B C).conjTranspose = bellCross C B := by
  ext y x
  simp [bellCross, Matrix.conjTranspose_apply, mul_comm]

theorem unitary_entry_norm_sum {C : Matrix Bit Bit ℂ}
    (hC : C * C.conjTranspose = 1) :
    (∑ j : Bit, ∑ b : Bit, star (C j b) * C j b) = 2 := by
  have h := congrArg Matrix.trace hC
  simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, mul_comm] using h

theorem bellCross_output_first_gram {B C : Matrix Bit Bit ℂ}
    (hB : B * B.conjTranspose = 1) (hC : C * C.conjTranspose = 1) :
    flatten (bellCross B C) .outputFirst *
      (flatten (bellCross B C) .outputFirst).conjTranspose =
      (2 : ℂ) • (1 : Matrix Bit Bit ℂ) := by
  ext i j
  have he : (flatten (bellCross B C) .outputFirst *
      (flatten (bellCross B C) .outputFirst).conjTranspose) i j =
      (B * B.conjTranspose) i j * (∑ k : Bit, ∑ b : Bit, star (C k b) * C k b) := by
    simp [flatten, Matrix.mul_apply, Matrix.conjTranspose_apply, bellCross,
      Fintype.sum_prod_type, Fin.sum_univ_two, star_mul]
    ring
  rw [he, hB, unitary_entry_norm_sum hC]
  simp [mul_comm]

theorem bellCross_output_second_gram {B C : Matrix Bit Bit ℂ}
    (hB : B.conjTranspose * B = 1) (hC : C * C.conjTranspose = 1) :
    flatten (bellCross B C) .outputSecond *
      (flatten (bellCross B C) .outputSecond).conjTranspose =
      (2 : ℂ) • (1 : Matrix Bit Bit ℂ) := by
  ext i j
  have he : (flatten (bellCross B C) .outputSecond *
      (flatten (bellCross B C) .outputSecond).conjTranspose) i j =
      (B.conjTranspose * B) j i * (∑ k : Bit, ∑ b : Bit, star (C k b) * C k b) := by
    simp [flatten, Matrix.mul_apply, Matrix.conjTranspose_apply, bellCross,
      Fintype.sum_prod_type, Fin.sum_univ_two, star_mul]
    ring
  rw [he, hB, unitary_entry_norm_sum hC]
  simp [Matrix.one_apply, eq_comm, mul_comm]

theorem bellCross_all_leg_rank_two {B C : Matrix Bit Bit ℂ}
    (hBl : B.conjTranspose * B = 1) (hBr : B * B.conjTranspose = 1)
    (hCl : C.conjTranspose * C = 1) (hCr : C * C.conjTranspose = 1) (leg : Leg) :
    Matrix.rank (flatten (bellCross B C) leg) = 2 := by
  cases leg with
  | outputFirst => exact rank_eq_two_of_gram (bellCross_output_first_gram hBr hCr)
  | outputSecond => exact rank_eq_two_of_gram (bellCross_output_second_gram hBl hCr)
  | inputFirst =>
      rw [input_first_rank_adjoint, bellCross_adjoint]
      exact rank_eq_two_of_gram (bellCross_output_first_gram hCr hBr)
  | inputSecond =>
      rw [input_second_rank_adjoint, bellCross_adjoint]
      exact rank_eq_two_of_gram (bellCross_output_second_gram hCl hBr)


/-- The operator rank of the Bell crosspoint is one, despite all four
one-qubit flattenings having rank two. These are different matricizations. -/
theorem bellCross_rank_one {B C : Matrix Bit Bit ℂ}
    (hBr : B * B.conjTranspose = 1) (hCr : C * C.conjTranspose = 1) :
    Matrix.rank (bellCross B C) = 1 := by
  have hle : Matrix.rank (bellCross B C) ≤ 1 :=
    Matrix.rank_vecMulVec_le (fun y : Bit × Bit => B y.1 y.2)
      (fun x : Bit × Bit => star (C x.1 x.2))
  have hnonzero : bellCross B C ≠ 0 := by
    intro hz
    have hr := rank_eq_two_of_gram (bellCross_output_first_gram hBr hCr)
    rw [hz, flatten_zero, Matrix.rank_zero] at hr
    omega
  have hpos := rank_pos_of_ne_zero hnonzero
  omega

theorem scalar_bellCross_disjoint {B C : Matrix Bit Bit ℂ} {c : ℂ} (hc : c ≠ 0)
    (hBl : B.conjTranspose * B = 1) (hBr : B * B.conjTranspose = 1)
    (hCl : C.conjTranspose * C = 1) (hCr : C * C.conjTranspose = 1) :
    ¬ RankOneLegLocus (c • bellCross B C) := by
  rintro ⟨leg, hr⟩
  rw [rank_flatten_smul hc, bellCross_all_leg_rank_two hBl hBr hCl hCr] at hr
  omega


/-! ## Literal normalized Bell sandwich, independent of native equations -/

def normalizedBellProjector (B : Matrix Bit Bit ℂ) : PairMatrix :=
  (1 / 2 : ℂ) • bellCross B B

def bellSandwichCoefficient (A : PairMatrix) (B C : Matrix Bit Bit ℂ) : ℂ :=
  (1 / 4 : ℂ) * ∑ i : Bit × Bit, ∑ j : Bit × Bit,
    star (B i.1 i.2) * A i j * C j.1 j.2

/-- The scalar is the actual contraction, with the two 1/2 normalization
factors. Thus Bell source and range supports give a literal crosspoint. -/
theorem normalizedBellProjector_sandwich (A : PairMatrix) (B C : Matrix Bit Bit ℂ) :
    normalizedBellProjector B * A * normalizedBellProjector C =
      bellSandwichCoefficient A B C • bellCross B C := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [normalizedBellProjector, bellSandwichCoefficient, bellCross,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem bell_supported_eq_scalar_cross {A : PairMatrix} (hA : A ≠ 0)
    {B C : Matrix Bit Bit ℂ}
    (hout : normalizedBellProjector B * A = A)
    (hin : A * normalizedBellProjector C = A) :
    ∃ c : ℂ, c ≠ 0 ∧ A = c • bellCross B C := by
  have he : A = bellSandwichCoefficient A B C • bellCross B C := by
    rw [← normalizedBellProjector_sandwich, hout, hin]
  refine ⟨bellSandwichCoefficient A B C, ?_, he⟩
  intro hz
  exact hA (by simpa only [hz, zero_smul] using he)

end
end AdditiveDichotomyRebuild.QubitLegFlattenings
