import Mathlib
import AdditiveDichotomyRebuild.GateSemantics

/-!
# Positive-power approximation of native inverses

A direct matrix-coordinate pigeonhole argument. The dimension-dependent
exponent is `2 * d^2`, rather than the sharper spectral exponent `d` in
`lem:ic-semisimple-compiler`. It still supplies polynomial inverse-accuracy
word length at every fixed dimension. All matrix norms in this file are the
Euclidean operator norm, not the function-space entrywise norm.
-/

namespace AdditiveDichotomyRebuild.PositiveNativeInverseApproximation

noncomputable section

open scoped Matrix.Norms.L2Operator

/-- A box label for a real coordinate in `[-1,1]`. The extra end box includes 1. -/
def realBox (N : ℕ) (x : ℝ) (hx : |x| ≤ 1) : Fin (2 * N + 1) :=
  ⟨⌊(x + 1) * N⌋₊, by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    have := (abs_le.mp hx).2
    push_cast
    nlinarith⟩

/-- Equal box labels force coordinates to differ by less than one mesh step. -/
theorem realBox_close {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : realBox N x hx = realBox N y hy) : |x - y| < 1 / N := by
  have hx0 : 0 ≤ (x + 1) * (N : ℝ) := mul_nonneg (by linarith [(abs_le.mp hx).1]) (by positivity)
  have hy0 : 0 ≤ (y + 1) * (N : ℝ) := mul_nonneg (by linarith [(abs_le.mp hy).1]) (by positivity)
  have he : ⌊(x + 1) * (N : ℝ)⌋₊ = ⌊(y + 1) * (N : ℝ)⌋₊ := congrArg Fin.val h
  have hxl := Nat.floor_le hx0
  have hyl := Nat.floor_le hy0
  have hxu := Nat.lt_floor_add_one ((x + 1) * (N : ℝ))
  have hyu := Nat.lt_floor_add_one ((y + 1) * (N : ℝ))
  rw [he] at hxl hxu
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_lt]
  constructor
  · apply (neg_lt_iff_pos_add).mpr
    have : (y - x) * (N : ℝ) < 1 := by nlinarith
    have := (lt_div_iff₀ hNp).mpr this
    linarith
  · apply (lt_div_iff₀ hNp).mpr
    nlinarith

section Matrices

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Linear coordinate assembly, from the ordinary coordinate supremum norm to
matrices equipped with the Euclidean operator norm. -/
def assembleLinear : (I × I → ℂ) →ₗ[ℂ] Matrix I I ℂ where
  toFun f i j := f (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- This fixed finite-dimensional map gives a concrete dimension-only norm
comparison constant. It does not depend on the native matrix or accuracy. -/
def assemble : (I × I → ℂ) →L[ℂ] Matrix I I ℂ :=
  (assembleLinear (I := I)).toContinuousLinearMap

def coordinateNormConstant (I : Type*) [Fintype I] [DecidableEq I] : ℝ :=
  ‖assemble (I := I)‖ + 1

theorem coordinateNormConstant_pos : 0 < coordinateNormConstant I := by
  unfold coordinateNormConstant
  positivity

theorem matrix_norm_le_coordinate_bound {A : Matrix I I ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hA : ∀ i j, ‖A i j‖ ≤ r) :
    ‖A‖ ≤ coordinateNormConstant I * r := by
  let f : I × I → ℂ := fun ij => A ij.1 ij.2
  have hf : ‖f‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).mpr (fun ij => hA _ _)
  calc
    ‖A‖ = ‖assemble (I := I) f‖ := rfl
    _ ≤ ‖assemble (I := I)‖ * ‖f‖ := (assemble (I := I)).le_opNorm f
    _ ≤ ‖assemble (I := I)‖ * r := mul_le_mul_of_nonneg_left hf (norm_nonneg _)
    _ ≤ coordinateNormConstant I * r := by
      unfold coordinateNormConstant
      nlinarith [norm_nonneg (assemble (I := I))]

/-- All real and imaginary entry coordinates are binned simultaneously. -/
def matrixBox (N : ℕ) (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) : (I × I × Bool) → Fin (2 * N + 1) :=
  fun ijb => if ijb.2.2 then
    realBox N (U ijb.1 ijb.2.1).re
      ((Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary hU _ _))
  else
    realBox N (U ijb.1 ijb.2.1).im
      ((Complex.abs_im_le_norm _).trans (entry_norm_bound_of_unitary hU _ _))

/-- A common box controls the actual Euclidean operator norm. -/
theorem matrixBox_close {N : ℕ} (hN : 0 < N)
    {U V : Matrix I I ℂ} (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (hbox : matrixBox N U hU = matrixBox N V hV) :
    ‖U - V‖ ≤ coordinateNormConstant I * (2 / N) := by
  apply matrix_norm_le_coordinate_bound (by positivity)
  intro i j
  have hre := congrFun hbox (i, j, true)
  have him := congrFun hbox (i, j, false)
  simp only [matrixBox, ↓reduceIte] at hre
  simp only [matrixBox, Bool.false_eq_true, ↓reduceIte] at him
  have hre' := realBox_close hN _ _ hre
  have him' := realBox_close hN _ _ him
  calc
    ‖(U - V) i j‖ ≤ |((U - V) i j).re| + |((U - V) i j).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 / (N : ℝ) := by
      change |(U i j).re - (V i j).re| + |(U i j).im - (V i j).im| ≤ _
      simp only [div_eq_mul_inv] at hre' him' ⊢
      linarith

/-- The number of simultaneous boxes is an explicit fixed-dimension polynomial. -/
def boxCount (I : Type*) [Fintype I] (N : ℕ) : ℕ :=
  (2 * N + 1) ^ (2 * Fintype.card I ^ 2)

theorem card_boxes (N : ℕ) :
    Fintype.card ((I × I × Bool) → Fin (2 * N + 1)) = boxCount I N := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    boxCount]
  congr 1
  ring

/-- Among bounded even powers, two have close matrices. Sampling only even
powers ensures that the final inverse approximant uses at least one gate. -/
theorem exists_close_even_powers (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) {N : ℕ} (hN : 0 < N) :
    ∃ a b : ℕ, a < b ∧ b ≤ boxCount I N ∧
      ‖U ^ (2 * b) - U ^ (2 * a)‖ ≤ coordinateNormConstant I * (2 / N) := by
  let f : Fin (boxCount I N + 1) → ((I × I × Bool) → Fin (2 * N + 1)) :=
    fun n => matrixBox N (U ^ (2 * n.val)) (pow_mem hU _)
  obtain ⟨a, b, hab, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [card_boxes, Fintype.card_fin]
    omega)
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨a.val, b.val, hlt, by omega, ?_⟩
    exact matrixBox_close hN (pow_mem hU _) (pow_mem hU _) hf.symm
  · refine ⟨b.val, a.val, hlt, by omega, ?_⟩
    exact matrixBox_close hN (pow_mem hU _) (pow_mem hU _) hf

/-- Right multiplication by a unitary removes the earlier power without
changing the Euclidean operator norm. -/
theorem norm_power_return (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) {a b : ℕ} (hab : a ≤ b) :
    ‖U ^ (b - a) - 1‖ = ‖U ^ b - U ^ a‖ := by
  rw [← CStarRing.norm_mul_mem_unitary (U ^ (b - a) - 1) (pow_mem hU a)]
  rw [sub_mul, one_mul, pow_sub_mul_pow U hab]

/-- A positive return power supplies an inverse approximant, with exactly the
same Euclidean operator-norm error. The inverse target is the literal adjoint. -/
theorem norm_inverse_error (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) {q : ℕ} (hq : 0 < q) :
    ‖U ^ (q - 1) - U.conjTranspose‖ = ‖U ^ q - 1‖ := by
  have hpow : U ^ (q - 1) * U = U ^ q := by
    rw [← pow_succ]
    congr 1
    omega
  rw [← CStarRing.norm_mul_mem_unitary (U ^ (q - 1) - U.conjTranspose) hU]
  rw [sub_mul, hpow]
  rw [show U.conjTranspose * U = 1 from Unitary.star_mul_self_of_mem hU]

/-- Quantitative inverse approximation by a strictly positive number of
copies of the original matrix. No inverse is used in the approximating word. -/
theorem exists_positive_power_inverse_mesh (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) {N : ℕ} (hN : 0 < N) :
    ∃ p : ℕ, 0 < p ∧ p < 2 * boxCount I N ∧
      ‖U ^ p - U.conjTranspose‖ ≤ coordinateNormConstant I * (2 / N) := by
  obtain ⟨a, b, hab, hb, herr⟩ := exists_close_even_powers U hU hN
  let q := 2 * b - 2 * a
  have hq : 2 ≤ q := by dsimp [q]; omega
  refine ⟨q - 1, by omega, by dsimp [q]; omega, ?_⟩
  rw [norm_inverse_error U hU (by omega)]
  have hab' : 2 * a ≤ 2 * b := by omega
  exact (norm_power_return U hU hab').trans_le herr

/-- A mesh with a certified strict error margin. -/
def inverseMesh (I : Type*) [Fintype I] [DecidableEq I] (ε : ℝ) : ℕ :=
  ⌈4 * coordinateNormConstant I / ε⌉₊ + 1

/-- Explicit inverse-accuracy length bound. For fixed `I` this is a polynomial
of degree `2 * card I ^ 2` in a constant multiple of `1 / ε`, rounded upward. -/
def inverseLengthBound (I : Type*) [Fintype I] [DecidableEq I] (ε : ℝ) : ℕ :=
  2 * boxCount I (inverseMesh I ε)

theorem mesh_error_lt_half {ε : ℝ} (hε : 0 < ε) :
    coordinateNormConstant I * (2 / inverseMesh I ε) < ε / 2 := by
  have hK := coordinateNormConstant_pos (I := I)
  have hceil := Nat.le_ceil (4 * coordinateNormConstant I / ε)
  have hN : (0 : ℝ) < inverseMesh I ε := by
    unfold inverseMesh
    positivity
  have hlarge : 4 * coordinateNormConstant I / ε < (inverseMesh I ε : ℝ) := by
    unfold inverseMesh
    push_cast
    linarith
  have hmul := (div_lt_iff₀ hε).mp hlarge
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have : coordinateNormConstant I * (2 / inverseMesh I ε) * 2 =
      (4 * coordinateNormConstant I) / inverseMesh I ε := by ring
  rw [this]
  exact (div_lt_iff₀ hN).mpr (by nlinarith)

/-- Main inverse-removal theorem. The explicit bound is independent of the
entries of `U`. The strict half-error margin permits certified finite search;
this theorem does not assert an implementation or a bit-runtime bound. -/
theorem exists_positive_power_inverse (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 0 < p ∧ p < inverseLengthBound I ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (U ^ p - U.conjTranspose)‖ < ε / 2 := by
  obtain ⟨p, hp, hb, herr⟩ := exists_positive_power_inverse_mesh U hU
    (N := inverseMesh I ε) (by unfold inverseMesh; omega)
  refine ⟨p, hp, hb, ?_⟩
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  exact herr.trans_lt (mesh_error_lt_half hε)

/-- A natural-number coefficient depending only on matrix dimension. -/
def inversePolynomialConstant (I : Type*) [Fintype I] [DecidableEq I] : ℕ :=
  2 * (2 * ⌈4 * coordinateNormConstant I⌉₊ + 3) ^ (2 * Fintype.card I ^ 2)

/-- Formal polynomial overhead in an integer inverse-accuracy parameter. -/
theorem inverseLengthBound_reciprocal_le (k : ℕ) (hk : 0 < k) :
    inverseLengthBound I (1 / (k : ℝ)) ≤
      inversePolynomialConstant I * k ^ (2 * Fintype.card I ^ 2) := by
  have hc : ⌈4 * coordinateNormConstant I / (1 / (k : ℝ))⌉₊ ≤
      ⌈4 * coordinateNormConstant I⌉₊ * k := by
    apply Nat.ceil_le.mpr
    simpa only [one_div, div_inv_eq_mul, Nat.cast_mul] using
      mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * coordinateNormConstant I))
        (Nat.cast_nonneg (α := ℝ) k)
  have hb : 2 * inverseMesh I (1 / (k : ℝ)) + 1 ≤
      (2 * ⌈4 * coordinateNormConstant I⌉₊ + 3) * k := by
    unfold inverseMesh
    calc
      2 * (⌈4 * coordinateNormConstant I / (1 / (k : ℝ))⌉₊ + 1) + 1 ≤
          2 * (⌈4 * coordinateNormConstant I⌉₊ * k) + 3 * k := by omega
      _ = (2 * ⌈4 * coordinateNormConstant I⌉₊ + 3) * k := by ring
  unfold inverseLengthBound boxCount inversePolynomialConstant
  calc
    2 * (2 * inverseMesh I (1 / (k : ℝ)) + 1) ^ (2 * Fintype.card I ^ 2) ≤
        2 * ((2 * ⌈4 * coordinateNormConstant I⌉₊ + 3) * k) ^
          (2 * Fintype.card I ^ 2) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hb _)
    _ = _ := by rw [mul_pow]; ring

end Matrices


section NativeCircuits

open GateSemantics

/-- Repetition in the existing chronological circuit semantics is exactly
matrix powering, even when the circuit is empty. -/
theorem evaluate_replicate {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (p : ℕ) :
    evaluate (List.replicate p a) = a.matrix ^ p := by
  induction p with
  | zero => simp
  | succ p ih => simp [List.replicate_succ, ih, pow_succ]

/-- Use the actual native gate on its original ordered ports. -/
def nativeApplication (G : GateLibrary) (g : Fin G.size) :
    GateApplication G (G.arity g) :=
  ⟨g, Function.Embedding.refl _⟩

@[simp] theorem nativeApplication_matrix (G : GateLibrary) (g : Fin G.size) :
    (nativeApplication G g).matrix = G.matrix g := by
  simp [nativeApplication, GateApplication.matrix]

/-- A genuine, nonempty positive native circuit approximates the adjoint of
any fixed native gate, with an explicit polynomial length bound and no
ancillary wires, endpoint projection, or inverse-gate constructor. -/
theorem exists_native_inverse_circuit (G : GateLibrary) (g : Fin G.size)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 0 < p ∧
      (List.replicate p (nativeApplication G g)).length <
        inverseLengthBound (Bits (G.arity g)) ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits (G.arity g))
        (evaluate (List.replicate p (nativeApplication G g)) -
          (G.matrix g).conjTranspose)‖ < ε / 2 := by
  have hU : G.matrix g ∈ Matrix.unitaryGroup (Bits (G.arity g)) ℂ :=
    Unitary.mem_iff.mpr (G.unitary g)
  obtain ⟨p, hp, hb, herr⟩ := exists_positive_power_inverse (G.matrix g) hU hε
  refine ⟨p, hp, by simpa using hb, ?_⟩
  simpa only [evaluate_replicate, nativeApplication_matrix] using herr

end NativeCircuits

end
end AdditiveDichotomyRebuild.PositiveNativeInverseApproximation
