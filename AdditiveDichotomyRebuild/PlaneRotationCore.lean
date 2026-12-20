import Mathlib

/-! Explicit finite real plane rotations, including their actual Banach exponential. -/
namespace AdditiveDichotomyRebuild.PlaneRotationCore
open scoped BigOperators Matrix
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The orientation is Eᵢⱼ − Eⱼᵢ, hence the plane block is [c,s;−s,c]. -/
def generator (i j : α) : Matrix α α ℝ :=
  fun x y => (if x = i ∧ y = j then 1 else 0) -
    (if x = j ∧ y = i then 1 else 0)

theorem generator_transpose (i j : α) : (generator i j).transpose = -generator i j := by
  ext x y
  simp only [generator, Matrix.transpose_apply, Matrix.neg_apply]
  simp only [and_comm]
  ring

/-- A complex scalar on the selected plane and a real scalar on its complement. -/
def embed (i j : α) (z : ℂ × ℝ) : Matrix α α ℝ := fun x y =>
  if x = i then
    if y = i then z.1.re else if y = j then z.1.im else 0
  else if x = j then
    if y = i then -z.1.im else if y = j then z.1.re else 0
  else if x = y then z.2 else 0

theorem embed_mul_apply (i j : α) (hij : i ≠ j) (z : ℂ × ℝ)
    (A : Matrix α α ℝ) (x y : α) :
    (embed i j z * A) x y =
      if x = i then z.1.re * A i y + z.1.im * A j y
      else if x = j then -z.1.im * A i y + z.1.re * A j y
      else z.2 * A x y := by
  rw [Matrix.mul_apply]
  by_cases hxi : x = i
  · subst x
    have hr : ∀ k, embed i j z i k =
        (if k = i then z.1.re else 0) + (if k = j then z.1.im else 0) := by
      intro k
      by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [embed]
    simp_rw [hr, add_mul]
    simp [ite_mul, Finset.sum_add_distrib]
  · by_cases hxj : x = j
    · subst x
      have hr : ∀ k, embed i j z j k =
          (if k = i then -z.1.im else 0) + (if k = j then z.1.re else 0) := by
        intro k
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [embed]
      simp_rw [hr, add_mul]
      simp [ite_mul, Finset.sum_add_distrib, Ne.symm hij]
    · simp [embed, hxi, hxj, ite_mul]

theorem embed_mul (i j : α) (hij : i ≠ j) (z w : ℂ × ℝ) :
    embed i j (z * w) = embed i j z * embed i j w := by
  ext x y
  rw [embed_mul_apply i j hij]
  by_cases hxi : x = i <;> by_cases hxj : x = j <;>
    by_cases hyi : y = i <;> by_cases hyj : y = j <;>
    simp_all [embed, Complex.mul_re, Complex.mul_im, Ne.symm hij] <;> ring

/-- This is an honest unital ring homomorphism, not an exponential oracle. -/
def embedHom (i j : α) (hij : i ≠ j) : ℂ × ℝ →+* Matrix α α ℝ where
  toFun := embed i j
  map_one' := by
    ext x y
    by_cases hxi : x = i <;> by_cases hxj : x = j <;>
      by_cases hyi : y = i <;> by_cases hyj : y = j <;>
      simp_all [embed, Matrix.one_apply, eq_comm]
  map_mul' := embed_mul i j hij
  map_zero' := by ext x y; simp [embed]
  map_add' z w := by
    ext x y
    simp only [embed, Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im,
      Matrix.add_apply]
    split_ifs <;> ring

theorem embed_continuous (i j : α) : Continuous (embed i j) := by
  apply continuous_pi
  intro x
  apply continuous_pi
  intro y
  unfold embed
  split_ifs <;> fun_prop

/-- The explicit rotation acts as the identity outside the selected plane. -/
def rotation (i j : α) (t : ℝ) : Matrix α α ℝ :=
  embed i j (⟨Real.cos t, Real.sin t⟩, 1)

theorem exp_generator (i j : α) (hij : i ≠ j) (t : ℝ) :
    NormedSpace.exp (t • generator i j) = rotation i j t := by
  have hgen : embed i j (↑t * Complex.I, 0) = t • generator i j := by
    ext x y
    simp only [embed, generator, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    by_cases hxi : x = i <;> by_cases hxj : x = j <;>
      by_cases hyi : y = i <;> by_cases hyj : y = j <;>
      simp_all
  letI := Matrix.linftyOpNormedRing (n := α) (α := ℝ)
  letI := Matrix.linftyOpNormedAlgebra (n := α) (R := ℚ) (α := ℝ)
  have hm := NormedSpace.map_exp (embedHom i j hij) (embed_continuous i j)
    (↑t * Complex.I, (0 : ℝ))
  change embed i j (NormedSpace.exp (↑t * Complex.I, (0 : ℝ))) =
    NormedSpace.exp (embed i j (↑t * Complex.I, (0 : ℝ))) at hm
  rw [← hgen, ← hm]
  change embed i j _ = embed i j _
  congr 1
  apply Prod.ext
  · rw [Prod.fst_exp, ← Complex.exp_eq_exp_ℂ]
    apply Complex.ext <;> simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · simp

theorem rotation_mul_apply (i j : α) (hij : i ≠ j) (t : ℝ)
    (A : Matrix α α ℝ) (x y : α) :
    (rotation i j t * A) x y =
      if x = i then Real.cos t * A i y + Real.sin t * A j y
      else if x = j then -Real.sin t * A i y + Real.cos t * A j y
      else A x y := by
  simpa [rotation] using embed_mul_apply i j hij (⟨Real.cos t, Real.sin t⟩, 1) A x y

end
end AdditiveDichotomyRebuild.PlaneRotationCore
