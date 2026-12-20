import AdditiveDichotomyRebuild.NativeUnaryProjectiveRayAction
import AdditiveDichotomyRebuild.NativeResidualCharacterTrace
import Mathlib.Algebra.Ring.GeomSum

/-! A special-unitary lift with large projective order has a power with
absolute trace greater than one. The proof uses an exact finite sum of
squared traces on the cyclic projective group. -/
namespace AdditiveDichotomyRebuild.NativeResidualLargeProjectiveOrder

open GateSemantics UnarySymmetryGroups NativeUnaryProjectiveRayAction
open NativeResidualCharacterTrace Matrix
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem eq_power_diagonal (u : U2) (b : Module.Basis (Fin 2) ℂ UnarySpace)
    (e : Fin 2 → ℂ) (he : ∀ i, unaryLinear u (b i) = e i • b i) (a : ℕ) :
    LinearMap.toMatrix b b (unaryLinear (u^a)).toLinearMap = Matrix.diagonal (fun i => e i ^ a) := by
  have hpow (j : Fin 2) : unaryLinear (u^a) (b j) = e j ^ a • b j := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', map_mul]
      change unaryLinear u (unaryLinear (u^a) (b j)) = _
      rw [ih, map_smul, he, smul_smul, pow_succ]
  ext i j
  rw [LinearMap.toMatrix_apply, show (unaryLinear (u^a)).toLinearMap (b j) =
    e j^a • b j from hpow j]
  by_cases h : i = j
  · subst j
    simp
  · simp [Module.Basis.repr_self_apply, h, Ne.symm h]

private theorem eigenvalue_powers_eq_of_projective_pow_eq_one (u : U2)
    (b : Module.Basis (Fin 2) ℂ UnarySpace) (e : Fin 2 → ℂ)
    (he : ∀ i, unaryLinear u (b i) = e i • b i) {a : ℕ}
    (ha : projectivize (u^a) = 1) : e 0 ^ a = e 1 ^ a := by
  obtain ⟨z, hz⟩ := (projectivize_eq_one_iff _).1 ha
  have hlin : (unaryLinear (u^a)).toLinearMap = z • LinearMap.id := by
    apply LinearMap.ext
    intro v
    funext i
    change (matrix (u^a)).mulVec v i = z * v i
    rw [hz, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have h := eq_power_diagonal u b e he a
  rw [hlin, map_smul, LinearMap.toMatrix_id] at h
  have hentry (i : Fin 2) : z = e i ^ a := by
    simpa using congrFun (congrFun h i) i
  exact (hentry 0).symm.trans (hentry 1)

private theorem trace_power_eq (u : U2) (b : Module.Basis (Fin 2) ℂ UnarySpace)
    (e : Fin 2 → ℂ) (he : ∀ i, unaryLinear u (b i) = e i • b i) (k : ℕ) :
    Matrix.trace (matrix (u^k)) = e 0^k + e 1^k := by
  have hlin : (unaryLinear (u^k)).toLinearMap = Matrix.toLin' (matrix (u^k)) :=
    LinearMap.ext (unaryLinear_apply (u^k))
  have h := congrArg Matrix.trace (eq_power_diagonal u b e he k)
  rw [← LinearMap.trace_eq_matrix_trace, hlin, Matrix.trace_toLin'_eq, Matrix.trace_diagonal,
    Fin.sum_univ_two] at h
  exact h

/-- Every lift of an actual nontrivial projective involution has vanishing
trace. Its two eigenvalues square to the same scalar and are distinct. -/
theorem projective_involution_trace_zero (u : U2) (hu : projectivize u ≠ 1)
    (htwo : projectivize u ^ 2 = 1) : Matrix.trace (matrix u) = 0 := by
  obtain ⟨b, e, hinj, he⟩ := unary_distinct_eigenbasis u hu
  have h := eigenvalue_powers_eq_of_projective_pow_eq_one u b e he (a := 2) (by
    rw [map_pow]
    exact htwo)
  have hne : e 0 ≠ e 1 := hinj.ne (by decide)
  have hmul : (e 0-e 1)*(e 0+e 1) = 0 := by linear_combination h
  have htr := trace_power_eq u b e he 1
  simpa only [pow_one, (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)] using htr

private theorem sum_geometric_eq_zero {x : ℂ} (hx : x ≠ 1) {m : ℕ} (hm : x^m = 1) :
    ∑ k ∈ Finset.range m, x^k = 0 := by
  have h := geom_sum_mul x m
  rw [hm, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hx)

/-- Some nonscalar power makes a positive exponential contribution to
the even-width character correction. -/
theorem exists_nonscalar_power_large_trace
    (u : U2) (hdet : (matrix u).det = 1)
    (hLarge : 4 ≤ orderOf (projectivize u)) :
    ∃ k : ℕ, projectivize (u^k) ≠ 1 ∧ 1 < |(Matrix.trace (matrix (u^k))).re| := by
  classical
  let m := orderOf (projectivize u)
  have hne : projectivize u ≠ 1 := by
    intro h
    rw [h,orderOf_one] at hLarge
    omega
  obtain ⟨b, e, hinj, he⟩ := unary_distinct_eigenbasis u hne
  have hlin (a : ℕ) : (unaryLinear (u^a)).toLinearMap = Matrix.toLin' (matrix (u^a)) :=
    LinearMap.ext (unaryLinear_apply (u^a))
  have hprod : e 0 * e 1 = 1 := by
    have h := congrArg Matrix.det (eq_power_diagonal u b e he 1)
    rw [LinearMap.det_toMatrix, hlin, LinearMap.det_toLin', pow_one, hdet, Matrix.det_diagonal] at h
    simpa only [Fin.prod_univ_two, pow_one] using h.symm
  have hne₀ : e 0 ^ 2 ≠ 1 := by
    intro h
    apply (by decide : (0 : Fin 2) ≠ 1)
    apply hinj
    have h0 : e 0 ≠ 0 := fun hz => by simp [hz] at hprod
    exact mul_left_cancel₀ h0 (by rw [← pow_two, h, hprod])
  have hne₁ : e 1 ^ 2 ≠ 1 := by
    intro h
    apply (by decide : (0 : Fin 2) ≠ 1)
    apply hinj
    have h1 : e 1 ≠ 0 := fun hz => by simp [hz] at hprod
    exact mul_right_cancel₀ h1 (by rw [hprod, ← pow_two, h])
  have hpow : projectivize (u^m) = 1 := by
    rw [map_pow]
    exact pow_orderOf_eq_one _
  have heq := eigenvalue_powers_eq_of_projective_pow_eq_one u b e he hpow
  have hpowprod : e 0^m * e 1^m = 1 := by rw [← mul_pow, hprod, one_pow]
  have hpow₀ : (e 0 ^ 2)^m = 1 := by
    rw [← pow_mul, Nat.mul_comm 2 m, pow_mul, pow_two]
    simpa only [← heq] using hpowprod
  have hpow₁ : (e 1 ^ 2)^m = 1 := by
    rw [← pow_mul, Nat.mul_comm 2 m, pow_mul, pow_two]
    simpa only [heq] using hpowprod
  have hTr := trace_power_eq u b e he
  let t (k : ℕ) := (Matrix.trace (matrix (u^k))).re
  have hreal (k : ℕ) : (t k : ℂ) = Matrix.trace (matrix (u^k)) := by
    apply trace_re_of_special_unitary (matrix_unitary _)
    have h : matrix (u^k) = (matrix u)^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, matrix_mul, ih, pow_succ]
    rw [h, Matrix.det_pow, hdet, one_pow]
  have hSq (k : ℕ) : (t k : ℂ)^2 = 2 + (e 0^2)^k + (e 1^2)^k := by
    rw [hreal, hTr]
    have hProd : e 0^k * e 1^k = 1 := by rw [← mul_pow, hprod, one_pow]
    rw [pow_right_comm (e 0) 2 k, pow_right_comm (e 1) 2 k]
    linear_combination 2 * hProd
  have hSum : (∑ k ∈ Finset.range m, t k ^ 2) = (2 : ℝ) * m := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hSq, Finset.sum_add_distrib, sum_geometric_eq_zero hne₀ hpow₀,
      sum_geometric_eq_zero hne₁ hpow₁, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  by_contra! hAll
  have hbound (k : ℕ) (hk : k ∈ (Finset.range m).erase 0) : t k ^ 2 ≤ 1 := by
    have hneq := (Finset.mem_erase.mp hk).1
    have hkₘ := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    have hnontriv : projectivize (u^k) ≠ 1 := by
      intro hg
      rw [map_pow, ← orderOf_dvd_iff_pow_eq_one] at hg
      exact (not_le_of_gt hkₘ) (Nat.le_of_dvd (Nat.pos_of_ne_zero hneq) hg)
    have ht := hAll k hnontriv
    have h := pow_le_pow_left₀ (abs_nonneg (t k)) ht 2
    simpa only [sq_abs, one_pow] using h
  have hzero : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have ht0 : t 0 = 2 := by simp [t, Matrix.trace_one]
  have hle : ∑ k ∈ (Finset.range m).erase 0, t k ^ 2 ≤ ((m-1 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ (Finset.range m).erase 0, (1 : ℝ) :=
        Finset.sum_le_sum (fun k hk => hbound k hk)
      _ = _ := by simp [Finset.card_erase_of_mem hzero]
  rw [← Finset.sum_erase_add _ _ hzero, ht0] at hSum
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hle
  have h4 : (4 : ℝ) ≤ m := by exact_mod_cast hLarge
  linarith

end
end AdditiveDichotomyRebuild.NativeResidualLargeProjectiveOrder
