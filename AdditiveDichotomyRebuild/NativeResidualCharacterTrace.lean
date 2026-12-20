import AdditiveDichotomyRebuild.NativeUnaryBootstrapAssembly

/-! The trivial-character correction of the constructed special-unitary
lift is a sum of nonnegative real powers at even widths. -/
namespace AdditiveDichotomyRebuild.NativeResidualCharacterTrace

open GateSemantics Representation FiniteCharacterAsymptotics
open NativeUnaryBootstrapAssembly ProjectiveTower
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem trace_re_of_special_unitary {A : UnaryMatrix} (hA : IsUnitary A) (hd : A.det = 1) :
    ((Matrix.trace A).re : ℂ) = Matrix.trace A := by
  have hleft : A.adjugate * A = 1 := by rw [Matrix.adjugate_mul, hd, one_smul]
  have ha : Aᴴ = A.adjugate := by
    calc
      Aᴴ = (A.adjugate * A) * Aᴴ := by rw [hleft, one_mul]
      _ = A.adjugate := by rw [Matrix.mul_assoc, hA.2, mul_one]
  have ht : Matrix.trace A.adjugate = Matrix.trace A := by
    simp [Matrix.adjugate_fin_two, Matrix.trace, Fin.sum_univ_two, add_comm]
  have hstar : star (Matrix.trace A) = Matrix.trace A := by
    rw [← Matrix.trace_conjTranspose, ha, ht]
  have him := congrArg Complex.im hstar
  simp at him
  apply Complex.ext
  · simp
  · simp
    linarith

theorem characterLift_trace_re (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (a : characterLift G hf hm) :
    ((Matrix.trace (matrix a.val)).re : ℂ) = Matrix.trace (matrix a.val) :=
  trace_re_of_special_unitary (matrix_isUnitary a.val) a.property.1

/-- One nonscalar trace contributes a lower bound to the exact
trivial-character remainder. -/
theorem even_trivial_remainder_lower_bound (L : Subgroup U2) [Fintype L]
    (hreal : ∀ a : L, ((Matrix.trace (matrix a.val)).re : ℂ) = Matrix.trace (matrix a.val))
    {a : L} (ha : a ∉ scalarKernel L) (n : ℕ) (hn : Even n) :
    (Fintype.card L : ℝ)⁻¹ * |(Matrix.trace (matrix a.val)).re| ^ n ≤
      (nonscalarRemainder (Representation.trivial ℂ L ℂ) n).re := by
  classical
  let τ := Representation.trivial ℂ L ℂ
  let f (g : L) := (Matrix.trace (matrix g.val)).re ^ n
  let S := Finset.univ.filter fun g : L => g ∉ scalarKernel L
  have hchar (g : L) : τ.character g = 1 := by
    simp [τ, Representation.character, Representation.trivial]
  have hsum : nonscalarRemainder τ n =
      (((Fintype.card L : ℝ)⁻¹ * ∑ g ∈ S, f g : ℝ) : ℂ) := by
    unfold nonscalarRemainder
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [hchar, star_one, one_mul, ← hreal g]
    exact (Complex.ofReal_pow _ _).symm
  rw [hsum, Complex.ofReal_re]
  have habs (x : ℝ) : |x| ^ n = x ^ n := by
    obtain ⟨k,hk⟩ := hn
    rw [show n = 2*k by omega, pow_mul, pow_mul, sq_abs]
  rw [habs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.single_le_sum (f := f) (fun g _ => hn.pow_nonneg _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩)

end
end AdditiveDichotomyRebuild.NativeResidualCharacterTrace
