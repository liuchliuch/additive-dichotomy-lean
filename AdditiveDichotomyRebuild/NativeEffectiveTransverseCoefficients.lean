import AdditiveDichotomyRebuild.NativeEffectiveTransverseEntries
import AdditiveDichotomyRebuild.NativeEffectiveScalarReciprocal

/-! Recover the coefficient of the actual nonzero hopping matrix from one
of its entries. Its reciprocal uses an actual bit program, so the final
exact normalization does not require a supplied coefficient algorithm. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveTransverse

open GateSemantics NativeEffectiveCleanControl TransverseControlReduction EncodedNativeLieControls
open CollectiveConservation
open OneSitePauliAlgebra (pauliX pauliY)
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem precise_recipe_with_programs {G : GateLibrary} {m n : ℕ}
    {A : QubitMatrix m} {B : QubitMatrix n}
    (hA : Generator G (skewOperator A)) (p : MatrixPrograms A)
    (r : TransverseMatrixRecipe A B) (hB : B ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ Generator G (skewOperator ((c : ℂ) • B)) ∧
      Nonempty (MatrixPrograms ((c : ℂ) • B)) := by
  refine recipe_up_to_scale (fun _ M => Generator G (skewOperator M) ∧ Nonempty (MatrixPrograms M))
    ?_ ?_ ?_ ⟨hA,⟨p⟩⟩ r hB
  · intro n M i j h
    obtain ⟨q⟩ := h.2
    exact ⟨skewExchangeAdd i j h.1,⟨matrixPrograms_exchangeAdd q i j⟩⟩
  · intro n M i s h
    obtain ⟨q⟩ := h.2
    exact ⟨skewCommonTail i s h.1,⟨matrixPrograms_commonTail q i s⟩⟩
  · intro n M i h
    obtain ⟨q⟩ := h.2
    exact ⟨skewCommonHead i h.1,⟨matrixPrograms_commonHead q i⟩⟩

private theorem half_algebraic : IsAlgebraic ℚ (1/2 : ℝ) := by
  have h : IsAlgebraic ℚ (1+1:ℝ) := isAlgebraic_one.add isAlgebraic_one
  have h2 : IsAlgebraic ℚ (2:ℝ) := by simpa only [one_add_one_eq_two] using h
  simpa only [one_div] using h2.inv

theorem hopping_algebraic : AlgebraicMatrix DualRailHopping.hopping := by
  have hx : AlgebraicMatrix pauliX := pauliBasis_algebraic 0
  have hy : AlgebraicMatrix pauliY := pauliBasis_algebraic 1
  have hp (A B : UnaryMatrix) (hA : AlgebraicMatrix A) (hB : AlgebraicMatrix B) :
      AlgebraicMatrix (DualRailHopping.pair A B) := by
    intro y x
    change IsAlgebraic ℚ (∏ i : Fin 2, ![A,B] i (y i) (x i))
    rw [Fin.prod_univ_two]
    exact (hA _ _).mul (hB _ _)
  exact (hp _ _ hx hy).sub (hp _ _ hy hx)

def hoppingPrograms : MatrixPrograms DualRailHopping.hopping :=
  matrixPrograms_algebraic hopping_algebraic

/-- The entry at (01,10) of the original hopping matrix is (2i).
The actual scalar evaluator therefore uses only that entry and one half. -/
def hoppingScalar {c : ℝ} (p : MatrixPrograms ((c : ℂ) • DualRailHopping.hopping)) :
    ScalarProgram c := by
  have he : (((c : ℂ) • DualRailHopping.hopping)
      (DualRailHopping.code 0) (DualRailHopping.code 1)).im = c * 2 := by
    simp only [Matrix.smul_apply,smul_eq_mul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      hopping_imag_entry,zero_mul,add_zero]
  have hk : ScalarProgram (c*2) := he ▸ (p (DualRailHopping.code 0) (DualRailHopping.code 1)).im
  have h := hk.mul (algebraicScalar (1/2) half_algebraic)
  have hmul : c*2*(1/2:ℝ) = c := by ring
  exact hmul ▸ h

theorem normalize_hopping {G : GateLibrary} {c : ℝ} (hc : c ≠ 0)
    (h : Generator G (skewOperator ((c : ℂ) • DualRailHopping.hopping)))
    (p : MatrixPrograms ((c : ℂ) • DualRailHopping.hopping)) :
    Generator G (skewOperator DualRailHopping.hopping) := by
  have ha := h.scaleApprox ((hoppingScalar p).inv hc)
  rw [← skewOperator_real_smul] at ha
  have hm : c⁻¹ • ((c : ℂ) • DualRailHopping.hopping) = DualRailHopping.hopping := by
    change (↑(c⁻¹) : ℂ) • ((c : ℂ) • DualRailHopping.hopping) = _
    rw [smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hc,Complex.ofReal_one,one_smul]
  rwa [hm] at ha

theorem effective_transverse_alternatives_exact {G : GateLibrary} {n : ℕ} {A : QubitMatrix (n+2)}
    (hT : ComputationalSlicing.IsTransverse A) (hH : A.conjTranspose = A) (hne : A ≠ 0)
    (hA : Generator G (skewOperator A)) (p : MatrixPrograms A) :
    (∃ (c : ℝ) (P : UnaryMatrix), c ≠ 0 ∧ IsEquatorialAxis P ∧
      A = (c : ℂ) • PauliSamplingCoordinates.tensor (fun _ : Fin (n+2) => P)) ∨
      Generator G (skewOperator DualRailHopping.hopping) := by
  rcases transverse_alternatives hT hH hne with h | r
  · exact Or.inl h
  · obtain ⟨c,hc,h,⟨q⟩⟩ := precise_recipe_with_programs hA p r hopping_ne_zero
    exact Or.inr (normalize_hopping hc h q)

end
end AdditiveDichotomyRebuild.NativeEffectiveTransverse
