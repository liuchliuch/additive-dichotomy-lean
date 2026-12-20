import AdditiveDichotomyRebuild.NativeEffectiveDualRailSeeds
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlSum
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlScalar
import AdditiveDichotomyRebuild.BinaryAlgebraicPauliSamplingTable

/-! The algebraic real skew generators on three rebits have effective
six-rail flows. Their coefficient programs are the existing real algebraic
bisection programs, applied to the actual Pauli expansion. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveDualRail

open GateSemantics PauliSamplingCoordinates PauliRealSkewCore
open EncodedNativeLieControls EncodedInvariantCore
open OddYLieGeneration OddYLieBasis DualRailHopping
open NativeEffectiveCleanControl CollectiveConservation BinaryDyadicFixedPrecision
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 1800000

variable {G : GateLibrary}

private theorem effective_zero (hD : Generator G (skewOperator hopping)) :
    Generator G (skewOperator (0 : QubitMatrix 6)) := by
  have hz : (0 : QubitMatrix 6) = fixedValue 0 0 • physicalY 0 := by
    ext y x
    simp [fixedValue]
  rw [hz, skewOperator_real_smul]
  exact (effective_physicalY hD 0).scale 0 0

private theorem effective_sum {ι : Type*}
    (hD : Generator G (skewOperator hopping)) (s : Finset ι)
    (A : ι → QubitMatrix 3)
    (hA : ∀ i ∈ s, ∃ P : QubitMatrix 6,
      Represents sixRailCode P (A i) ∧ Generator G (skewOperator P)) :
    ∃ P : QubitMatrix 6, Represents sixRailCode P (∑ i ∈ s, A i) ∧
      Generator G (skewOperator P) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [Represents], effective_zero hD⟩
  | @insert i s hi ih =>
      obtain ⟨P, hP, hGP⟩ := hA i (Finset.mem_insert_self _ _)
      obtain ⟨Q, hQ, hGQ⟩ := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      rw [Finset.sum_insert hi]
      refine ⟨P + Q, hP.add hQ, ?_⟩
      rw [skewOperator_add]
      exact hGP.add hGQ

private theorem algebraic_pauli {n : ℕ} (p : Label n) : AlgebraicMatrix (pauli p) := by
  intro y x
  change IsAlgebraic ℚ (∏ i, unaryPauli (p i) (y i) (x i))
  apply mem_algebraicClosure_iff.mp
  exact (algebraicClosure ℚ ℂ).prod_mem (fun i _ => mem_algebraicClosure_iff.mpr
    (BinaryAlgebraicPauliSampling.unaryPauli_algebraic (p i) (y i) (x i)))

private theorem coefficientScale_algebraic {n : ℕ} {B : QubitMatrix n}
    (hB : AlgebraicMatrix B) (p : Label n) :
    IsAlgebraic ℚ (realCoefficient B p * (Real.sqrt 2)⁻¹ ^ n) := by
  have hTwo : IsAlgebraic ℚ (Real.sqrt 2) :=
    algebraic_sqrt (isAlgebraic_natCast 2) (by norm_num)
  have hRoot : IsAlgebraic ℚ rootTwo := (algebraic_ofReal_iff _).mpr hTwo
  have ht : IsAlgebraic ℚ (Matrix.trace (pauli p * B)) :=
    algebraic_finset_sum _ _ (fun i _ => ((algebraic_pauli p).mul hB) i i)
  have hc : IsAlgebraic ℚ (coefficient B p) := by
    rw [coefficient_formula]
    exact (hRoot.inv.pow _).mul ht
  exact (algebraic_re hc).mul (hTwo.inv.pow _)

/-- The physical effective generator intertwines the literal six-rail
encoding with the specified algebraic real skew operator. -/
theorem algebraicRealSkew_realization
    (hD : Generator G (skewOperator hopping)) (A : RealQubitMatrix 3)
    (hA : A ∈ realSkew 3) (hAlg : ∀ i j, IsAlgebraic ℚ (A i j)) :
    ∃ P : QubitMatrix 6, Represents sixRailCode P (complexify A) ∧
      Generator G (Matrix.toEuclideanCLM (𝕜 := ℂ) P) := by
  classical
  let B := (-Complex.I) • complexify A
  let c (p : Label 3) : ℝ := realCoefficient B p * (Real.sqrt 2)⁻¹ ^ 3
  let s : Finset (Label 3) := Finset.univ.filter OddY
  have hB : B.conjTranspose = B := hermitian_of_real_skew A hA
  have hBAlg : AlgebraicMatrix B := fun i j =>
    algebraic_I.neg.mul ((algebraic_ofReal_iff _).mpr (hAlg i j))
  have hcoeff (p : Label 3) : coefficient B p • basisMatrix p = c p • pauli p := by
    rw [basisMatrix_eq_real_scale, ← realCoefficient_cast B hB p]
    ext y x
    simp [c, Complex.real_smul, mul_assoc]
  have hnot (p : Label 3) (hp : ¬ OddY p) : c p = 0 := by
    dsimp [c]
    rw [realCoefficient_zero_of_symmetric A hA p (even_transpose p hp), zero_mul]
  have hExpansion : B = ∑ p ∈ s, c p • pauli p := calc
    B = ∑ p : Label 3, c p • pauli p := by
      conv_lhs => rw [pauli_complete B]
      simp only [hcoeff]
    _ = ∑ p ∈ s, c p • pauli p := by
      change _ = ∑ p ∈ Finset.univ.filter OddY, c p • pauli p
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : OddY p <;> simp [hp, hnot]
  have hTerm (p : Label 3) (hp : p ∈ s) :
      ∃ P : QubitMatrix 6, Represents sixRailCode P (c p • pauli p) ∧
        Generator G (skewOperator P) := by
    have hodd : OddY p := (Finset.mem_filter.mp hp).2
    obtain ⟨k, rfl⟩ := (oddLabel_complete p).mp hodd
    obtain ⟨P, hP, hGP⟩ := effective_odd_realization hD k
    refine ⟨c (oddLabel k) • P, hP.real_smul _, ?_⟩
    rw [skewOperator_real_smul]
    exact hGP.algebraicScale _ (coefficientScale_algebraic hBAlg _)
  obtain ⟨H, hH, hGH⟩ := effective_sum hD s _ hTerm
  rw [← hExpansion] at hH
  refine ⟨Complex.I • H, ?_, hGH⟩
  convert hH.smul Complex.I using 1
  simp [B, smul_smul]

end
end AdditiveDichotomyRebuild.NativeEffectiveDualRail
