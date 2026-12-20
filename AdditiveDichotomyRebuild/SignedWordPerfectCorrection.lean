import AdditiveDichotomyRebuild.PerfectCommutatorCorrection
import AdditiveDichotomyRebuild.SignedWordCommutatorStability
import Mathlib.Data.List.FinRange

/-! # Actual signed native words for finite perfect commutator corrections

The inverse occurrences below are exact syntactic inverses of the chosen
factor words. The finite flow construction and its perturbation estimate
are combined into one actual word, with the `4h+1` refinement length bound.
-/
namespace AdditiveDichotomyRebuild.SignedWordPerfectCorrection

open GateSemantics PositiveWordSubstitution SignedWordCommutatorStability
  UnitaryCommutatorStability PerfectCommutatorCorrection
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {G : GateLibrary} {n : ℕ}
local notation "Op" => WeakCompressionBounds.Operator (Bits n)

/-- The evaluator acts first with the first listed gate, so products of
word evaluations require this reversed chronological concatenation. -/
def reverseConcat : List (SignedWord G n) → SignedWord G n
  | [] => []
  | w :: ws => reverseConcat ws ++ w

theorem reverseConcat_operator (ws : List (SignedWord G n)) :
    wordOperator (reverseConcat ws) = (ws.map wordOperator).prod := by
  induction ws with
  | nil => simp [reverseConcat, wordOperator, evaluateSigned]
  | cons w ws ih =>
      simp only [reverseConcat, wordOperator_append, ih, List.map_cons, List.prod_cons]

theorem reverseConcat_length (ws : List (SignedWord G n)) :
    (reverseConcat ws).length = (ws.map List.length).sum := by
  induction ws with
  | nil => simp [reverseConcat]
  | cons w ws ih => simp only [reverseConcat, List.length_append, ih,
      List.map_cons, List.sum_cons]; omega

def finiteCorrectionWord {h : ℕ} (u v : Fin h → SignedWord G n) : SignedWord G n :=
  reverseConcat (List.ofFn (fun i => commutatorWord (u i) (v i)))

theorem finiteCorrectionWord_operator {h : ℕ} (u v : Fin h → SignedWord G n) :
    wordOperator (finiteCorrectionWord u v) =
      (List.ofFn (fun i => commutator (wordOperator (u i)) (wordOperator (v i)))).prod := by
  simp only [finiteCorrectionWord, reverseConcat_operator, List.map_ofFn,
    commutatorWord_operator, Function.comp_def]

theorem finiteCorrectionWord_length {h : ℕ} (u v : Fin h → SignedWord G n) :
    (finiteCorrectionWord u v).length = ∑ i, 2 * ((u i).length + (v i).length) := by
  simp only [finiteCorrectionWord, reverseConcat_length, List.map_ofFn,
    commutatorWord_length, List.sum_ofFn, Function.comp_def]

theorem finiteCorrectionWord_length_le {h : ℕ} (u v : Fin h → SignedWord G n)
    (N : ℕ) (hu : ∀ i, (u i).length ≤ N) (hv : ∀ i, (v i).length ≤ N) :
    (finiteCorrectionWord u v).length ≤ 4 * h * N := by
  rw [finiteCorrectionWord_length]
  calc
    _ ≤ ∑ _i : Fin h, 4 * N := by
      apply Finset.sum_le_sum
      intro i _
      have := hu i
      have := hv i
      omega
    _ = _ := by simp; ring

theorem finiteCorrectionWord_perturbation {h : ℕ} (U V : Fin h → Op)
    (u v : Fin h → SignedWord G n)
    (hU : ∀ i, U i ∈ unitary Op) (hV : ∀ i, V i ∈ unitary Op)
    {δ q : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hq : 0 ≤ q)
    (heu : ∀ i, ‖U i - wordOperator (u i)‖ ≤ δ)
    (hev : ∀ i, ‖V i - wordOperator (v i)‖ ≤ δ)
    (hrU : ∀ i, ‖U i - 1‖ ≤ q * Real.sqrt δ)
    (hrV : ∀ i, ‖V i - 1‖ ≤ q * Real.sqrt δ) :
    ‖(List.ofFn (fun i => commutator (U i) (V i))).prod -
        wordOperator (finiteCorrectionWord u v)‖ ≤
      (h : ℝ) * (4 * q + 2) * δ * Real.sqrt δ := by
  rw [finiteCorrectionWord_operator]
  have he (i : Fin h) := commutator_perturbation_sqrt (hU i) (hV i)
    (wordOperator_unitary (u i)) (wordOperator_unitary (v i))
    hδ hδ1 hq (heu i) (hev i) (hrU i) (hrV i)
  have hh := list_product_error_uniform (List.finRange h)
    (fun i => commutator (U i) (V i))
    (fun i => commutator (wordOperator (u i)) (wordOperator (v i)))
    (fun i => commutator_mem_unitary (hU i) (hV i))
    (fun i => commutator_mem_unitary (wordOperator_unitary (u i)) (wordOperator_unitary (v i))) he
  simpa only [← List.ofFn_eq_map, List.length_finRange, Nat.cast_ofNat,
    mul_assoc] using hh

def wordCorrectionConstant (h : ℕ) (C L : ℝ) : ℝ :=
  correctionConstant h C L + (h : ℝ) * (4 * factorConstant C L + 2)

/-- Analytic correction and replacement of all factors by actual native
words retain the `δ sqrt δ` gain, with no separate inverse error. -/
theorem signed_perfect_correction {h : ℕ} (A B : Fin h → Op)
    (hA : ∀ i, A i ∈ skewAdjoint Op) (hB : ∀ i, B i ∈ skewAdjoint Op)
    {C L δ : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (ha : ∀ i, ‖A i‖ ≤ L) (hb : ∀ i, ‖B i‖ ≤ L)
    (X : Op) (c : Fin h → ℝ) (hX : X = ∑ i, c i • GroupCommutatorBounds.bracket (A i) (B i))
    (hδ : 0 ≤ δ) (hc : ∀ i, |c i| ≤ C * δ) (hsmall : δ ≤ correctionRadius h C L)
    (u v : Fin h → SignedWord G n)
    (heu : ∀ i, ‖leftFactor (A i) (c i) - wordOperator (u i)‖ ≤ δ)
    (hev : ∀ i, ‖rightFactor (B i) (c i) - wordOperator (v i)‖ ≤ δ) :
    ‖wordOperator (finiteCorrectionWord u v) - NormedSpace.exp X‖ ≤
      wordCorrectionConstant h C L * δ * Real.sqrt δ := by
  obtain ⟨hflow, hfactors⟩ := perfect_commutator_correction A B hA hB hC hL ha hb X c hX hδ hc hsmall
  have hp := finiteCorrectionWord_perturbation
    (fun i => leftFactor (A i) (c i)) (fun i => rightFactor (B i) (c i)) u v
    (fun i => (hfactors i).1) (fun i => (hfactors i).2.1)
    hδ (radius_small_bounds h hC hL hδ hsmall).1 (factorConstant_nonneg hC hL)
    heu hev (fun i => (hfactors i).2.2.1) (fun i => (hfactors i).2.2.2)
  change ‖correctionProduct A B c - wordOperator (finiteCorrectionWord u v)‖ ≤ _ at hp
  calc
    _ ≤ ‖wordOperator (finiteCorrectionWord u v) - correctionProduct A B c‖ +
        ‖correctionProduct A B c - NormedSpace.exp X‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (h : ℝ) * (4 * factorConstant C L + 2) * δ * Real.sqrt δ +
        correctionConstant h C L * δ * Real.sqrt δ := by
      exact add_le_add (by simpa only [norm_sub_rev] using hp) hflow
    _ = _ := by unfold wordCorrectionConstant; ring

/-- A residual correction is applied after the old word. This is the
literal native-word length recurrence used by the refinement schedule. -/
theorem append_correction_length {h : ℕ} (w : SignedWord G n)
    (u v : Fin h → SignedWord G n) (N : ℕ) (hw : w.length ≤ N)
    (hu : ∀ i, (u i).length ≤ N) (hv : ∀ i, (v i).length ≤ N) :
    (w ++ finiteCorrectionWord u v).length ≤ (4 * h + 1) * N := by
  have hc := finiteCorrectionWord_length_le u v N hu hv
  simp only [List.length_append]
  nlinarith

theorem append_correction_error (w d : SignedWord G n) (U X : Op)
    (hresidual : NormedSpace.exp X * wordOperator w = U) :
    ‖wordOperator (w ++ d) - U‖ = ‖wordOperator d - NormedSpace.exp X‖ := by
  rw [wordOperator_append, ← hresidual, ← sub_mul]
  exact CStarRing.norm_mul_mem_unitary _ (wordOperator_unitary w)

end
end AdditiveDichotomyRebuild.SignedWordPerfectCorrection
