import AdditiveDichotomyRebuild.UnitaryCommutatorStability
import AdditiveDichotomyRebuild.PositiveWordSubstitution

/-! Exact formal adjoints inside actual signed native commutator words.
The approximation error is only that of the two chosen factor words. -/
namespace AdditiveDichotomyRebuild.SignedWordCommutatorStability
open GateSemantics PositiveWordSubstitution UnitaryCommutatorStability
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {G : GateLibrary} {n : ℕ}

def inverseApplication (a : SignedApplication G n) : SignedApplication G n :=
  ⟨a.application,!a.inverse⟩

@[simp] theorem inverseApplication_matrix (a : SignedApplication G n) :
    (inverseApplication a).matrix=a.matrix.conjTranspose := by
  cases a with
  | mk application inverse =>
    cases inverse <;> simp [inverseApplication,SignedApplication.matrix]

def inverseWord (w : SignedWord G n) : SignedWord G n :=
  w.reverse.map inverseApplication

theorem evaluateSigned_append (u v : SignedWord G n) :
    evaluateSigned (u++v)=evaluateSigned v*evaluateSigned u := by
  induction u with
  | nil => simp [evaluateSigned]
  | cons a u ih => simp [evaluateSigned,ih,mul_assoc]

@[simp] theorem inverseWord_evaluate (w : SignedWord G n) :
    evaluateSigned (inverseWord w)=(evaluateSigned w).conjTranspose := by
  induction w with
  | nil => simp [inverseWord,evaluateSigned]
  | cons a w ih =>
    simp only [inverseWord,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    rw [evaluateSigned_append]
    change evaluateSigned [inverseApplication a]*evaluateSigned (inverseWord w)=_
    rw [ih]
    simp [evaluateSigned,Matrix.conjTranspose_mul]

@[simp] theorem inverseWord_length (w : SignedWord G n) :
    (inverseWord w).length=w.length := by simp [inverseWord]

/-- Chronological order accounts for the convention that the first listed
gate acts first. Both inverse words are constructed exactly, not approximated. -/
def commutatorWord (u v : SignedWord G n) : SignedWord G n :=
  inverseWord v++inverseWord u++v++u

theorem commutatorWord_evaluate (u v : SignedWord G n) :
    evaluateSigned (commutatorWord u v)=matrixCommutator (evaluateSigned u) (evaluateSigned v) := by
  simp only [commutatorWord,evaluateSigned_append,inverseWord_evaluate,matrixCommutator]
  noncomm_ring

theorem commutatorWord_length (u v : SignedWord G n) :
    (commutatorWord u v).length=2*(u.length+v.length) := by
  simp only [commutatorWord,List.length_append,inverseWord_length]
  omega

def wordOperator (w : SignedWord G n) : WeakCompressionBounds.Operator (Bits n) :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) (evaluateSigned w)

theorem wordOperator_unitary (w : SignedWord G n) :
    wordOperator w∈unitary (WeakCompressionBounds.Operator (Bits n)) :=
  CleanEndpointBlocks.toEuclideanCLM_mem_unitary (evaluateSigned_isUnitary w)

theorem wordOperator_append (u v : SignedWord G n) :
    wordOperator (u++v)=wordOperator v*wordOperator u := by
  unfold wordOperator
  rw [evaluateSigned_append,map_mul]

theorem commutatorWord_operator (u v : SignedWord G n) :
    wordOperator (commutatorWord u v)=commutator (wordOperator u) (wordOperator v) := by
  let Φ := Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Bits n)
  change Φ (evaluateSigned (commutatorWord u v))=
    commutator (Φ (evaluateSigned u)) (Φ (evaluateSigned v))
  rw [commutatorWord_evaluate]
  change Φ (evaluateSigned u*evaluateSigned v*star (evaluateSigned u)*star (evaluateSigned v))=_
  rw [map_mul,map_mul,map_mul,map_star,map_star]
  rfl

def correctionWord (u v : ℕ→SignedWord G n) : ℕ→SignedWord G n
  | 0 => []
  | h+1 => commutatorWord (u h) (v h)++correctionWord u v h

theorem correctionWord_operator (u v : ℕ→SignedWord G n) (h : ℕ) :
    wordOperator (correctionWord u v h)=
      orderedProduct (fun j=>commutator (wordOperator (u j)) (wordOperator (v j))) h := by
  induction h with
  | zero => simp [correctionWord,wordOperator,evaluateSigned,orderedProduct]
  | succ h ih =>
    simp only [correctionWord,wordOperator_append,ih,commutatorWord_operator,orderedProduct]

theorem correctionWord_length (u v : ℕ→SignedWord G n) (h : ℕ) :
    (correctionWord u v h).length=∑j∈Finset.range h,2*((u j).length+(v j).length) := by
  induction h with
  | zero => simp [correctionWord]
  | succ h ih =>
    simp only [correctionWord,List.length_append,commutatorWord_length,ih,Finset.sum_range_succ]
    omega

theorem correctionWord_length_le (u v : ℕ→SignedWord G n) (h L : ℕ)
    (hu : ∀j<h,(u j).length≤L) (hv : ∀j<h,(v j).length≤L) :
    (correctionWord u v h).length≤4*h*L := by
  rw [correctionWord_length]
  calc
    _ ≤ ∑j∈Finset.range h,4*L := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have := hu j hj'
      have := hv j hj'
      omega
    _ = _ := by simp; ring

/-- Concrete signed words use their own exact formal inverse evaluations.
Only the two forward factor approximations enter the operator-norm budget. -/
theorem commutatorWord_perturbation {U V : QubitMatrix n}
    (hU : IsUnitary U) (hV : IsUnitary V) (u v : SignedWord G n) :
    l2OperatorNorm (matrixCommutator U V-evaluateSigned (commutatorWord u v)) ≤
      2*(l2OperatorNorm (U-evaluateSigned u)*l2OperatorNorm (V-1)+
        l2OperatorNorm (V-evaluateSigned v)*l2OperatorNorm (U-1)+
        l2OperatorNorm (U-evaluateSigned u)*l2OperatorNorm (V-evaluateSigned v)) := by
  rw [commutatorWord_evaluate]
  exact matrix_commutator_perturbation hU hV (evaluateSigned_isUnitary u) (evaluateSigned_isUnitary v)

/-- The actual finite native-word correction realizes the product gain.
There is no extra approximation for the formal inverse occurrences. -/
theorem correctionWord_error_sqrt
    (U V : ℕ→WeakCompressionBounds.Operator (Bits n)) (u v : ℕ→SignedWord G n)
    (hU : ∀j,U j∈unitary (WeakCompressionBounds.Operator (Bits n)))
    (hV : ∀j,V j∈unitary (WeakCompressionBounds.Operator (Bits n)))
    {δ K : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (hK : 0≤K)
    (heU : ∀j,‖U j-wordOperator (u j)‖≤δ) (heV : ∀j,‖V j-wordOperator (v j)‖≤δ)
    (hrU : ∀j,‖U j-1‖≤K*Real.sqrt δ) (hrV : ∀j,‖V j-1‖≤K*Real.sqrt δ) (h : ℕ) :
    ‖orderedProduct (fun j=>commutator (U j) (V j)) h-wordOperator (correctionWord u v h)‖ ≤
      (h:ℝ)*(4*K+2)*δ*Real.sqrt δ := by
  rw [correctionWord_operator]
  exact commutator_product_perturbation_sqrt U V (fun j=>wordOperator (u j))
    (fun j=>wordOperator (v j)) hU hV (fun j=>wordOperator_unitary (u j))
    (fun j=>wordOperator_unitary (v j)) hδ hδ1 hK heU heV hrU hrV h

end
end AdditiveDichotomyRebuild.SignedWordCommutatorStability
