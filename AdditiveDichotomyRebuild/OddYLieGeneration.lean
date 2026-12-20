import AdditiveDichotomyRebuild.DualRailHopping

/-! A finite Lie-generation certificate for all odd-Y Pauli tensors on
three rebits. The generators are explicit complex matrices in the
computational basis. -/
namespace AdditiveDichotomyRebuild.OddYLieGeneration
open GateSemantics PauliSamplingCoordinates DualRailHopping
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators Matrix
noncomputable section

def mulLabel (a b : Fin 4) : Fin 4 :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] a b

def mulPhase (a b : Fin 4) : ℂ :=
  ![![1,1,1,1], ![1,1,Complex.I,-Complex.I],
    ![1,-Complex.I,1,Complex.I], ![1,Complex.I,-Complex.I,1]] a b

theorem unary_product (a b : Fin 4) :
    unaryPauli a * unaryPauli b = mulPhase a b • unaryPauli (mulLabel a b) := by
  fin_cases a <;> fin_cases b <;> ext y x <;> fin_cases y <;> fin_cases x <;>
    simp [unaryPauli, mulPhase, mulLabel, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

def productLabel {n : ℕ} (p q : Label n) : Label n := fun i => mulLabel (p i) (q i)

theorem pauli_product {n : ℕ} (p q : Label n) :
    pauli p * pauli q = (∏ i, mulPhase (p i) (q i)) • pauli (productLabel p q) := by
  rw [pauli, pauli, ← tensor_mul]
  ext y x
  simp [tensor, unary_product, pauli, productLabel, Finset.prod_mul_distrib]

@[simp] theorem productLabel_three (a b c d e f : Fin 4) :
    productLabel ![a,b,c] ![d,e,f] = ![mulLabel a d, mulLabel b e, mulLabel c f] := by
  funext i
  fin_cases i <;> rfl

/-- An explicit enumeration: 3 unary, 12 ordered two-body, 12 three-body
one-Y, and the three-Y tensor. -/
def oddLabel : Fin 28 → Label 3 :=
  ![![2, 0, 0], ![0, 2, 0], ![0, 0, 2], ![1, 2, 0], ![3, 2, 0], ![1, 0, 2], ![3, 0, 2], ![2, 1, 0], ![2, 3, 0], ![0, 1, 2], ![0, 3, 2], ![2, 0, 1], ![2, 0, 3], ![0, 2, 1], ![0, 2, 3], ![2, 1, 1], ![2, 1, 3], ![2, 3, 1], ![2, 3, 3], ![1, 2, 1], ![1, 2, 3], ![3, 2, 1], ![3, 2, 3], ![1, 1, 2], ![1, 3, 2], ![3, 1, 2], ![3, 3, 2], ![2, 2, 2]]

def OddY (p : Label 3) : Prop :=
  ((if p 0 = 2 then 1 else 0) + (if p 1 = 2 then 1 else 0) +
    (if p 2 = 2 then 1 else 0)) % 2 = 1

instance (p : Label 3) : Decidable (OddY p) := inferInstanceAs (Decidable (_ % 2 = 1))

theorem oddLabel_injective : Function.Injective oddLabel := by decide

theorem oddLabel_odd (k : Fin 28) : OddY (oddLabel k) := by
  fin_cases k <;> decide

theorem oddLabel_complete (p : Label 3) : OddY p ↔ ∃ k, oddLabel k = p := by
  have hp : p = ![p 0, p 1, p 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hp]
  generalize p 0 = a
  generalize p 1 = b
  generalize p 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- The initial controls are precisely unary Y and ordered XY or ZY. -/
def seedLabel (k : Fin 15) : Label 3 := oddLabel (Fin.castLE (by decide) k)

def leftWitness : Fin 13 → Fin 15 := ![8, 8, 7, 7, 4, 4, 3, 3, 3, 3, 4, 4, 3]
def rightWitness : Fin 13 → Fin 15 := ![13, 14, 13, 14, 11, 12, 11, 12, 10, 9, 10, 9, 6]
def bracketScale : Fin 13 → ℝ := ![(1/2), (1/2), (-1/2), (-1/2), (1/2), (1/2), (-1/2), (-1/2), (-1/2), (1/2), (-1/2), (1/2), (1/2)]

def remainingIndex (k : Fin 13) : Fin 28 := ⟨15 + k, by omega⟩

/-- Every nonseed odd-Y tensor is one real multiple of a bracket of seeds. -/
theorem bracket_certificate (k : Fin 13) :
    pauli (oddLabel (remainingIndex k)) =
      bracketScale k • bracket (pauli (seedLabel (leftWitness k)))
        (pauli (seedLabel (rightWitness k))) := by
  fin_cases k <;>
    simp [bracket, pauli_product, oddLabel, seedLabel, remainingIndex,
      leftWitness, rightWitness, bracketScale, mulLabel,
      mulPhase, Fin.prod_univ_succ] <;>
    ext y x <;> apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im] <;> ring

/-- The least matrix family containing the displayed controls and closed
under real linear operations and the actual Hermitian commutator. -/
inductive Generated : QubitMatrix 3 → Prop
  | seed (k : Fin 15) : Generated (pauli (seedLabel k))
  | smul (r : ℝ) {A} : Generated A → Generated (r • A)
  | add {A B} : Generated A → Generated B → Generated (A + B)
  | bracket {A B} : Generated A → Generated B → Generated (DualRailHopping.bracket A B)

theorem all_odd_generated (k : Fin 28) : Generated (pauli (oddLabel k)) := by
  by_cases hk : k.val < 15
  · exact Generated.seed ⟨k, hk⟩
  · let j : Fin 13 := ⟨k.val - 15, by omega⟩
    have hj : remainingIndex j = k := by apply Fin.ext; dsimp [remainingIndex, j]; omega
    rw [← hj, bracket_certificate]
    exact Generated.smul _ (Generated.bracket (Generated.seed _) (Generated.seed _))

theorem every_odd_generated (p : Label 3) (hp : OddY p) : Generated (pauli p) := by
  obtain ⟨k, rfl⟩ := (oddLabel_complete p).mp hp
  exact all_odd_generated k

end
end AdditiveDichotomyRebuild.OddYLieGeneration
