import AdditiveDichotomyRebuild.TransverseControlReduction
import AdditiveDichotomyRebuild.ComputationalSlicingUnary

namespace AdditiveDichotomyRebuild.TransverseControlReduction
open GateSemantics ComputationalSlicing
open scoped BigOperators Matrix Kronecker ComplexOrder
noncomputable section

def flipAll {n : ℕ} (x : Bits n) : Bits n := fun i => flipBit (x i)

@[simp] theorem flipAll_flipAll {n : ℕ} (x : Bits n) : flipAll (flipAll x) = x := by
  funext i
  exact flipBit_flipBit (x i)

theorem exists_equal_bit_of_ne_flip {n : ℕ} {y x : Bits n} (h : y ≠ flipAll x) :
    ∃ i, y i = x i := by
  by_contra hh
  push Not at hh
  apply h
  funext i
  have hi := hh i
  change y i = flipBit (x i)
  generalize y i = a at hi ⊢
  generalize x i = b at hi ⊢
  fin_cases a <;> fin_cases b <;> simp_all [flipBit]

theorem transverse_supported {n : ℕ} {A : QubitMatrix n} (hA : IsTransverse A) :
    SupportedOnFlip flipAll A := by
  intro y x h
  exact hA y x (exists_equal_bit_of_ne_flip h)

theorem transverse_square_diagonal {n : ℕ} {A : QubitMatrix n} (hA : IsTransverse A) :
    ∀ y x, y ≠ x → (A * A) y x = 0 :=
  flip_supported_product_diagonal flipAll_flipAll (transverse_supported hA) (transverse_supported hA)

/-- Ordered port and remaining computational wires, with no basis change. -/
def portEquiv {n : ℕ} (i : Fin (n + 1)) : (Bit × Bits n) ≃ Bits (n + 1) :=
  Fin.insertNthEquiv (fun _ => Bit) i

def portMatrix {n : ℕ} (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) :
    Matrix (Bit × Bits n) (Bit × Bits n) ℂ := A.submatrix (portEquiv i) (portEquiv i)

def portBlock {n : ℕ} (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) (b c : Bit) :
    QubitMatrix n := A.submatrix
      (fun x : Bits n => Fin.insertNth (α := fun _ => Bit) i b x)
      (fun x : Bits n => Fin.insertNth (α := fun _ => Bit) i c x)

def portX {n : ℕ} (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) : QubitMatrix n :=
  (1 / 2 : ℂ) • (portBlock A i 0 1 + portBlock A i 1 0)

def portY {n : ℕ} (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) : QubitMatrix n :=
  (Complex.I / 2 : ℂ) • (portBlock A i 0 1 - portBlock A i 1 0)

theorem portBlock_same_zero {n : ℕ} {A : QubitMatrix (n + 1)}
    (hA : IsTransverse A) (i : Fin (n + 1)) (b : Bit) : portBlock A i b b = 0 := by
  ext y x
  exact hA _ _ ⟨i, by simp⟩

theorem transverse_port_decomposition {n : ℕ} {A : QubitMatrix (n + 1)}
    (hA : IsTransverse A) (i : Fin (n + 1)) :
    portMatrix A i = headTail (portX A i) (portY A i) := by
  have hz (b : Bit) := portBlock_same_zero hA i b
  ext ⟨b, y⟩ ⟨c, x⟩
  change portBlock A i b c y x = _
  fin_cases b <;> fin_cases c <;>
    simp only [headTail, Matrix.add_apply, Matrix.kronecker_apply,
      OneSitePauliAlgebra.pauliX, OneSitePauliAlgebra.pauliY,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    simp [portX, portY, hz, Matrix.smul_apply, Complex.I_sq] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

theorem portBlock_adjoint {n : ℕ} {A : QubitMatrix (n + 1)}
    (hH : A.conjTranspose = A) (i : Fin (n + 1)) (b c : Bit) :
    (portBlock A i b c).conjTranspose = portBlock A i c b := by
  simp only [portBlock, Matrix.conjTranspose_submatrix, hH]

theorem portX_hermitian {n : ℕ} {A : QubitMatrix (n + 1)}
    (hH : A.conjTranspose = A) (i : Fin (n + 1)) :
    (portX A i).conjTranspose = portX A i := by
  simp only [portX, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    portBlock_adjoint hH]
  simp
  module

theorem portY_hermitian {n : ℕ} {A : QubitMatrix (n + 1)}
    (hH : A.conjTranspose = A) (i : Fin (n + 1)) :
    (portY A i).conjTranspose = portY A i := by
  simp only [portY, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    portBlock_adjoint hH]
  simp
  module

theorem portBlock_supported {n : ℕ} {A : QubitMatrix (n + 1)}
    (hA : IsTransverse A) (i : Fin (n + 1)) (b c : Bit) :
    SupportedOnFlip flipAll (portBlock A i b c) := by
  intro y x h
  obtain ⟨j, hj⟩ := exists_equal_bit_of_ne_flip h
  apply hA _ _
  exact ⟨i.succAbove j, by simpa only [Fin.insertNth_apply_succAbove] using hj⟩

theorem portX_supported {n : ℕ} {A : QubitMatrix (n + 1)}
    (hA : IsTransverse A) (i : Fin (n + 1)) : SupportedOnFlip flipAll (portX A i) := by
  intro y x h
  simp only [portX, Matrix.smul_apply, Matrix.add_apply, portBlock_supported hA i 0 1 y x h,
    portBlock_supported hA i 1 0 y x h, add_zero, smul_zero]

theorem portY_supported {n : ℕ} {A : QubitMatrix (n + 1)}
    (hA : IsTransverse A) (i : Fin (n + 1)) : SupportedOnFlip flipAll (portY A i) := by
  intro y x h
  simp only [portY, Matrix.smul_apply, Matrix.sub_apply, portBlock_supported hA i 0 1 y x h,
    portBlock_supported hA i 1 0 y x h, sub_self, smul_zero]

theorem portMatrix_mul {n : ℕ} (A B : QubitMatrix (n + 1)) (i : Fin (n + 1)) :
    portMatrix (A * B) i = portMatrix A i * portMatrix B i :=
  (Matrix.submatrix_mul_equiv A B (portEquiv i) (portEquiv i) (portEquiv i)).symm

theorem square_head_diagonal {n : ℕ} {A : QubitMatrix (n + 1)}
    (hA : IsTransverse A) (i : Fin (n + 1))
    (hc : portX A i * portY A i = portY A i * portX A i) (b : Bit) (x : Bits n) :
    (A * A) (Fin.insertNth i b x) (Fin.insertNth i b x) =
      (portX A i * portX A i + portY A i * portY A i) x x := by
  change portMatrix (A * A) i (b, x) (b, x) = _
  rw [portMatrix_mul, transverse_port_decomposition hA i, headTail_square_of_commute hc]
  simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]

theorem square_diagonal_update_of_port_commute {n : ℕ} {A : QubitMatrix (n + 1)}
    (hA : IsTransverse A)
    (hc : ∀ i, portX A i * portY A i = portY A i * portX A i)
    (z : Bits (n + 1)) (i : Fin (n + 1)) (b : Bit) :
    (A * A) (Function.update z i b) (Function.update z i b) = (A * A) z z := by
  have he := (square_head_diagonal hA i (hc i) b (Fin.removeNth i z)).trans
    (square_head_diagonal hA i (hc i) (z i) (Fin.removeNth i z)).symm
  simpa only [Fin.insertNth_removeNth, Function.update_eq_self] using he

/-- Vanishing slice commutators at all actual ports make the square
independent of every computational bit, hence a scalar matrix. -/
theorem all_port_commute_scalar_square {n : ℕ} {A : QubitMatrix (n + 1)}
    (hA : IsTransverse A)
    (hc : ∀ i, portX A i * portY A i = portY A i * portX A i) :
    ∃ c : ℂ, A * A = c • 1 := by
  refine ⟨(A * A) (fun _ => 0) (fun _ => 0), ?_⟩
  ext y x
  by_cases h : y = x
  · subst y
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact constant_of_update_invariant (fun z => (A * A) z z)
      (square_diagonal_update_of_port_commute hA hc) x (fun _ => 0)
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero,
      transverse_square_diagonal hA y x h]

/-- A nonzero Hermitian matrix with scalar square is actually invertible. -/
theorem isUnit_of_nonzero_hermitian_scalar_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : A.conjTranspose = A) (hA : A ≠ 0)
    {c : ℂ} (hc : A * A = c • 1) : IsUnit A := by
  have hc0 : c ≠ 0 := by
    intro hz
    have hzero : A.conjTranspose * A = 0 := by rw [hH, hc, hz, zero_smul]
    exact hA (Matrix.conjTranspose_mul_self_eq_zero.mp hzero)
  refine ⟨⟨A, c⁻¹ • A, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · rw [smul_mul_assoc, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- Singularity forces a noncommuting pair of actual X/Y slices; neither
a slice choice nor a commutation-exclusion oracle is assumed. -/
theorem singular_transverse_has_noncommuting_port {n : ℕ} {A : QubitMatrix (n + 1)}
    (hT : IsTransverse A) (hH : A.conjTranspose = A) (hA : A ≠ 0) (hs : ¬ IsUnit A) :
    ∃ i : Fin (n + 1), portX A i * portY A i ≠ portY A i * portX A i := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := all_port_commute_scalar_square hT h
  exact hs (isUnit_of_nonzero_hermitian_scalar_square hH hA hc)

/-- Every nonzero singular transverse control has a literal finite
matrix recipe yielding the hopping matrix, using only two overlapping
copies, one bracket, one computational pin and a real rescaling. -/
theorem singular_transverse_extracts_hopping {n : ℕ} {A : QubitMatrix (n + 1)}
    (hT : IsTransverse A) (hH : A.conjTranspose = A) (hA : A ≠ 0) (hs : ¬ IsUnit A) :
    ∃ i : Fin (n + 1), ∃ s : Bits n, ∃ c : ℝ, c ≠ 0 ∧
      (c⁻¹ : ℂ) • pinTail
        (hermitianBracket (firstHead (portX A i) (portY A i))
          (secondHead (portX A i) (portY A i))) s = DualRailHopping.hopping := by
  obtain ⟨i, hi⟩ := singular_transverse_has_noncommuting_port hT hH hA hs
  obtain ⟨s, c, hc, _, he⟩ := noncommuting_transverse_slices_extract_hopping
    flipAll_flipAll (portX_supported hT i) (portY_supported hT i)
    (portX_hermitian hH i) (portY_hermitian hH i) hi
  exact ⟨i, s, c, hc, he⟩

/-- Place the original control at the first head and the common ordered
remaining wires; the second head is an identity spectator. -/
def firstOverlap {n : ℕ} (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) :
    Matrix ((Bit × Bit) × Bits n) ((Bit × Bit) × Bits n) ℂ :=
  fun y x => if y.1.2 = x.1.2 then
    A (Fin.insertNth i y.1.1 y.2) (Fin.insertNth i x.1.1 x.2) else 0

/-- The second copy has the other head and exactly the same tail. -/
def secondOverlap {n : ℕ} (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) :
    Matrix ((Bit × Bit) × Bits n) ((Bit × Bit) × Bits n) ℂ :=
  fun y x => if y.1.1 = x.1.1 then
    A (Fin.insertNth i y.1.2 y.2) (Fin.insertNth i x.1.2 x.2) else 0

theorem firstOverlap_eq_firstHead {n : ℕ} {A : QubitMatrix (n + 1)}
    (hT : IsTransverse A) (i : Fin (n + 1)) :
    firstOverlap A i = firstHead (portX A i) (portY A i) := by
  ext ⟨⟨a, b⟩, y⟩ ⟨⟨c, d⟩, x⟩
  have he := congrArg (fun M => M (a, y) (c, x)) (transverse_port_decomposition hT i)
  change A (Fin.insertNth i a y) (Fin.insertNth i c x) = _ at he
  by_cases h : b = d
  · subst d
    simpa [firstOverlap, firstHead, headTail, Matrix.kronecker_apply] using he
  · simp [firstOverlap, firstHead, Matrix.kronecker_apply, Matrix.one_apply, h]

theorem secondOverlap_eq_secondHead {n : ℕ} {A : QubitMatrix (n + 1)}
    (hT : IsTransverse A) (i : Fin (n + 1)) :
    secondOverlap A i = secondHead (portX A i) (portY A i) := by
  ext ⟨⟨a, b⟩, y⟩ ⟨⟨c, d⟩, x⟩
  have he := congrArg (fun M => M (b, y) (d, x)) (transverse_port_decomposition hT i)
  change A (Fin.insertNth i b y) (Fin.insertNth i d x) = _ at he
  by_cases h : a = c
  · subst c
    simpa [secondOverlap, secondHead, headTail, Matrix.kronecker_apply] using he
  · simp [secondOverlap, secondHead, Matrix.kronecker_apply, Matrix.one_apply, h]

/-- The singular branch now refers directly to two overlapping copies of
A, rather than separately available X/Y slices. The slices are only proof
coordinates and are never assumed available controls. -/
theorem singular_transverse_actual_overlap_hopping {n : ℕ} {A : QubitMatrix (n + 1)}
    (hT : IsTransverse A) (hH : A.conjTranspose = A) (hA : A ≠ 0) (hs : ¬ IsUnit A) :
    ∃ i : Fin (n + 1), ∃ s : Bits n, ∃ c : ℝ, c ≠ 0 ∧
      (c⁻¹ : ℂ) • pinTail (hermitianBracket (firstOverlap A i) (secondOverlap A i)) s =
        DualRailHopping.hopping := by
  obtain ⟨i, s, c, hc, he⟩ := singular_transverse_extracts_hopping hT hH hA hs
  exact ⟨i, s, c, hc, by
    rw [firstOverlap_eq_firstHead hT, secondOverlap_eq_secondHead hT]
    exact he⟩

end
end AdditiveDichotomyRebuild.TransverseControlReduction
