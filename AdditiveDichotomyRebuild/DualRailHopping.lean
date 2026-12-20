import AdditiveDichotomyRebuild.PauliTensorCore

/-!
# Dual-rail hopping identities

For the ordered placements of `GateSemantics`, the hopping Hamiltonian
D satisfies i[D₁₂, D₂₃] = 2 Z₂ D₁₃. It preserves the dual-rail subspace
and acts there as −2Y in the ordered basis 01, 10. These are matrix
identities independent of any Lie generation or compilation argument.
-/
namespace AdditiveDichotomyRebuild.DualRailHopping

open GateSemantics PauliSamplingCoordinates
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators Matrix
noncomputable section

/-- Hermitian-control bracket, with the source's sign convention. -/
def bracket {n : ℕ} (A B : QubitMatrix n) : QubitMatrix n :=
  Complex.I • (A * B - B * A)

def pair (A B : UnaryMatrix) : QubitMatrix 2 := tensor ![A, B]
def triple (A B C : UnaryMatrix) : QubitMatrix 3 := tensor ![A, B, C]

def hopping : QubitMatrix 2 := pair pauliX pauliY - pair pauliY pauliX

def port12 : Placement 2 3 := ⟨![0, 1], by decide⟩
def port23 : Placement 2 3 := ⟨![1, 2], by decide⟩
def port13 : Placement 2 3 := ⟨![0, 2], by decide⟩

def D12 : QubitMatrix 3 := triple pauliX pauliY 1 - triple pauliY pauliX 1
def D23 : QubitMatrix 3 := triple 1 pauliX pauliY - triple 1 pauliY pauliX
def D13 : QubitMatrix 3 := triple pauliX 1 pauliY - triple pauliY 1 pauliX

theorem triple_mul (A B C D E F : UnaryMatrix) :
    triple A B C * triple D E F = triple (A * D) (B * E) (C * F) := by
  rw [triple, triple, ← tensor_mul]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem triple_smul_left (a : ℂ) (A B C : UnaryMatrix) :
    triple (a • A) B C = a • triple A B C := by
  ext y x
  simp [triple, tensor, Fin.prod_univ_succ, mul_assoc]

theorem triple_smul_middle (a : ℂ) (A B C : UnaryMatrix) :
    triple A (a • B) C = a • triple A B C := by
  ext y x
  simp [triple, tensor, Fin.prod_univ_succ]
  ring

theorem triple_smul_right (a : ℂ) (A B C : UnaryMatrix) :
    triple A B (a • C) = a • triple A B C := by
  ext y x
  simp [triple, tensor, Fin.prod_univ_succ]
  ring

theorem XY : pauliX * pauliY = Complex.I • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem YX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem XX : pauliX * pauliX = 1 := by
  simpa [unaryPauli] using unaryPauli_square 1

theorem YY : pauliY * pauliY = 1 := by
  simpa [unaryPauli] using unaryPauli_square 2

/-- Ordered overlapping placements give the exact whole-space commutator. -/
theorem hopping_bracket : bracket D12 D23 = (2 : ℂ) • (triple 1 pauliZ 1 * D13) := by
  simp only [bracket, D12, D23, D13, sub_mul, mul_sub, triple_mul,
    one_mul, mul_one, XY, YX, XX, YY, triple_smul_middle]
  ext y x
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  ring_nf
  simp [sub_eq_add_neg]

/-- The left overlapping control uses ordered ports (1,2). -/
theorem place12_hopping : place port12 hopping = D12 := by
  ext y x
  simp [place, AgreeOff, port12, restrict, hopping, pair, triple, D12, tensor,
    Fin.forall_fin_succ, Fin.prod_univ_succ, Matrix.one_apply]
  split_ifs <;> ring

/-- The right overlapping control uses ordered ports (2,3). -/
theorem place23_hopping : place port23 hopping = D23 := by
  ext y x
  simp [place, AgreeOff, port23, restrict, hopping, pair, triple, D23, tensor,
    Fin.forall_fin_succ, Fin.prod_univ_succ, Matrix.one_apply]
  split_ifs <;> ring

/-- The target control uses ordered ports (1,3), not an unordered edge. -/
theorem place13_hopping : place port13 hopping = D13 := by
  ext y x
  simp [place, AgreeOff, port13, restrict, hopping, pair, triple, D13, tensor,
    Fin.forall_fin_succ, Fin.prod_univ_succ, Matrix.one_apply]
  split_ifs <;> ring

/-- Computational dual-rail encoding: zero is 01, one is 10. -/
def code (b : Bit) : Bits 2 := if b = 0 then ![0, 1] else ![1, 0]

theorem code_injective : Function.Injective code := by
  intro a b h
  have h0 := congrFun h 0
  fin_cases a <;> fin_cases b <;> simp [code] at h0 ⊢

theorem hopping_on_code (a b : Bit) :
    hopping (code a) (code b) = ((-2 : ℂ) • pauliY) a b := by
  fin_cases a <;> fin_cases b <;>
    simp [hopping, pair, tensor, code, pauliX, pauliY, Fin.prod_univ_succ] <;> ring

/-- Off-code amplitudes vanish exactly at the final hopping Hamiltonian. -/
theorem hopping_no_leakage (y : Bits 2) (b : Bit)
    (hy : y ∉ Set.range code) : hopping y (code b) = 0 := by
  have hy0 : y ≠ ![0, 1] := by
    intro h
    apply hy
    exact ⟨0, by simp [code, h]⟩
  have hy1 : y ≠ ![1, 0] := by
    intro h
    apply hy
    exact ⟨1, by simp [code, h]⟩
  have he : y = ![y 0, y 1] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hy0 hy1 ⊢
  generalize y 0 = a at *
  generalize y 1 = c at *
  fin_cases a <;> fin_cases c <;> fin_cases b <;>
    simp_all [hopping, pair, tensor, code, pauliX, pauliY, Fin.prod_univ_succ]

theorem first_rail_Z_on_code (a b : Bit) :
    pair pauliZ 1 (code a) (code b) = pauliZ a b := by
  fin_cases a <;> fin_cases b <;>
    simp [pair, tensor, code, pauliZ, Fin.prod_univ_succ, Matrix.one_apply]

end
end AdditiveDichotomyRebuild.DualRailHopping
