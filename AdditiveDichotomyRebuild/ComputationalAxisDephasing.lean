import AdditiveDichotomyRebuild.UnaryAxisDiagonalNormalizer
import AdditiveDichotomyRebuild.ComputationalSlicing
import AdditiveDichotomyRebuild.TransverseControlReductionAssembly

namespace AdditiveDichotomyRebuild.ComputationalAxisControl
open GateSemantics OneSitePauliAlgebra GlobalCommonDiagonal
open ComputationalSlicing UnaryAxisDiagonalNormalizer
noncomputable section

/-- The complement of actual local computational Z dephasing. -/
def zOdd {n : ℕ} (i : Fin n) (A : QubitMatrix n) : QubitMatrix n :=
  (1 / 2 : ℂ) • (A - zPauli i * A * zPauli i)

theorem zPauli_hermitian {n : ℕ} (i : Fin n) :
    (zPauli i).conjTranspose = zPauli i := by
  ext y x
  by_cases h : y=x
  · subst y
    by_cases h : x i = 0 <;> simp [zPauli, Matrix.conjTranspose_apply, h]
  · simp [zPauli, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem zOdd_apply {n : ℕ} (i : Fin n) (A : QubitMatrix n) (y x : Bits n) :
    zOdd i A y x = if y i = x i then 0 else A y x := by
  classical
  simp only [zOdd, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, zPauli]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    mul_ite, mul_zero, Finset.sum_ite_eq']
  generalize y i = a
  generalize x i = b
  fin_cases a <;> fin_cases b <;> simp <;> ring

theorem zOdd_hermitian {n : ℕ} (i : Fin n) {A : QubitMatrix n}
    (hA : A.conjTranspose = A) : (zOdd i A).conjTranspose = zOdd i A := by
  simp only [zOdd, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, zPauli_hermitian, hA, mul_assoc]
  norm_num

@[simp] theorem zOdd_diagonal {n : ℕ} (i : Fin n) (A : QubitMatrix n) (x : Bits n) :
    zOdd i A x x = 0 := by simp [zOdd_apply]

theorem zOdd_nonscalar_of_entry {n : ℕ} (i : Fin n) (A : QubitMatrix n)
    (y x : Bits n) (hne : y i ≠ x i) (hA : A y x ≠ 0) : ¬ IsScalar (zOdd i A) := by
  rintro ⟨c,hc⟩
  have hyx : y ≠ x := fun he => hne (congrFun he i)
  have he := congrArg (fun M : QubitMatrix n => M y x) hc
  simp [zOdd_apply, hne, hyx] at he
  exact hA he

/-- Nonmonomiality supplies the native gate, original Z port, and a
nontrivial local dephasing complement without any off-diagonal hypothesis. -/
theorem native_nonzero_dephasing (G : GateLibrary) (hm : ¬ SatisfiesMonomialCondition G) :
    ∃ (g : Fin G.size) (i j : Fin (G.arity g)),
      let A := zOdd j (G.matrix g * siteOperator i pauliZ * (G.matrix g).conjTranspose)
      ¬ IsScalar A ∧ A.conjTranspose = A ∧ ∀ x, A x x = 0 := by
  obtain ⟨g,i,y,x,hxy,hn⟩ := native_forward_axis_offDiagonal G hm identityFrame
    (N:=pauliZ) (CommonUnaryFrame.unaryConj_identity pauliZ)
  simp only [inFrame_identity] at hn
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ x j := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  refine ⟨g,i,j,zOdd_nonscalar_of_entry j _ y x hj hn, ?_, zOdd_diagonal j _⟩
  apply zOdd_hermitian
  rw [siteOperator_pauliZ]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    zPauli_hermitian, mul_assoc]

/-- Computational slicing of the derived zero-diagonal matrix yields an
actual nonzero equatorial unary compression or an actual transverse one. -/
theorem zero_diagonal_slicing {n : ℕ} {A : QubitMatrix n}
    (hA : ¬ IsScalar A) (hH : A.conjTranspose = A) (hD : ∀ x, A x x = 0) :
    (∃ (i : Fin n) (z : Bits n) (a b : ℝ),
      unarySlice A i z ≠ 0 ∧ (unarySlice A i z).conjTranspose = unarySlice A i z ∧
      unarySlice A i z = (a : ℂ) • pauliX + (b : ℂ) • pauliY) ∨
    (∃ (c : ℝ) (s : Finset (Fin n)) (z : Bits n), 2 ≤ s.card ∧
      let B := computationalSlice (A-(c:ℂ)•(1:QubitMatrix n)) s z
      B ≠ 0 ∧ B.conjTranspose = B ∧ IsTransverse B) := by
  rcases computational_slicing hH hA with h | h
  · obtain ⟨i,z,hs,hh,he⟩ := h
    obtain ⟨a,b,he⟩ := he hD
    refine Or.inl ⟨i,z,a,b,?_,hh,he⟩
    intro hz
    exact hs ⟨0, by simp [hz]⟩
  · exact Or.inr h

end
end AdditiveDichotomyRebuild.ComputationalAxisControl
