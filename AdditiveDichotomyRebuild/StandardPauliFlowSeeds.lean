import AdditiveDichotomyRebuild.StandardPauliFlowSeedsTransport
import AdditiveDichotomyRebuild.StandardQuantumToffoli
import AdditiveDichotomyRebuild.PauliTensorCore

/-! Literal single and two-wire Pauli generators in the original standard
commutator flow. The two-wire coupling comes from the exact native CNOT,
and H and T squared implement the required local axis changes. -/
namespace AdditiveDichotomyRebuild.StandardPauliFlowSeeds

open GateSemantics StandardQuantumGateLibrary StandardQuantumGateInverse
open StandardQuantumToffoli StandardUnaryFlow
open PauliSamplingCoordinates
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open MainDichotomySpecification (unaryH unaryT)
open NoncommutingUnaryNativeControl (unaryMatrixEquiv unaryMatrixEquiv_apply)
open NativeInversePlacement ClosedMatrixIdentityComponent
open scoped Matrix Matrix.Norms.L2Operator BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

def singleLabel {n : ℕ} (i : Fin n) (a : Fin 4) : Label n :=
  fun k => if k = i then a else 0

def pairLabel {n : ℕ} (i j : Fin n) (a b : Fin 4) : Label n :=
  fun k => if k = i then a else if k = j then b else 0

@[simp] theorem singleLabel_self {n : ℕ} (i : Fin n) (a : Fin 4) :
    singleLabel i a i = a := by simp [singleLabel]

theorem singleLabel_of_ne {n : ℕ} {i k : Fin n} (h : k ≠ i) (a : Fin 4) :
    singleLabel i a k = 0 := by simp [singleLabel, h]

@[simp] theorem pairLabel_left {n : ℕ} (i j : Fin n) (a b : Fin 4) :
    pairLabel i j a b i = a := by simp [pairLabel]

theorem pairLabel_right {n : ℕ} {i j : Fin n} (h : j ≠ i) (a b : Fin 4) :
    pairLabel i j a b j = b := by simp [pairLabel, h]

theorem pairLabel_of_ne {n : ℕ} {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j)
    (a b : Fin 4) : pairLabel i j a b k = 0 := by simp [pairLabel, hi, hj]

def siteOperator {n : ℕ} (i : Fin n) (A : UnaryMatrix) : QubitMatrix n :=
  place (wirePlacement i) (unaryMatrixEquiv A)

private theorem siteOperator_apply {n : ℕ} (i : Fin n) (A : UnaryMatrix) (y x : Bits n) :
    siteOperator i A y x =
      (by classical exact if AgreeOff (wirePlacement i) y x then A (y i) (x i) else 0) :=
  rfl

@[simp] theorem siteOperator_one {n : ℕ} (i : Fin n) : siteOperator i 1 = 1 := by
  rw [siteOperator, map_one, place_one]

theorem siteOperator_mul {n : ℕ} (i : Fin n) (A B : UnaryMatrix) :
    siteOperator i (A * B) = siteOperator i A * siteOperator i B := by
  rw [siteOperator, map_mul, place_mul]
  rfl

theorem siteOperator_adjoint {n : ℕ} (i : Fin n) (A : UnaryMatrix) :
    siteOperator i Aᴴ = (siteOperator i A)ᴴ := by
  change place (wirePlacement i) (unaryMatrixEquiv (star A)) = _
  rw [map_star]
  exact (place_conjTranspose (wirePlacement i) (unaryMatrixEquiv A)).symm

private theorem agreeOff_wire {n : ℕ} (i : Fin n) (y x : Bits n) :
    AgreeOff (wirePlacement i) y x ↔ ∀ k, k ≠ i → y k = x k := by
  constructor
  · intro h k hk
    apply h k
    rintro ⟨s, hs⟩
    exact hk hs.symm
  · intro h k hk
    apply h k
    rintro rfl
    exact hk ⟨0, rfl⟩

theorem siteOperator_tensor {n : ℕ} (i : Fin n) (A : UnaryMatrix) :
    siteOperator i A = tensor (fun k => if k = i then A else 1) := by
  classical
  ext y x
  rw [siteOperator_apply]
  change _ = ∏ k : Fin n, (if k = i then A else 1) (y k) (x k)
  rw [← Finset.mul_prod_erase Finset.univ
    (fun k : Fin n => (if k = i then A else 1) (y k) (x k)) (Finset.mem_univ i)]
  simp only [ite_true]
  have hrest : (∏ k ∈ Finset.univ.erase i, (if k = i then A else 1) (y k) (x k)) =
      if AgreeOff (wirePlacement i) y x then 1 else 0 := by
    by_cases h : AgreeOff (wirePlacement i) y x
    · rw [ite_eq_left h]
      apply Finset.prod_eq_one
      intro k hk
      have hki := (Finset.mem_erase.mp hk).1
      simp [hki, Matrix.one_apply, (agreeOff_wire i y x).mp h k hki]
    · rw [ite_eq_right h]
      have hnot : ¬ (∀ k, k ≠ i → y k = x k) := fun he => h ((agreeOff_wire i y x).mpr he)
      push Not at hnot
      obtain ⟨k, hki, he⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩)
        (by simp [hki, he])
  rw [hrest]
  split_ifs <;> simp

theorem siteOperator_mul_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (A B : UnaryMatrix) :
    siteOperator i A * siteOperator j B =
      tensor (fun k => if k = i then A else if k = j then B else 1) := by
  rw [siteOperator_tensor, siteOperator_tensor, ← tensor_mul]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k; simp [hij]
  · by_cases hj : k = j
    · subst k; simp [hij.symm]
    · simp [hi, hj]

theorem siteOperator_commutes_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (A B : UnaryMatrix) :
    siteOperator i A * siteOperator j B = siteOperator j B * siteOperator i A := by
  rw [siteOperator_mul_of_ne hij, siteOperator_mul_of_ne hij.symm]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k; simp [hij]
  · by_cases hj : k = j
    · subst k; simp [hij.symm]
    · simp [hi, hj]

theorem pauli_singleLabel {n : ℕ} (i : Fin n) (a : Fin 4) :
    pauli (singleLabel i a) = siteOperator i (unaryPauli a) := by
  rw [siteOperator_tensor, pauli]
  congr 1
  funext k
  by_cases hi : k = i <;> simp [singleLabel, hi, unaryPauli]

theorem pauli_pairLabel {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : Fin 4) :
    pauli (pairLabel i j a b) = siteOperator i (unaryPauli a) * siteOperator j (unaryPauli b) := by
  rw [siteOperator_mul_of_ne hij, pauli]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k; simp [pairLabel]
  · by_cases hj : k = j
    · subst k; simp [pairLabel, hij.symm]
    · simp [pairLabel, hi, hj, unaryPauli]

private theorem unaryPauli_trace_zero {a : Fin 4} (ha : a ≠ 0) :
    Matrix.trace (unaryPauli a) = 0 := by
  fin_cases a <;> first
    | exact (ha rfl).elim
    | norm_num [unaryPauli, pauliX, pauliY, pauliZ, Matrix.trace,
        Matrix.diag_apply, Fin.sum_univ_two]

theorem single_mem {n : ℕ} (i : Fin n) {a : Fin 4} (ha : a ≠ 0) :
    Complex.I • pauli (singleLabel i a) ∈ standardCommFlow n := by
  have hherm : (unaryMatrixEquiv (unaryPauli a))ᴴ = unaryMatrixEquiv (unaryPauli a) := by
    change star (unaryMatrixEquiv (unaryPauli a)) = _
    rw [← map_star]
    exact congrArg unaryMatrixEquiv (unaryPauli_hermitian a)
  have htrace : Matrix.trace (unaryMatrixEquiv (unaryPauli a)) = 0 := by
    calc
      _ = Matrix.trace (unaryPauli a) :=
        Equiv.sum_comp NoncommutingUnaryNativeControl.oneBitEquiv (fun j => unaryPauli a j j)
      _ = 0 := unaryPauli_trace_zero ha
  have hX : Complex.I • unaryMatrixEquiv (unaryPauli a) ∈ standardCommFlow 1 := by
    apply traceless_skew_mem_standard_unary
    · rw [Matrix.conjTranspose_smul, hherm, Complex.star_def, Complex.conj_I, neg_smul]
    · rw [Matrix.trace_smul, htrace, smul_zero]
  have h := place_mem_standardCommFlow (wirePlacement i) hX
  rw [place_smul] at h
  rw [pauli_singleLabel]
  exact h

def zSign (a : Bit) : ℂ := if a = 0 then 1 else -1

theorem zSign_xorBit (a b : Bit) : zSign (xorBit a b) = zSign a * zSign b := by
  fin_cases a <;> fin_cases b <;> norm_num [xorBit, zSign, flipBit]

theorem siteOperator_Z_diagonal {n : ℕ} (i : Fin n) :
    siteOperator i pauliZ = Matrix.diagonal (fun x => zSign (x i)) := by
  have hZ : pauliZ = Matrix.diagonal zSign := by
    ext y x
    fin_cases y <;> fin_cases x <;> norm_num [zSign, pauliZ]
  classical
  ext y x
  rw [siteOperator_apply, hZ, Matrix.diagonal_apply, Matrix.diagonal_apply, agreeOff_wire]
  by_cases h : y = x
  · subst y
    simp
  · by_cases hrest : ∀ k : Fin n, k ≠ i → y k = x k
    · have hne : y i ≠ x i := by
        intro he
        apply h
        funext k
        by_cases hk : k = i
        · subst k; exact he
        · exact hrest k hk
      simp [h, hne]
    · simp [h, hrest]

private theorem cnotApplication_adjoint {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (cnotApplication i j hij).matrixᴴ = (cnotApplication i j hij).matrix := by
  let C := MainDichotomySpecification.pairCNOT.submatrix
    MainDichotomySpecification.twoBitEquiv MainDichotomySpecification.twoBitEquiv
  change (place (pairPlacement i j hij) C)ᴴ = place (pairPlacement i j hij) C
  rw [place_conjTranspose]
  unfold C
  rw [Matrix.conjTranspose_submatrix, pairCNOT_adjoint]

private theorem basisMap_conj_diagonal_of_involutive {α : Type} [Fintype α] [DecidableEq α]
    {f : α → α} (hf : Function.Involutive f) (d : α → ℂ) :
    basisMap f (fun _ => 1) * Matrix.diagonal d * basisMap f (fun _ => 1) =
      Matrix.diagonal (fun x => d (f x)) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · rw [Matrix.mul_diagonal]
    by_cases h : y = x <;> simp [basisMap, hf x, h]
  · intro z _ hz
    simp [basisMap, hz]
  · simp

/-- Literal full-register CNOT conjugation, with the control and target in
their original ordered positions and all other wires left untouched. -/
theorem cnotConjugates_targetZ {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (cnotApplication i j hij).matrix * siteOperator j pauliZ * (cnotApplication i j hij).matrixᴴ =
      siteOperator i pauliZ * siteOperator j pauliZ := by
  rw [cnotApplication_adjoint]
  simp only [cnotApplication_matrix, siteOperator_Z_diagonal]
  have hf : Function.Involutive (cnotPerm i j hij : Bits n → Bits n) :=
    (cnotPerm i j hij).left_inv
  calc
    _ = Matrix.diagonal (fun x => zSign ((cnotPerm i j hij x) j)) :=
      basisMap_conj_diagonal_of_involutive hf (fun x => zSign (x j))
    _ = _ := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext x
      change zSign (cnotAction i j x j) = zSign (x i) * zSign (x j)
      rw [cnotAction_target, zSign_xorBit]

private def unaryRotation : Fin 4 → UnaryMatrix := ![1, unaryH, phaseS * unaryH, 1]

def siteRotation {n : ℕ} (i : Fin n) (a : Fin 4) : QubitMatrix n :=
  siteOperator i (unaryRotation a)

theorem hadamardApplication_site {n : ℕ} (i : Fin n) :
    (hadamardApplication i).matrix = siteOperator i unaryH := rfl

theorem tApplication_site {n : ℕ} (i : Fin n) :
    (tApplication i).matrix = siteOperator i unaryT := rfl

theorem sitePhaseS_eq_T_squared {n : ℕ} (i : Fin n) :
    siteOperator i phaseS = (tApplication i).matrix ^ 2 := by
  rw [← unaryT_sq, tApplication_site, pow_two, pow_two, siteOperator_mul]

theorem siteRotation_mem {n : ℕ} (i : Fin n) (a : Fin 4) :
    siteRotation i a ∈ standardGroup n := by
  have hH : siteOperator i unaryH ∈ standardGroup n :=
    hadamardApplication_site i ▸ gate_mem_nativeMatrixMonoid (hadamardApplication i)
  have hS : siteOperator i phaseS ∈ standardGroup n := by
    rw [sitePhaseS_eq_T_squared]
    exact (standardGroup n).pow_mem (gate_mem_nativeMatrixMonoid (tApplication i)) 2
  fin_cases a
  · simp [siteRotation, unaryRotation]
  · exact hH
  · change siteOperator i (phaseS * unaryH) ∈ standardGroup n
    rw [siteOperator_mul]
    exact (standardGroup n).mul_mem hS hH
  · simp [siteRotation, unaryRotation]

theorem siteRotation_Z {n : ℕ} (i : Fin n) {a : Fin 4} (ha : a ≠ 0) :
    siteRotation i a * siteOperator i pauliZ * (siteRotation i a)ᴴ =
      siteOperator i (unaryPauli a) := by
  rw [siteRotation, ← siteOperator_adjoint, ← siteOperator_mul, ← siteOperator_mul]
  congr 1
  fin_cases a
  · exact (ha rfl).elim
  · exact hadamard_pauliZ
  · change unaryAd (phaseS * unaryH) pauliZ = pauliY
    have He : unaryAd (phaseS * unaryH) pauliZ = unaryAd phaseS (unaryAd unaryH pauliZ) := by
      simp only [unaryAd, Matrix.conjTranspose_mul, mul_assoc]
    rw [He, hadamard_pauliZ, phaseS_pauliX]
  · simp [unaryRotation, unaryPauli]

theorem siteRotation_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : Fin 4) (A : UnaryMatrix) :
    siteRotation i a * siteOperator j A * (siteRotation i a)ᴴ = siteOperator j A := by
  have hU := Unitary.mem_iff.mp
    (nativeMatrixMonoid_unitary standardLibrary n (siteRotation_mem i a))
  have hm := siteOperator_commutes_of_ne hij (unaryRotation a) A
  change siteRotation i a * siteOperator j A = siteOperator j A * siteRotation i a at hm
  rw [hm, mul_assoc, ← Matrix.star_eq_conjTranspose, hU.2, mul_one]

private theorem conjugate_mul {n : ℕ} {U : QubitMatrix n} (h : IsUnitary U)
    (A B : QubitMatrix n) :
    U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ) := by
  calc
    _ = U * A * 1 * B * Uᴴ := by rw [mul_one, mul_assoc U A B]
    _ = _ := by rw [← h.1]; noncomm_ring

private theorem imaginary_conjugate_mem {n : ℕ} {U A : QubitMatrix n}
    (hU : U ∈ standardGroup n) (hA : Complex.I • A ∈ standardCommFlow n) :
    Complex.I • (U * A * Uᴴ) ∈ standardCommFlow n := by
  have hh := nativeCommFlow_conjugate_mem hU hA
  simpa only [mul_smul_comm, smul_mul_assoc] using hh

theorem pair_mem {n : ℕ} (i j : Fin n) (hij : i ≠ j) {a b : Fin 4}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Complex.I • pauli (pairLabel i j a b) ∈ standardCommFlow n := by
  have hZ := single_mem j (a := 3) (by decide)
  rw [pauli_singleLabel] at hZ
  change Complex.I • siteOperator j pauliZ ∈ standardCommFlow n at hZ
  have hZZ := imaginary_conjugate_mem (gate_mem_nativeMatrixMonoid (cnotApplication i j hij)) hZ
  rw [cnotConjugates_targetZ] at hZZ
  have hAZ := imaginary_conjugate_mem (siteRotation_mem i a) hZZ
  have hUi := Unitary.mem_iff.mp
    (nativeMatrixMonoid_unitary standardLibrary n (siteRotation_mem i a))
  rw [conjugate_mul hUi, siteRotation_Z i ha, siteRotation_of_ne hij] at hAZ
  have hAB := imaginary_conjugate_mem (siteRotation_mem j b) hAZ
  have hUj := Unitary.mem_iff.mp
    (nativeMatrixMonoid_unitary standardLibrary n (siteRotation_mem j b))
  rw [conjugate_mul hUj, siteRotation_of_ne hij.symm, siteRotation_Z j hb] at hAB
  simpa only [pauli_pairLabel hij] using hAB

end
end AdditiveDichotomyRebuild.StandardPauliFlowSeeds
