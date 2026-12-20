import AdditiveDichotomyRebuild.HomogeneousPowerActivation

/-! The homogeneous-power matrix argument depends only on its stated finite
operations. This interface contains no support, extraction or target oracle. -/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics ComputationalSlicing PauliNormalForm GlobalCommonDiagonal
open OneSitePauliAlgebra hiding UnaryMatrix
open TensorMonomialReflection
open TransverseControlReduction (hermitianBracket)
noncomputable section

structure MatrixControlClosure (R : {n : ℕ} → QubitMatrix n → Prop) : Prop where
  add {n : ℕ} {A B : QubitMatrix n} : R A → R B → R (A+B)
  scale {n : ℕ} {A : QubitMatrix n} (c : ℝ) : R A → R ((c : ℂ) • A)
  bracket {n : ℕ} {A B : QubitMatrix n} : R A → R B → R (hermitianBracket A B)
  place {k n : ℕ} (p : Placement k n) {A : QubitMatrix k} : R A → R (place p A)
  orderedCompress {k n : ℕ} (p : Placement k n) (z : Bits n) {A : QubitMatrix n} :
    R A → R (orderedCompression p z A)

def MatrixActivationEndpoint (R : {n : ℕ} → QubitMatrix n → Prop) : Prop :=
  (∃ A : QubitMatrix 1, ¬ IsScalar A ∧ R A) ∨ R DualRailHopping.hopping

def MatrixPadded (R : {n : ℕ} → QubitMatrix n → Prop) {n : ℕ} (A : QubitMatrix n) : Prop :=
  ∃ r, R (blockTensor A (xPower r))

theorem computationalSlice_eq_orderedCompression {n : ℕ} (A : QubitMatrix n)
    (s : Finset (Fin n)) (z : Bits n) :
    computationalSlice A s z = orderedCompression (slicePlacement s) z A := by
  have hs (x : Bits s.card) : sliceState s z x = fillPlacement (slicePlacement s) z x := by
    apply eq_of_restrict_eq_of_agreeOff
    · rw [restrict_fillPlacement]
      funext i
      exact sliceState_at_placement s z x i
    · intro w hw
      rw [range_slicePlacement_iff] at hw
      rw [sliceState_off s z x w hw]
      exact (fillPlacement_agreeOff (slicePlacement s) z x w
        (by rwa [range_slicePlacement_iff])).symm
  ext y x
  simp only [computationalSlice, orderedCompression, Matrix.submatrix_apply, hs]

namespace MatrixControlClosure
variable {R : {n : ℕ} → QubitMatrix n → Prop} (C : MatrixControlClosure R)
include C

theorem sub {n : ℕ} {A B : QubitMatrix n} (hA : R A) (hB : R B) : R (A-B) := by
  simpa [sub_eq_add_neg] using C.add hA (C.scale (-1) hB)

theorem wirePin {n : ℕ} {A : QubitMatrix n} (hA : R A) (i : Fin n) (b : Bit) :
    R (HomogeneousPowerActivation.wirePin i b A) := by
  rw [wirePin_eq_place_compression, computationalSlice_eq_orderedCompression]
  exact C.place _ (C.orderedCompress _ _ hA)

theorem involutionConjugate {n : ℕ} {A Q : QubitMatrix n} (hA : R A) (hQ : R Q)
    (hQ2 : Q*Q=1) : R (Q*A*Q) := by
  have h := C.add hA (C.scale (1/2) (C.bracket hQ (C.bracket hQ hA)))
  rw [involution_double_bracket Q A hQ2, smul_smul] at h
  norm_num at h
  exact h

theorem wireAdX {m n : ℕ} (hm : 2 ≤ m) (hpow : R (xPower m))
    {A : QubitMatrix n} (hA : R A) (i : Fin n) : R (HomogeneousPowerActivation.wireAdX i A) := by
  obtain ⟨p,hp⟩ := freshPower_place_of_ge_two i hm
  have hQ : R (blockTensor (siteOperator i pauliX) (xPower (m-1))) := hp ▸ C.place p hpow
  have h := C.orderedCompress (originalBlockPlacement n (m-1)) (fun _ => 0)
    (C.involutionConjugate (C.place (originalBlockPlacement n (m-1)) hA) hQ (freshPower_square i))
  rwa [freshPower_conjugation_pin] at h

theorem wireProject {m n : ℕ} (hm : 2 ≤ m) (hpow : R (xPower m))
    {A : QubitMatrix n} (hA : R A) (i : Fin n) (k : Fin 3) :
    R (HomogeneousPowerActivation.wireProject i k A) := by
  have hI : R (wireProjectI i A) := by
    rw [wireProjectI_eq_pins]
    simpa using C.scale (1/2) (C.add (C.wirePin hA i 0) (C.wirePin hA i 1))
  have hX := C.wireAdX hm hpow hA i
  fin_cases k
  · exact hI
  · simpa [HomogeneousPowerActivation.wireProject, wireProjectX] using
      C.sub (C.scale (1/2) (C.add hA hX)) hI
  · simpa [HomogeneousPowerActivation.wireProject, wireProjectYZ] using
      C.scale (1/2) (C.sub hA hX)

theorem projectWires {m n : ℕ} (hm : 2 ≤ m) (hpow : R (xPower m))
    {A : QubitMatrix n} (hA : R A) (is : List (Fin n)) (k : Fin n → Fin 3) :
    R (HomogeneousPowerActivation.projectWires is k A) := by
  induction is with
  | nil => exact hA
  | cons i is ih => exact C.wireProject hm hpow ih i (k i)

theorem padded {n : ℕ} {A : QubitMatrix n} (hA : R A) : MatrixPadded R A := by
  have hz : xPower 0 = (1 : QubitMatrix 0) := by
    ext y x
    simp [xPower, PauliSamplingCoordinates.tensor, Matrix.one_apply, Subsingleton.elim y x]
  refine ⟨0, ?_⟩
  rw [hz, ← originalBlock_place]
  exact C.place _ hA

theorem wireSliceZ {n : ℕ} {A : QubitMatrix n} (hA : R A) (i : Fin n) :
    R (wireSlice i 3 A) := by
  rw [wireSlice_Z_eq_pins]
  simpa using C.scale (1/2) (C.sub (C.wirePin hA i 0) (C.wirePin hA i 1))

theorem wireSliceY {m n : ℕ} (hm : 2 ≤ m) (hpow : R (xPower m))
    {A : QubitMatrix n} (hA : R A) (i : Fin n) :
    R (blockTensor (wireSlice i 2 A) (xPower (m-1))) := by
  obtain ⟨p,hp⟩ := freshPower_place_of_ge_two i hm
  have hQ : R (blockTensor (siteOperator i pauliX) (xPower (m-1))) := hp ▸ C.place p hpow
  have h := C.scale (1/2) (C.wirePin
    (C.bracket (C.place (originalBlockPlacement n (m-1)) hA) hQ) (leftIndex i) 0)
  rw [fresh_bracket_Y_pin, smul_smul] at h
  norm_num at h
  exact h

theorem sliceChain {m n : ℕ} (hm : 2 ≤ m) (hpow : R (xPower m))
    {A B : QubitMatrix n} (chain : WireSliceChain A B) (hA : MatrixPadded R A) :
    MatrixPadded R B := by
  induction chain with
  | refl A => exact hA
  | y i A chain ih =>
    apply ih
    obtain ⟨r,hr⟩ := hA
    have hy := C.wireSliceY hm hpow hr (leftIndex i)
    rw [wireSlice_blockTensor] at hy
    refine ⟨r+(m-1), ?_⟩
    rw [← padded_power_assoc_placement]
    exact C.place _ hy
  | z i A chain ih =>
    apply ih
    obtain ⟨r,hr⟩ := hA
    refine ⟨r, ?_⟩
    rw [← wireSlice_blockTensor]
    exact C.wireSliceZ hr (leftIndex i)

theorem removeTwo {m : ℕ} (hm : 2 ≤ m) (hpow : R (xPower m))
    (a : ℕ) (α β : ℝ) (hA : R (axisPower (a+2) (yzAxis α β))) :
    R (axisPower a (yzAxis α β)) := by
  obtain ⟨p₁,hp₁⟩ := first_are_placements a m hm
  obtain ⟨p₂,hp₂⟩ := second_are_placements a m hm
  obtain ⟨pF,hpF⟩ := source_are_placement a m (yzAxis α β)
  have h₁ : R (qubitRemovalFirst a m) := hp₁.symm ▸ C.place p₁ hpow
  have h₂ : R (qubitRemovalSecond a m) := hp₂.symm ▸ C.place p₂ hpow
  have hF : R (qubitRemovalSource a m (yzAxis α β)) := hpF.symm ▸ C.place pF hA
  have h := C.scale (-1/4) (C.orderedCompress (removalRetainedPorts a (m-2))
    (removalEndpoint a (m-2) 0 0 (fun _ => 0)) (C.bracket h₂ (C.bracket h₁ hF)))
  rw [← pinQubitRemoval_eq_orderedCompression] at h
  have he := qubit_pair_removal a m α β 0 0 (fun _ => 0)
  have hcast : (↑(-1 / 4 : ℝ) : ℂ) = -1 / 4 := by norm_num
  rw [hcast, he] at h
  exact h

theorem terminal (α β : ℝ) (hV : yzAxis α β ≠ 0)
    (hA : R (axisPower 1 (yzAxis α β))) : MatrixActivationEndpoint R := by
  by_cases hb : β = 0
  · have ha : α ≠ 0 := by simpa [hb] using (yzAxis_ne_zero_iff α β).mp hV
    right
    have h₁ : R (DualRailHopping.pair (yzAxis α β) pauliX) := (axisPower_one_eq_pair _) ▸ hA
    have h₂ : R (DualRailHopping.pair pauliX (yzAxis α β)) :=
      (terminal_swap_pair _ _) ▸ C.place terminalSwap h₁
    have h := C.scale α⁻¹ (C.sub h₂ h₁)
    rcases yz_terminal_extracts_unary_or_hopping α β hV with ⟨hb',_⟩ | ⟨_,he⟩
    · exact False.elim (hb' hb)
    · rw [Complex.ofReal_inv] at h
      exact he ▸ h
  · left
    refine ⟨axisPower 0 pauliX, X_unary_nonscalar, ?_⟩
    have h := C.scale β⁻¹ (C.orderedCompress terminalXPort (fun _ => 0) hA)
    rw [terminal_pin_axisPower, smul_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hb), one_smul] at h
    exact h

theorem axisPower_endpoint {m : ℕ} (hm : 2 ≤ m) (hpow : R (xPower m))
    (α β : ℝ) (hV : yzAxis α β ≠ 0) (a : ℕ) (hA : R (axisPower a (yzAxis α β))) :
    MatrixActivationEndpoint R := by
  induction a using Nat.twoStepInduction with
  | zero => exact Or.inl ⟨_,yz_unary_nonscalar α β hV,hA⟩
  | one => exact C.terminal α β hV hA
  | more a ih₀ ih₁ => exact ih₀ (C.removeTwo hm hpow a α β hA)

theorem two_word_endpoint {m n : ℕ} (hm : 2 ≤ m) (hpow : R (xPower m))
    (k : Fin n → Fin 3) (j : Fin n) (α β : ℝ) (hab : α ≠ 0 ∨ β ≠ 0) (r : ℕ)
    (hA : R (blockTensor ((α : ℂ) • PauliSamplingCoordinates.pauli (terminalWord k j 2) +
      (β : ℂ) • PauliSamplingCoordinates.pauli (terminalWord k j 3)) (xPower r))) :
    MatrixActivationEndpoint R := by
  rw [two_words_eq_axisPatternTensor, axisPatternTensor_padded] at hA
  have h := C.orderedCompress (axisXPorts (paddedPattern k r) (leftIndex j)) (fun _ => 0) hA
  rw [compress_axisPatternTensor] at h
  exact C.axisPower_endpoint hm hpow α β ((yzAxis_ne_zero_iff α β).mpr hab) _ h

/-- The full finite extraction from one actual Hermitian matrix outside the
X tensor algebra, without any assumption on algebraicity of that matrix. -/
theorem activation_of_outside_X_algebra {m n : ℕ} (hm : 2 ≤ m) (hpow : R (xPower m))
    (A : QubitMatrix n) (hH : A.conjTranspose = A)
    (ho : A ∉ UnaryAxisTensorAlgebra.axisTensorAlgebra pauliX n) (hA : R A) :
    MatrixActivationEndpoint R := by
  obtain ⟨k,hk,j,hj⟩ := outside_X_algebra_has_nonzero_YZ_component A ho
  have hHk := pauliComponent_hermitian A hH k
  obtain ⟨B,q,α,β,chain,_hB,_hBH,_hqj,_hrest,hab,he⟩ :=
    finite_slicing_to_two_words _ k j (pauliComponent_hasWirePattern A k) hj hHk hk
  have hP := C.projectWires hm hpow hA (List.ofFn (fun i : Fin n => i)) k
  change R (projectAllWires k A) at hP
  rw [projectAllWires_eq_pauliComponent] at hP
  obtain ⟨r,hr⟩ := C.sliceChain hm hpow chain.some (C.padded hP)
  rw [he] at hr
  exact C.two_word_endpoint hm hpow q j α β hab r hr

end MatrixControlClosure
end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
