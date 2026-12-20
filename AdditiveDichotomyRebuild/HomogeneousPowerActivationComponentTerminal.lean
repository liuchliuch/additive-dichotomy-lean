import AdditiveDichotomyRebuild.HomogeneousPowerActivationComponentSlicing

namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation

open GateSemantics OneSitePauliAlgebra GlobalCommonDiagonal PauliSamplingCoordinates
open scoped BigOperators
noncomputable section

theorem HasWirePattern.coefficient_support {n : ℕ} {A : QubitMatrix n}
    {k : Fin n → Fin 3} (hk : HasWirePattern A k) (p : Label n)
    (hp : coefficient A p ≠ 0) : componentPattern p = k := by
  funext i
  have he := congrArg (fun M => coefficient M p) (hk i)
  rw [coefficient_wireProject] at he
  by_contra hi
  change ¬ localKind (p i) = k i at hi
  rw [ite_eq_right hi] at he
  exact hp he.symm

/-- The common I/X word, with one explicitly designated Y or Z factor. -/
def terminalWord {n : ℕ} (k : Fin n → Fin 3) (j : Fin n) (a : Fin 4) : Label n :=
  Function.update (fun i => if k i = 1 then 1 else 0) j a

theorem terminalWord_Y_ne_Z {n : ℕ} (k : Fin n → Fin 3) (j : Fin n) :
    terminalWord k j 2 ≠ terminalWord k j 3 := by
  intro h
  have he := congrFun h j
  simp [terminalWord] at he

theorem single_YZ_pattern_words {n : ℕ} (k : Fin n → Fin 3) (j : Fin n)
    (hj : k j = 2) (hrest : ∀ i, i ≠ j → k i ≠ 2) (p : Label n)
    (hp : componentPattern p = k) :
    p = terminalWord k j 2 ∨ p = terminalWord k j 3 := by
  have he (i : Fin n) : localKind (p i) = k i := congrFun hp i
  have hpj : p j = 2 ∨ p j = 3 := (localKind_eq_two _).mp ((he j).trans hj)
  have htail (i : Fin n) (hij : i ≠ j) : p i = if k i = 1 then 1 else 0 := by
    have hi := he i
    have hk := hrest i hij
    generalize p i = a at hi ⊢
    generalize k i = b at hi hk ⊢
    fin_cases a <;> fin_cases b <;> simp_all [localKind]
  rcases hpj with hy | hz
  · left
    funext i
    by_cases hi : i = j
    · subst i; simp [terminalWord, hy]
    · simpa [terminalWord, Function.update_of_ne hi] using htail i hi
  · right
    funext i
    by_cases hi : i = j
    · subst i; simp [terminalWord, hz]
    · simpa [terminalWord, Function.update_of_ne hi] using htail i hi

theorem single_YZ_pattern_expansion {n : ℕ} (A : QubitMatrix n)
    (k : Fin n → Fin 3) (j : Fin n) (hk : HasWirePattern A k)
    (hj : k j = 2) (hrest : ∀ i, i ≠ j → k i ≠ 2) :
    A = coefficient A (terminalWord k j 2) • basisMatrix (terminalWord k j 2) +
      coefficient A (terminalWord k j 3) • basisMatrix (terminalWord k j 3) := by
  classical
  have hne := terminalWord_Y_ne_Z k j
  have hs (p : Label n) : coefficient A p • basisMatrix p =
      (if p = terminalWord k j 2 then
        coefficient A (terminalWord k j 2) • basisMatrix (terminalWord k j 2) else 0) +
      (if p = terminalWord k j 3 then
        coefficient A (terminalWord k j 3) • basisMatrix (terminalWord k j 3) else 0) := by
    by_cases hy : p = terminalWord k j 2
    · subst p; simp [hne]
    by_cases hz : p = terminalWord k j 3
    · subst p; simp [hne, Ne.symm hne]
    have hp : coefficient A p = 0 := by
      by_contra hp
      rcases single_YZ_pattern_words k j hj hrest p (hk.coefficient_support p hp) with h | h
      · exact hy h
      · exact hz h
    simp [hy, hz, hp]
  calc
    A = ∑ p : Label n, coefficient A p • basisMatrix p := pauli_complete A
    _ = ∑ p : Label n,
        ((if p = terminalWord k j 2 then
          coefficient A (terminalWord k j 2) • basisMatrix (terminalWord k j 2) else 0) +
        (if p = terminalWord k j 3 then
          coefficient A (terminalWord k j 3) • basisMatrix (terminalWord k j 3) else 0)) :=
      Finset.sum_congr rfl (fun p _ => hs p)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem single_YZ_pattern_real_expansion {n : ℕ} (A : QubitMatrix n)
    (k : Fin n → Fin 3) (j : Fin n) (hk : HasWirePattern A k)
    (hj : k j = 2) (hrest : ∀ i, i ≠ j → k i ≠ 2)
    (hH : A.conjTranspose = A) (hA : A ≠ 0) :
    ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      A = (α : ℂ) • pauli (terminalWord k j 2) +
        (β : ℂ) • pauli (terminalWord k j 3) := by
  let α : ℝ := realCoefficient A (terminalWord k j 2) * (Real.sqrt 2)⁻¹ ^ n
  let β : ℝ := realCoefficient A (terminalWord k j 3) * (Real.sqrt 2)⁻¹ ^ n
  have hα : (α : ℂ) = coefficient A (terminalWord k j 2) * rootTwo⁻¹ ^ n := by
    simp only [α, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
      realCoefficient_cast A hH, rootTwo]
  have hβ : (β : ℂ) = coefficient A (terminalWord k j 3) * rootTwo⁻¹ ^ n := by
    simp only [β, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
      realCoefficient_cast A hH, rootTwo]
  have he : A = (α : ℂ) • pauli (terminalWord k j 2) +
      (β : ℂ) • pauli (terminalWord k j 3) := by
    rw [single_YZ_pattern_expansion A k j hk hj hrest]
    simp only [basisMatrix_eq_scale_pauli, smul_smul, hα, hβ]
  refine ⟨α, β, ?_, he⟩
  by_contra! hz
  apply hA
  simpa [hz.1, hz.2] using he

/-- Fixed-width finite slicing closes at an actual nonzero two-word
matrix: one remaining Y/Z site, with only I/X on all other original wires. -/
theorem finite_slicing_to_two_words {n : ℕ} (A : QubitMatrix n)
    (k : Fin n → Fin 3) (j : Fin n) (hk : HasWirePattern A k)
    (hj : k j = 2) (hH : A.conjTranspose = A) (hA : A ≠ 0) :
    ∃ (B : QubitMatrix n) (q : Fin n → Fin 3) (α β : ℝ),
      Nonempty (WireSliceChain A B) ∧ B ≠ 0 ∧ B.conjTranspose = B ∧
      q j = 2 ∧ (∀ i, i ≠ j → q i ≠ 2) ∧ (α ≠ 0 ∨ β ≠ 0) ∧
      B = (α : ℂ) • pauli (terminalWord q j 2) +
        (β : ℂ) • pauli (terminalWord q j 3) := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i => k i = 2 ∧ i ≠ j)
  have hs : ∀ i ∈ s, k i = 2 := by intro i hi; exact (Finset.mem_filter.mp hi).2.1
  obtain ⟨B, r, hB, hBH, hBk⟩ := eliminate_YZ_sites s A k hk hA hH hs
  have hqj : erasePattern s k j = 2 := by simp [erasePattern, s, hj]
  have hqrest : ∀ i, i ≠ j → erasePattern s k i ≠ 2 := by
    intro i hi
    by_cases hki : k i = 2
    · simp [erasePattern, s, hki, hi]
    · simp [erasePattern, s, hki]
  obtain ⟨α, β, hab, he⟩ := single_YZ_pattern_real_expansion B (erasePattern s k) j
    hBk hqj hqrest hBH hB
  exact ⟨B, erasePattern s k, α, β, r, hB, hBH, hqj, hqrest, hab, he⟩

/-- From the original nonmonomial native library to a finite actual
projection/slicing construction, without a nonzero-support premise. -/
theorem native_X_finite_slicing_two_words (G : GateLibrary)
    (hm : ¬ SatisfiesMonomialCondition G) :
    ∃ (g : Fin G.size) (i : Fin (G.arity g)) (k : Fin (G.arity g) → Fin 3)
      (j : Fin (G.arity g)) (B : QubitMatrix (G.arity g))
      (q : Fin (G.arity g) → Fin 3) (α β : ℝ),
      Nonempty (WireSliceChain
        (projectAllWires k (G.matrix g * siteOperator i pauliX * (G.matrix g).conjTranspose)) B) ∧
      B ≠ 0 ∧ B.conjTranspose = B ∧ q j = 2 ∧
      (∀ l, l ≠ j → q l ≠ 2) ∧ (α ≠ 0 ∨ β ≠ 0) ∧
      B = (α : ℂ) • pauli (terminalWord q j 2) +
        (β : ℂ) • pauli (terminalWord q j 3) := by
  obtain ⟨g, i, k, hA, hH, j, hj⟩ := native_X_has_nonzero_hermitian_YZ_component G hm
  obtain ⟨B, q, α, β, r, hB, hBH, hqj, hqr, hab, he⟩ :=
    finite_slicing_to_two_words _ k j (pauliComponent_hasWirePattern _ k) hj hH hA
  refine ⟨g, i, k, j, B, q, α, β, ?_, hB, hBH, hqj, hqr, hab, he⟩
  simpa only [projectAllWires_eq_pauliComponent] using r

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
