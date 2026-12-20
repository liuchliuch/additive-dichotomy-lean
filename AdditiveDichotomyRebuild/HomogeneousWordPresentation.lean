import AdditiveDichotomyRebuild.PolynomialAnnihilationBridge

/-! Every actual homogeneous monomial has an ordered tensor-word representative. -/
namespace AdditiveDichotomyRebuild.HomogeneousWordPresentation
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

def wordExponent (r : ℕ) (v : Fin r → α) : α →₀ ℕ := ∑ i, Finsupp.single (v i) 1

theorem wordExponent_snoc (r : ℕ) (v : Fin r → α) (j : α) :
    wordExponent (r + 1) (Fin.snoc v j) = wordExponent r v + Finsupp.single j 1 := by
  simp [wordExponent, Fin.sum_univ_castSucc]

theorem wordExponent_degree (r : ℕ) (v : Fin r → α) : (wordExponent r v).degree = r := by
  simp [wordExponent, map_sum]

theorem wordPolynomial_eq_monomial (r : ℕ) (v : Fin r → α) :
    wordPolynomial r v = MvPolynomial.monomial (wordExponent r v) 1 := by
  simp [wordExponent, MvPolynomial.monomial_sum_one, wordPolynomial, MvPolynomial.X]

theorem exists_wordExponent (r : ℕ) (d : α →₀ ℕ) (hd : d.degree = r) :
    ∃ v : Fin r → α, wordExponent r v = d := by
  induction r generalizing d with
  | zero =>
      have he := (Finsupp.degree_eq_zero_iff d).mp hd
      subst d
      exact ⟨Fin.elim0, by simp [wordExponent]⟩
  | succ r ih =>
      have hd0 : d ≠ 0 := by intro he; simp [he] at hd
      have hj : ∃ j, d j ≠ 0 := by
        by_contra h
        push_neg at h
        exact hd0 (by ext j; exact h j)
      obtain ⟨j, hj⟩ := hj
      have hle : Finsupp.single j 1 ≤ d := by
        intro k
        by_cases h : k = j
        · subst k; simpa using (Nat.one_le_iff_ne_zero.mpr hj)
        · simp [Finsupp.single_eq_of_ne h]
      let e := d - Finsupp.single j 1
      have hadd : e + Finsupp.single j 1 = d := tsub_add_cancel_of_le hle
      have hedeg : e.degree = r := by
        have hh := congrArg Finsupp.degree hadd
        simp only [map_add, Finsupp.degree_single, hd] at hh
        omega
      obtain ⟨v, hv⟩ := ih e hedeg
      refine ⟨Fin.snoc v j, ?_⟩
      rw [wordExponent_snoc, hv, hadd]

def chosenWord (r : ℕ) (d : α →₀ ℕ) (hd : d.degree = r) : Fin r → α :=
  (exists_wordExponent r d hd).choose

theorem chosenWord_exponent (r : ℕ) (d : α →₀ ℕ) (hd : d.degree = r) :
    wordExponent r (chosenWord r d hd) = d := (exists_wordExponent r d hd).choose_spec

theorem chosenWord_polynomial (r : ℕ) (d : α →₀ ℕ) (hd : d.degree = r) (c : ℂ) :
    c • wordPolynomial r (chosenWord r d hd) = MvPolynomial.monomial d c := by
  rw [wordPolynomial_eq_monomial, chosenWord_exponent]
  simp [MvPolynomial.smul_monomial]

theorem excitation_add_vacuum_count (r : ℕ) (a₀ : α) (v : Fin r → α) :
    excitationNumber a₀ v + wordExponent r v a₀ = r := by
  unfold excitationNumber wordExponent
  rw [Finsupp.finsetSum_apply, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i : Fin r, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : v i = a₀ <;> simp [h, Finsupp.single_apply, eq_comm]
    _ = _ := by simp

/-- Any finite support family with a common degree and at least two
transverse factors has a common, width-independent ordered-word index. -/
theorem family_word_presentation {ι : Type*} [Fintype ι]
    (R : ℕ) (a₀ : α) (P : ι → MvPolynomial α ℂ)
    (hP : ∀ i, (P i).IsHomogeneous R)
    (hhigh : ∀ i d, d ∈ (P i).support → 2 ≤ R - d a₀) :
    ∃ (S : Finset (α →₀ ℕ)) (v : S → Fin R → α),
      (∀ d, 2 ≤ excitationNumber a₀ (v d)) ∧
      ∀ i, (∑ d : S, (P i).coeff d.val • wordPolynomial R (v d)) = P i := by
  classical
  let S := Finset.univ.biUnion fun i => (P i).support
  have hdeg (d : S) : d.val.degree = R := by
    obtain ⟨i, hi, hd⟩ := Finset.mem_biUnion.mp d.property
    exact (hP i).degree_eq_sum_deg_support hd |>.symm
  let v : S → Fin R → α := fun d => chosenWord R d.val (hdeg d)
  refine ⟨S, v, ?_, ?_⟩
  · intro d
    obtain ⟨i, hi, hd⟩ := Finset.mem_biUnion.mp d.property
    have h := excitation_add_vacuum_count R a₀ (v d)
    have he : wordExponent R (v d) = d.val := chosenWord_exponent R d.val (hdeg d)
    rw [he] at h
    have hh := hhigh i d.val hd
    omega
  · intro i
    calc
      _ = ∑ d : S, MvPolynomial.monomial d.val ((P i).coeff d.val) := by
        apply Finset.sum_congr rfl
        intro d hd
        exact chosenWord_polynomial R d.val (hdeg d) _
      _ = ∑ d ∈ S, MvPolynomial.monomial d ((P i).coeff d) := by
        exact Finset.sum_attach S (fun d => MvPolynomial.monomial d ((P i).coeff d))
      _ = ∑ d ∈ (P i).support, MvPolynomial.monomial d ((P i).coeff d) := by
        symm
        apply Finset.sum_subset
        · intro d hd
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hd⟩
        · intro d hd hnot
          have hz : (P i).coeff d = 0 := by simpa only [MvPolynomial.mem_support_iff, not_not] using hnot
          simp [hz]
      _ = _ := (P i).support_sum_monomial_coeff

end
end AdditiveDichotomyRebuild.HomogeneousWordPresentation
