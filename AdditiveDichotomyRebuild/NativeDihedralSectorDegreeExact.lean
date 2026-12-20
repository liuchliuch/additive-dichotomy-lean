import AdditiveDichotomyRebuild.NativeDihedralSuzukiSporadic

/-! Exact integer degrees of the literal dihedral sector images. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeUnaryBootstrapAssembly NativeBulkMultiplicityRigidity FiniteTowerPreparation
open FiniteCharacterMultiplicity Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)

theorem preparedDihedralLocal_exact_degree
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {n : ℕ} (hn : 0 < n) (hEven : Even n) (i : Fin 3) {d : ℕ}
    (A : widthGroup (preparedLibrary G) n →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralLocalAction G hf hm e n i)
      (MultiplicityBellForms.representation A)) :
    3*(d:ℤ) = (2:ℤ)^n-1 ∨ 3*(d:ℤ) = (2:ℤ)^(n-1)+1 := by
  let G' := preparedLibrary G
  let hf' := preparedFinite G hf
  let hm' := preparedNonmonomial G hm
  let he' := preparedLibrary_hasExactUnaryCharacters G
  let τ := nativeDihedralGaugeType G' hf' hm' he' e i
  have hDim : Module.finrank ℂ (multiplicitySpace τ n) = d := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using E.toLinearEquiv.finrank_eq
  have hdim := nativeDihedralMultiplicityDegree_real G' hf' hm' he' e hn hEven i
  change (Module.finrank ℂ (multiplicitySpace τ n) : ℝ) = _ at hdim
  rw [hDim] at hdim
  cases hi : decide (i = 2)
  · right
    simp only [hi, dihedralDegree, Bool.false_eq_true, ite_false] at hdim
    have hp : (2:ℝ)^n = 2 * (2:ℝ)^(n-1) := by
      conv_lhs => rw [show n = n-1+1 by omega,pow_succ,mul_comm]
    have he : 3*(d:ℝ) = (2:ℝ)^(n-1)+1 := by linarith
    exact_mod_cast he
  · left
    simp only [hi, dihedralDegree, ite_true] at hdim
    have he : 3*(d:ℝ) = (2:ℝ)^n-1 := by linarith
    exact_mod_cast he

theorem preparedDihedralPaired_exact_degree
    (e : UnarySymmetryGroups.K (preparedLibrary G) ≃* D3Perm)
    {k : ℕ} (hk : 0 < k) (i : Fin 3) {d : ℕ}
    (A : widthGroup (preparedLibrary G) (k+k) →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv (preparedDihedralPairedAction G hf hm e k i)
      (MultiplicityBellForms.representation A)) :
    3*(d:ℤ) = (2:ℤ)^(k+k)-1 ∨ 3*(d:ℤ) = (2:ℤ)^(k+k-1)+1 := by
  let τ := nativeDihedralGaugeType (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) e i
  let T := pairedMultiplicityEquiv (preparedLibrary G) (preparedFinite G hf)
    (preparedNonmonomial G hm) (preparedLibrary_hasExactUnaryCharacters G) τ k
  exact preparedDihedralLocal_exact_degree G hf hm e (by omega) ⟨k,rfl⟩ i A (T.symm.trans E)

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
