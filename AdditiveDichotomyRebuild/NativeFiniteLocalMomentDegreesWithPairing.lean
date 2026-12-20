import AdditiveDichotomyRebuild.NativeDihedralFixedFieldPrimes
import AdditiveDichotomyRebuild.NativeDyadicMomentDegrees
import AdditiveDichotomyRebuild.NativeFiniteLocalMomentWireAlternating

/-! Only the finite local fourth-moment classification is an input here.
Its extraspecial alternative retains the commutator pairing on the original
action, so a later fixed-field argument can bound the actual prime. -/
namespace AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing

open NativeDihedralSocleExtraction NativeDyadicMomentDegrees
open NativeMultiplicityMoments SparseDegreeArithmetic ExactDyadicResonance
open NativeClassTwoOperatorSystemRepresentatives NativeParityOrthogonalGraph

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type} [Group Γ] {d : ℕ}

/-- The necessary fourth-moment degrees, with the actual source pairing
in the prime-power case and the exact Weil and exceptional lists. -/
def LocalDegreeWithPairing (kind : NumericalRepresentationType)
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  (∃ p : ℕ, p.Prime ∧ (kind ≠ .unitary → p = 2) ∧
    ∃ a : ℕ, 1 ≤ a ∧ d = p^a ∧
      ∃ (P : Type) (_ : CommGroup P),
        Nonempty (SectorPairingData (MultiplicityBellForms.representation A) P p)) ∨
  OddBaseWeilDegree kind d ∨ BinaryWeilDegree kind d ∨ d ∈ exceptionalDegrees kind

/-- Necessary degree and pairing outputs of the finite group
classification on arbitrary finite-source unitary matrix actions. -/
structure LocalFourthMomentClassificationAbove (cutoff : ℕ) : Prop where
  unitary : ∀ {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ), cutoff ≤ d →
    BigWireAlternating (sectorImage (matrixUnitHom A)) →
    FiniteMoment.fourthMoment (fun g => (A g).val) = 2 →
    LocalDegreeWithPairing .unitary A
  form : ∀ {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ), cutoff ≤ d →
    BigWireAlternating (sectorImage (matrixUnitHom A)) →
    FiniteMoment.fourthMoment (fun g => (A g).val) = 3 → NormalizedFiniteFormImage A →
    LocalDegreeWithPairing .orthogonal A ∨ LocalDegreeWithPairing .symplectic A

abbrev LocalFourthMomentClassification := LocalFourthMomentClassificationAbove 5

private theorem exceptional_le_max :
    ∀ kind d, d ∈ exceptionalDegrees kind → d ≤ 1333 := by
  intro kind d h
  cases kind <;> simp [exceptionalDegrees] at h <;> omega

private theorem weilTypeRestriction_to_shift {kind : NumericalRepresentationType}
    {a : ℕ} {s : ℤ} (h : WeilTypeRestriction kind a s) : WeilShift s := by
  cases kind with
  | unitary =>
    change s = -((-1 : ℤ)^a) at h
    rcases neg_one_pow_eq_or ℤ a with he | he
    · exact Or.inr (Or.inl (by rw [h,he]))
    · exact Or.inr (Or.inr (Or.inl (by rw [h,he] <;> norm_num)))
  | orthogonal => exact Or.inr (Or.inr (Or.inr h.2))
  | symplectic => exact Or.inl h.2

/-- Bounding the prime of the actual pairing suffices to obtain the
uniform finite candidate numerical alternative. -/
theorem LocalDegreeWithPairing.toNumeric
    {kind : NumericalRepresentationType} {A : Γ →* Matrix.unitaryGroup (Fin d) ℂ}
    {primes : Finset ℕ} (h : LocalDegreeWithPairing kind A)
    (hP : ∀ {P : Type} [CommGroup P] {p : ℕ}, p.Prime →
      SectorPairingData (MultiplicityBellForms.representation A) P p → p ∈ primes) :
    NumericDegreeAlternatives primes 1333 (d:ℝ) := by
  rcases h with ⟨p,hp,_,a,_,hd,P,hComm,⟨D⟩⟩ | hodd | ⟨a,_,s,hs,he⟩ | hfinite
  · let : CommGroup P := hComm
    exact Or.inr (Or.inl ⟨p,hP hp D,a,by exact_mod_cast hd⟩)
  · cases kind with
    | unitary =>
      obtain ⟨a,_,s,hs,he⟩ := hodd
      have h : 2*(d:ℝ) = (3:ℝ)^a+(s:ℝ) := by exact_mod_cast he
      refine Or.inr (Or.inr (Or.inl ⟨a,?_⟩))
      rcases hs with rfl | rfl
      · right
        norm_num at h
        linarith
      · left
        norm_num at h
        linarith
    | orthogonal =>
      obtain ⟨a,_,he⟩ := hodd
      have h : 2*(d:ℝ) = (5:ℝ)^a+1 := by exact_mod_cast he
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a,Or.inr (by linarith)⟩)))
    | symplectic =>
      obtain ⟨a,_,he⟩ := hodd
      have h : 2*(d:ℝ) = (5:ℝ)^a-1 := by exact_mod_cast he
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a,Or.inl (by linarith)⟩)))
  · have h : 3*(d:ℝ) = (2:ℝ)^a+(s:ℝ) := by exact_mod_cast he
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a,s,weilTypeRestriction_to_shift hs,by linarith⟩)))
  · exact Or.inl (by exact_mod_cast exceptional_le_max kind d hfinite)

end
end AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing
