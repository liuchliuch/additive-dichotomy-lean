import AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegreesClassification
import AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegreesModel

/-! Dimension bounds for actual simple representations of the standard
finite group `SU_n(2)`.  The conclusions use CFSG's actual binary exterior
models; the two exceptional digits are not treated as classification
certificates supplied by a caller. -/
namespace AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees

open CFSG.LieType.Universal.Unitary CFSG.LieType.SpecialLinear.ExteriorModel
  CFSG.Quasithin.SmithCurtis

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [Finite F] [CharP F 2]
  {k : Type} [Field k] [CharP k 2] [Algebra F k]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]

/-- Actual equivalence to the specified one-digit exterior model. -/
def IsDigitModel (ρ : Representation k (StandardSU F n) V) (S : Finset (Fin n)) : Prop :=
  ∃ β : V ≃ₗ[k] BModel k (fun _ : Fin 1 => S),
    ∀ (g : StandardSU F n) (v : V),
      β (ρ g v) = suRep (algebraMap F k) n (fun _ : Fin 1 => S) g (β v)

/-- The literal first or last fundamental binary digit. -/
def IsNaturalOrDualDigitModel (hn : 5 ≤ n)
    (ρ : Representation k (StandardSU F n) V) : Prop :=
  IsDigitModel ρ {(⟨1, by omega⟩ : Fin n)} ∨
    IsDigitModel ρ {(⟨n - 1, by omega⟩ : Fin n)}

/-- Nontriviality refers to the actual action, and excludes the trivial
one-dimensional simple representation. -/
def HasNontrivialAction (ρ : Representation k (StandardSU F n) V) : Prop :=
  ∃ (g : StandardSU F n) (v : V), ρ g v ≠ v

theorem digit_nonempty_of_nontrivial
    (ρ : Representation k (StandardSU F n) V) (S : Finset (Fin n))
    (hS : IsDigitModel ρ S) (hnt : HasNontrivialAction ρ) : S ≠ ∅ := by
  rintro rfl
  obtain ⟨β, hβ⟩ := hS
  obtain ⟨g, v, hgv⟩ := hnt
  apply hgv
  apply β.injective
  rw [hβ]
  exact single_empty_digit_action (fun _ : Fin 1 => (∅ : Finset (Fin n))) rfl
    (algebraMap F k) g (β v)

/-- Every nontrivial simple standard `SU_n(2)` module has dimension at
least `n`.  Its model and nonempty digit are obtained internally. -/
theorem simple_finrank_ge_n (hF : Nat.card F = 4) (hn : 5 ≤ n)
    (ρ : Representation k (StandardSU F n) V) (hρ : IsSimpleRep ρ)
    (hnt : HasNontrivialAction ρ) : n ≤ Module.finrank k V := by
  obtain ⟨S, h0, hS⟩ := exists_single_digit_model hF (by omega) ρ hρ
  have hne := digit_nonempty_of_nontrivial ρ S hS hnt
  obtain ⟨β, _⟩ := hS
  have hd := single_digit_finrank_ge_n (k := k) hn (fun _ : Fin 1 => S) h0 hne
  simpa only [← β.finrank_eq] using hd

/-- Below `choose n 2`, a nontrivial simple module has exactly one of
the two fundamental digits. -/
theorem low_dimension_digit_classification (hF : Nat.card F = 4) (hn : 5 ≤ n)
    (ρ : Representation k (StandardSU F n) V) (hρ : IsSimpleRep ρ)
    (hnt : HasNontrivialAction ρ) (hd : Module.finrank k V < n.choose 2) :
    IsNaturalOrDualDigitModel hn ρ := by
  obtain ⟨S, h0, hS⟩ := exists_single_digit_model hF (by omega) ρ hρ
  have hne := digit_nonempty_of_nontrivial ρ S hS hnt
  obtain ⟨β, hβ⟩ := hS
  have hd' : Module.finrank k (BModel k (fun _ : Fin 1 => S)) < n.choose 2 := by
    simpa only [β.finrank_eq] using hd
  rcases single_digit_cases_of_finrank_lt_choose_two (k := k) hn
      (fun _ : Fin 1 => S) h0 hd' with he | he | he
  · exact (hne he).elim
  · left
    simpa only [he] using (show IsDigitModel ρ S from ⟨β, hβ⟩)
  · right
    simpa only [he] using (show IsDigitModel ρ S from ⟨β, hβ⟩)

/-- Every nontrivial simple module outside the two actual fundamental
digit models has degree at least the second binomial coefficient. -/
theorem nonfundamental_finrank_ge_choose_two (hF : Nat.card F = 4) (hn : 5 ≤ n)
    (ρ : Representation k (StandardSU F n) V) (hρ : IsSimpleRep ρ)
    (hnt : HasNontrivialAction ρ) (hnat : ¬ IsNaturalOrDualDigitModel hn ρ) :
    n.choose 2 ≤ Module.finrank k V := by
  by_contra h
  exact hnat (low_dimension_digit_classification hF hn ρ hρ hnt (by omega))

/-- The minimum degree in the usual Mathlib irreducibility vocabulary. -/
theorem irreducible_finrank_ge_n (hF : Nat.card F = 4) (hn : 5 ≤ n)
    (ρ : Representation k (StandardSU F n) V) [Representation.IsIrreducible ρ]
    (hnt : HasNontrivialAction ρ) : n ≤ Module.finrank k V :=
  simple_finrank_ge_n hF hn ρ (isSimpleRep_of_irreducible ρ) hnt

end
end AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees
