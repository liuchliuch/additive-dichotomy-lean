import AdditiveDichotomyRebuild.BellCanonicalKernel

/-!
# Entrywise conjugation transports the residual structural exclusions

This avoids postulating residual properties of a newly defined gate library.
A forbidden observable or unary real space for conjugated native matrices
is conjugated back to a forbidden object for the original native matrices.
-/

namespace AdditiveDichotomyRebuild.BellConjugateExclusions

open BellProjectorTangentCore BellPauliVectorization BellPauliExcitation BellPhysicalPauliSpaces
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {α : Type*} [Fintype α]

@[simp] theorem conjugateEntries_twice (A : Mat α) : conjugateEntries (conjugateEntries A) = A := by
  ext y x; simp [conjugateEntries]

@[simp] theorem conjugateEntries_zero : conjugateEntries (0 : Mat α) = 0 := by
  ext y x; simp [conjugateEntries]

@[simp] theorem conjugateEntries_one [DecidableEq α] : conjugateEntries (1 : Mat α) = 1 := by
  ext y x; simp [conjugateEntries, Matrix.one_apply]

theorem conjugateEntries_mul (A B : Mat α) :
    conjugateEntries (A * B) = conjugateEntries A * conjugateEntries B := by
  ext y x; simp [conjugateEntries, Matrix.mul_apply, star_sum]

theorem conjugateEntries_adjoint (A : Mat α) :
    conjugateEntries A.conjTranspose = (conjugateEntries A).conjTranspose := by
  ext y x; rfl

theorem conjugateEntries_trace (A : Mat α) :
    Matrix.trace (conjugateEntries A) = star (Matrix.trace A) := by
  simp [Matrix.trace, Matrix.diag_apply, conjugateEntries, star_sum]

def entryConjugation (α : Type*) : Mat α →ₗ[ℝ] Mat α where
  toFun := conjugateEntries
  map_add' A B := by ext y x; simp [conjugateEntries, Matrix.add_apply]
  map_smul' r A := by ext y x; simp [conjugateEntries, Matrix.smul_apply, Complex.real_smul]

@[simp] theorem entryConjugation_apply (A : Mat α) : entryConjugation α A = conjugateEntries A := rfl

theorem conjugateEntries_injective : Function.Injective (conjugateEntries (ι := α)) := by
  intro A B h
  simpa only [conjugateEntries_twice] using congrArg conjugateEntries h

theorem conjugateEntries_unitary [DecidableEq α] (U : Mat α)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    (conjugateEntries U).conjTranspose * conjugateEntries U = 1 ∧
    conjugateEntries U * (conjugateEntries U).conjTranspose = 1 := by
  constructor
  · simpa only [conjugateEntries_mul, conjugateEntries_adjoint, conjugateEntries_one] using
      congrArg conjugateEntries hl
  · simpa only [conjugateEntries_mul, conjugateEntries_adjoint, conjugateEntries_one] using
      congrArg conjugateEntries hr

theorem physicalSite_conjugate {n : ℕ} (i : Fin n) (Z : OneSitePauliAlgebra.UnaryMatrix) :
    conjugateEntries (physicalSite i Z) = physicalSite i (conjugateEntries Z) := by
  ext y x
  simp [conjugateEntries, physicalSite, star_prod, Matrix.one_apply]

theorem physicalCollective_conjugate (Z : OneSitePauliAlgebra.UnaryMatrix) (n : ℕ) :
    conjugateEntries (physicalCollective Z n) = physicalCollective (conjugateEntries Z) n := by
  change entryConjugation (Bits n) (∑ i, physicalSite i Z) = _
  rw [map_sum]
  simp only [entryConjugation_apply, physicalSite_conjugate, physicalCollective]

theorem physicalSiteSpace_conjugate (L : Submodule ℝ OneSitePauliAlgebra.UnaryMatrix) (n : ℕ) :
    (physicalSiteSpace L n).map (entryConjugation (Bits n)) =
      physicalSiteSpace (L.map (entryConjugation Bit)) n := by
  simp only [physicalSiteSpace, Submodule.map_iSup, ← Submodule.map_comp]
  apply iSup_congr
  intro i
  congr 1
  apply LinearMap.ext
  intro Z
  exact physicalSite_conjugate i Z

theorem conjugation_conjugate {n : ℕ} (U X : QubitMatrix n) :
    conjugateEntries (physicalConjugation (conjugateEntries U) X) =
      physicalConjugation U (conjugateEntries X) := by
  simp only [physicalConjugation, LinearMap.coe_mk, AddHom.coe_mk, conjugation,
    conjugateEntries_mul, conjugateEntries_adjoint, conjugateEntries_twice]

/-- Real unary space invariance is transported to the original native action. -/
theorem physicalSiteSpace_invariant_conjugate {n : ℕ} (U : QubitMatrix n)
    (L : Submodule ℝ OneSitePauliAlgebra.UnaryMatrix)
    (h : (physicalSiteSpace L n).map (physicalConjugation (conjugateEntries U)) =
      physicalSiteSpace L n) :
    (physicalSiteSpace (L.map (entryConjugation Bit)) n).map (physicalConjugation U) =
      physicalSiteSpace (L.map (entryConjugation Bit)) n := by
  rw [← physicalSiteSpace_conjugate, ← Submodule.map_comp]
  have he : (physicalConjugation U).comp (entryConjugation (Bits n)) =
      (entryConjugation (Bits n)).comp (physicalConjugation (conjugateEntries U)) := by
    apply LinearMap.ext; intro X
    exact (conjugation_conjugate U X).symm
  rw [he, Submodule.map_comp, h]

/-- Original collective exclusion suffices for conjugated native matrices. -/
theorem conservation_exclusion_conjugate {J : Type*} (arity : J → ℕ)
    (U : (g : J) → QubitMatrix (arity g))
    (h : ∀ Z : OneSitePauliAlgebra.UnaryMatrix, Matrix.trace Z = 0 →
      (∀ g, U g * physicalCollective Z (arity g) = physicalCollective Z (arity g) * U g) → Z = 0)
    (Z : OneSitePauliAlgebra.UnaryMatrix) (ht : Matrix.trace Z = 0)
    (hc : ∀ g, conjugateEntries (U g) * physicalCollective Z (arity g) =
      physicalCollective Z (arity g) * conjugateEntries (U g)) : Z = 0 := by
  apply conjugateEntries_injective
  rw [conjugateEntries_zero]
  apply h (conjugateEntries Z)
  · rw [conjugateEntries_trace, ht, star_zero]
  · intro g
    simpa only [conjugateEntries_mul, conjugateEntries_twice, physicalCollective_conjugate] using
      congrArg conjugateEntries (hc g)

/-- Original local-adjoint exclusion suffices for conjugated native matrices. -/
theorem rigidity_exclusion_conjugate {J : Type*} (arity : J → ℕ)
    (U : (g : J) → QubitMatrix (arity g))
    (h : ∀ L : Submodule ℝ OneSitePauliAlgebra.UnaryMatrix, L ≠ ⊥ →
      (∀ P ∈ L, P.conjTranspose = P) → (∀ P ∈ L, Matrix.trace P = 0) →
      (∀ g, (physicalSiteSpace L (arity g)).map (physicalConjugation (U g)) =
        physicalSiteSpace L (arity g)) → False)
    (L : Submodule ℝ OneSitePauliAlgebra.UnaryMatrix) (hL : L ≠ ⊥)
    (hH : ∀ P ∈ L, P.conjTranspose = P) (ht : ∀ P ∈ L, Matrix.trace P = 0)
    (hn : ∀ g, (physicalSiteSpace L (arity g)).map (physicalConjugation (conjugateEntries (U g))) =
      physicalSiteSpace L (arity g)) : False := by
  apply h (L.map (entryConjugation Bit))
  · intro hz
    apply hL
    apply (Submodule.eq_bot_iff L).mpr
    intro P hP
    have hm : conjugateEntries P ∈ L.map (entryConjugation Bit) :=
      Submodule.mem_map.mpr ⟨P, hP, rfl⟩
    rw [hz, Submodule.mem_bot] at hm
    apply conjugateEntries_injective
    simpa only [conjugateEntries_zero] using hm
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.mp hP
    change (conjugateEntries Q).conjTranspose = conjugateEntries Q
    rw [← conjugateEntries_adjoint, hH Q hQ]
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.mp hP
    change Matrix.trace (conjugateEntries Q) = 0
    rw [conjugateEntries_trace, ht Q hQ, star_zero]
  · intro g
    exact physicalSiteSpace_invariant_conjugate (U g) L (hn g)

end

end AdditiveDichotomyRebuild.BellConjugateExclusions
