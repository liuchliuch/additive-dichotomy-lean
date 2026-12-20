import AdditiveDichotomyRebuild.DesignCommutantGenerators

/-!
# Coordinate imprimitivity obstructs fourth moment two

Suppose a finite unitary action permutes the coordinate blocks of a specified
partition. Two coordinates in distinct blocks witness nontriviality, and the
block sizes may differ.

The projector onto pairs of coordinates in the same block commutes with the
tensor-square action and lies outside the span of the identity and the flip.
This excludes the value two for `FiniteMoment.fourthMoment`.
-/

open scoped BigOperators Matrix

namespace AdditiveDichotomyRebuild.ImprimitiveMomentObstruction

open DesignCommutantGenerators FiniteMomentCommutant

noncomputable section

variable {ι B : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq B]

/-- On V ⊗ V, retain the pairs whose two coordinates belong to the same
block. This is an actual diagonal projection, not an abstract extra element
postulated to belong to the commutant. -/
def sameBlockProjector (block : ι → B) : PairMatrix ι :=
  Matrix.diagonal (fun p => if block p.1 = block p.2 then 1 else 0)

@[simp] theorem sameBlockProjector_apply (block : ι → B) (p q : ι × ι) :
    sameBlockProjector block p q =
      if p = q then (if block p.1 = block p.2 then 1 else 0) else 0 := by
  simp [sameBlockProjector, Matrix.diagonal]

/-- Multiplication is restricted to the same-block output pairs. -/
theorem sameBlockProjector_mul (block : ι → B) (A : PairMatrix ι)
    (p q : ι × ι) :
    (sameBlockProjector block * A) p q =
      (if block p.1 = block p.2 then 1 else 0) * A p q := by
  simp [sameBlockProjector, Matrix.diagonal_mul]

/-- Multiplication is restricted to the same-block input pairs. -/
theorem mul_sameBlockProjector (block : ι → B) (A : PairMatrix ι)
    (p q : ι × ι) :
    (A * sameBlockProjector block) p q =
      A p q * (if block q.1 = block q.2 then 1 else 0) := by
  simp [sameBlockProjector, Matrix.mul_diagonal]

/-- The actual sparse-support condition for a matrix permuting the blocks. -/
def PermutesCoordinateBlocks (block : ι → B) (σ : Equiv.Perm B)
    (U : Matrix ι ι ℂ) : Prop :=
  ∀ i j, U i j ≠ 0 → block i = σ (block j)

/-- Nonzero tensor entries preserve equality of the two block labels. -/
theorem sameBlock_iff_of_nonzero_entries (block : ι → B) (σ : Equiv.Perm B)
    (U : Matrix ι ι ℂ) (hU : PermutesCoordinateBlocks block σ U)
    (p q : ι × ι) (h₁ : U p.1 q.1 ≠ 0) (h₂ : U p.2 q.2 ≠ 0) :
    block p.1 = block p.2 ↔ block q.1 = block q.2 := by
  rw [hU p.1 q.1 h₁, hU p.2 q.2 h₂]
  exact σ.injective.eq_iff

/-- Direct entrywise proof of the new commutant element. No representation
law, irreducibility, or classification is needed for this calculation. -/
theorem sameBlockProjector_commutes (block : ι → B) (σ : Equiv.Perm B)
    (U : Matrix ι ι ℂ) (hU : PermutesCoordinateBlocks block σ U) :
    sameBlockProjector block * tensorSquareMatrix U =
      tensorSquareMatrix U * sameBlockProjector block := by
  ext p q
  rw [sameBlockProjector_mul, mul_sameBlockProjector]
  change (if block p.1 = block p.2 then (1 : ℂ) else 0) *
      (U p.1 q.1 * U p.2 q.2) =
    (U p.1 q.1 * U p.2 q.2) *
      (if block q.1 = block q.2 then (1 : ℂ) else 0)
  by_cases h₁ : U p.1 q.1 = 0
  · simp [h₁]
  by_cases h₂ : U p.2 q.2 = 0
  · simp [h₂]
  have he := sameBlock_iff_of_nonzero_entries block σ U hU p q h₁ h₂
  by_cases hp : block p.1 = block p.2
  · simp [hp, he.mp hp]
  · have hq : block q.1 ≠ block q.2 := fun h => hp (he.mpr h)
    simp [hp, hq]

/-- Read three entries to rule out any identity/flip expression. Two occupied
blocks suffice, even when both are one-dimensional. -/
theorem sameBlockProjector_ne_identity_flip (block : ι → B)
    (a b : ι) (hab : block a ≠ block b) (x y : ℂ) :
    sameBlockProjector block ≠ x • (1 : PairMatrix ι) + y • flipMatrix := by
  intro h
  have hne : a ≠ b := fun hh => hab (congrArg block hh)
  have hx := congrArg (fun M : PairMatrix ι => M (a, b) (a, b)) h
  have hy := congrArg (fun M : PairMatrix ι => M (a, b) (b, a)) h
  have hx0 : x = 0 := by
    simpa [Matrix.one_apply, flipMatrix, Prod.ext_iff, hne, hne.symm,
      hab, hab.symm] using hx.symm
  have hy0 : y = 0 := by
    simpa [Matrix.one_apply, flipMatrix, Prod.ext_iff, hne, hne.symm,
      hab, hab.symm] using hy.symm
  have haa := congrArg (fun M : PairMatrix ι => M (a, a) (a, a)) h
  simpa [hx0, hy0] using haa

/-- An elementary span-elimination lemma, proved rather than assumed. -/
theorem exists_coefficients_of_mem_unitarySpan (T : PairMatrix ι)
    (hT : T ∈ unitarySpan) :
    ∃ x y : ℂ, T = x • (1 : PairMatrix ι) + y • flipMatrix := by
  change T ∈ Submodule.span ℂ (Set.range unitaryGenerators) at hT
  induction hT using Submodule.span_induction with
  | mem T hT =>
      obtain ⟨i, rfl⟩ := hT
      fin_cases i
      · exact ⟨1, 0, by simp [unitaryGenerators]⟩
      · exact ⟨0, 1, by simp [unitaryGenerators]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add T S hT hS ihT ihS =>
      obtain ⟨x, y, rfl⟩ := ihT
      obtain ⟨u, v, rfl⟩ := ihS
      exact ⟨x + u, y + v, by simp [add_smul]; abel⟩
  | smul c T hT ih =>
      obtain ⟨x, y, rfl⟩ := ih
      exact ⟨c * x, c * y, by simp [smul_add, smul_smul]⟩

/-- Literal finite fourth moment two forbids a nontrivial coordinate block
system. This uses the existing genuine moment-to-commutant theorem; there is
no supplied commutant-dimension or classification hypothesis. -/
theorem fourthMoment_ne_two_of_coordinate_imprimitive
    {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ)
    (block : ι → B) (σ : G → Equiv.Perm B)
    (hblock : ∀ g, PermutesCoordinateBlocks block (σ g) (matrixValue ρ g))
    (a b : ι) (hab : block a ≠ block b)
    (hd : 2 ≤ Fintype.card ι) :
    FiniteMoment.fourthMoment (matrixValue ρ) ≠ 2 := by
  intro hm
  have hP : sameBlockProjector block ∈ pairCommutant (matrixValue ρ) := by
    intro g
    exact sameBlockProjector_commutes block (σ g) _ (hblock g)
  rw [pairCommutant_eq_unitarySpan_of_moment_two ρ hρ hd hm] at hP
  obtain ⟨x, y, hxy⟩ := exists_coefficients_of_mem_unitarySpan _ hP
  exact sameBlockProjector_ne_identity_flip block a b hab x y hxy

end

end AdditiveDichotomyRebuild.ImprimitiveMomentObstruction
