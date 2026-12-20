import AdditiveDichotomyRebuild.FiniteMoment

/-!
# Finite fourth moments and the tensor-square commutant

For a unitary matrix representation of a finite group, the fourth
character moment equals the dimension of the tensor-square commutant.
The representation may have a kernel, and the matrix index type may
be empty.

The commutant is the invariant subspace for conjugation on endomorphisms
of the tensor square. The Reynolds average projects onto that subspace.
Computing its trace by the conjugation character gives the moment
identity directly, without a choice of commutant basis.
-/

open scoped BigOperators TensorProduct

namespace AdditiveDichotomyRebuild
namespace FiniteMomentCommutant

noncomputable section

section Reynolds

variable {G V : Type*} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V]

/-- The literal average of the given representation's linear operators. -/
def reynolds (ρ : Representation ℂ G V) : Module.End ℂ V :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g

/-- The normalizing scalar is nonzero because a group contains its identity. -/
theorem group_card_complex_ne_zero : (Fintype.card G : ℂ) ≠ 0 := by
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)

/-- Identify the explicit finite sum with Mathlib's group-algebra average.
The `Invertible` instance is constructed from the group cardinality, rather
than being an extra assumption in the public moment theorem. -/
theorem reynolds_eq_averageMap (ρ : Representation ℂ G V)
    [Invertible (Fintype.card G : ℂ)] :
    reynolds ρ = ρ.averageMap := by
  simp [reynolds, Representation.averageMap, GroupAlgebra.average,
    map_smul, map_sum]

/-- The actual Reynolds operator is a projection onto the actual invariants. -/
theorem reynolds_isProj (ρ : Representation ℂ G V) :
    LinearMap.IsProj ρ.invariants (reynolds ρ) := by
  let : Invertible (Fintype.card G : ℂ) :=
    invertibleOfNonzero (group_card_complex_ne_zero (G := G))
  rw [reynolds_eq_averageMap]
  exact ρ.isProj_averageMap

theorem reynolds_idempotent (ρ : Representation ℂ G V) :
    IsIdempotentElem (reynolds ρ) :=
  (reynolds_isProj ρ).isIdempotentElem

theorem reynolds_range (ρ : Representation ℂ G V) :
    (reynolds ρ).range = ρ.invariants :=
  (reynolds_isProj ρ).range

theorem mem_invariants_iff_reynolds_eq (ρ : Representation ℂ G V) (v : V) :
    v ∈ ρ.invariants ↔ reynolds ρ v = v :=
  (reynolds_isProj ρ).mem_iff_map_id

variable [FiniteDimensional ℂ V]

/-- A projection's trace is the dimension of its range. This applies equally
to the zero-dimensional space. -/
theorem trace_reynolds (ρ : Representation ℂ G V) :
    LinearMap.trace ℂ V (reynolds ρ) =
      (Module.finrank ℂ ρ.invariants : ℂ) :=
  (reynolds_isProj ρ).trace

/-- Character averaging computes the dimension of the actual fixed space.
This is derived from the literal Reynolds sum and the projection theorem. -/
theorem mean_character_eq_finrank (ρ : Representation ℂ G V) :
    (Fintype.card G : ℂ)⁻¹ * (∑ g, ρ.character g) =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
  calc
    (Fintype.card G : ℂ)⁻¹ * (∑ g, ρ.character g) =
        LinearMap.trace ℂ V (reynolds ρ) := by
      simp [reynolds, Representation.character, map_smul, map_sum, smul_eq_mul]
    _ = (Module.finrank ℂ ρ.invariants : ℂ) := trace_reynolds ρ

end Reynolds

section ActualCommutants

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Conjugation on endomorphisms: `T ↦ ρ(g) ∘ T ∘ ρ(g⁻¹)`. -/
def conjugation (ρ : Representation ℂ G V) :
    Representation ℂ G (Module.End ℂ V) :=
  ρ.linHom ρ

theorem conjugation_apply (ρ : Representation ℂ G V) (g : G)
    (T : Module.End ℂ V) :
    conjugation ρ g T = (ρ g).comp (T.comp (ρ g⁻¹)) := rfl

/-- The commutant is defined from the actual conjugation action. -/
def commutant (ρ : Representation ℂ G V) : Submodule ℂ (Module.End ℂ V) :=
  (conjugation ρ).invariants

/-- Verify that the fixed-space definition is precisely the ordinary
commutation condition, rather than a chosen subspace with an asserted name. -/
theorem mem_commutant_iff (ρ : Representation ℂ G V) (T : Module.End ℂ V) :
    T ∈ commutant ρ ↔ ∀ g, T.comp (ρ g) = (ρ g).comp T := by
  change (∀ g, (ρ g).comp (T.comp (ρ g⁻¹)) = T) ↔ _
  rw [Representation.mem_linHom_invariants_iff_isIntertwining]
  constructor
  · intro h g
    ext v
    exact h.isIntertwining g v
  · intro h
    constructor
    intro g v
    exact congrArg (fun f : Module.End ℂ V => f v) (h g)

end ActualCommutants

section MatrixRepresentation

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- Underlying matrices of the specified group representation. -/
def matrixValue (ρ : G →* (Matrix ι ι ℂ)ˣ) (g : G) : Matrix ι ι ℂ :=
  ↑(ρ g)

@[simp] theorem matrixValue_one (ρ : G →* (Matrix ι ι ℂ)ˣ) :
    matrixValue ρ 1 = 1 := by
  simp [matrixValue]

@[simp] theorem matrixValue_mul (ρ : G →* (Matrix ι ι ℂ)ˣ) (g h : G) :
    matrixValue ρ (g * h) = matrixValue ρ g * matrixValue ρ h := by
  simp [matrixValue, map_mul]

theorem matrixValue_mul_inv (ρ : G →* (Matrix ι ι ℂ)ˣ) (g : G) :
    matrixValue ρ g * matrixValue ρ g⁻¹ = 1 := by
  rw [← matrixValue_mul, mul_inv_cancel, matrixValue_one]

/-- An explicit unitary condition on the supplied matrix representation.
It does not contain a character identity, a moment value, or a dimension. -/
def IsUnitary (ρ : G →* (Matrix ι ι ℂ)ˣ) : Prop :=
  ∀ g, (matrixValue ρ g).conjTranspose * matrixValue ρ g = 1

/-- Because the matrices are units, the left-unitary equation identifies
their group inverse with their adjoint. -/
theorem matrixValue_inv_eq_conjTranspose (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (hρ : IsUnitary ρ) (g : G) :
    matrixValue ρ g⁻¹ = (matrixValue ρ g).conjTranspose := by
  calc
    matrixValue ρ g⁻¹ = 1 * matrixValue ρ g⁻¹ := (one_mul _).symm
    _ = ((matrixValue ρ g).conjTranspose * matrixValue ρ g) *
        matrixValue ρ g⁻¹ := by rw [hρ g]
    _ = (matrixValue ρ g).conjTranspose *
        (matrixValue ρ g * matrixValue ρ g⁻¹) := mul_assoc _ _ _
    _ = (matrixValue ρ g).conjTranspose := by
      rw [matrixValue_mul_inv, mul_one]

/-- The matrix homomorphism acts on the actual coordinate vector space. -/
def matrixRepresentation (ρ : G →* (Matrix ι ι ℂ)ˣ) :
    Representation ℂ G (ι → ℂ) where
  toFun g := Matrix.toLin' (matrixValue ρ g)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by
    change Matrix.toLin' (matrixValue ρ (g * h)) =
      (Matrix.toLin' (matrixValue ρ g)).comp (Matrix.toLin' (matrixValue ρ h))
    rw [matrixValue_mul, Matrix.toLin'_mul]

theorem matrixRepresentation_character (ρ : G →* (Matrix ι ι ℂ)ˣ) (g : G) :
    (matrixRepresentation ρ).character g = Matrix.trace (matrixValue ρ g) :=
  Matrix.trace_toLin'_eq _

theorem matrixRepresentation_character_inv (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (hρ : IsUnitary ρ) (g : G) :
    (matrixRepresentation ρ).character g⁻¹ =
      star ((matrixRepresentation ρ).character g) := by
  rw [matrixRepresentation_character, matrixRepresentation_character,
    matrixValue_inv_eq_conjTranspose ρ hρ g, Matrix.trace_conjTranspose]

/-- The actual tensor-square vector space. No selected basis of its
commutant is involved. -/
abbrev TensorSquare (ι : Type*) := TensorProduct ℂ (ι → ℂ) (ι → ℂ)

/-- The tensor-square action is `ρ(g) ⊗ ρ(g)` on `V ⊗ V`. -/
def tensorSquareRepresentation (ρ : G →* (Matrix ι ι ℂ)ˣ) :
    Representation ℂ G (TensorSquare ι) :=
  (matrixRepresentation ρ).tprod (matrixRepresentation ρ)

theorem tensorSquareRepresentation_apply_tmul
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (g : G) (v w : ι → ℂ) :
    tensorSquareRepresentation ρ g (v ⊗ₜ[ℂ] w) =
      (matrixRepresentation ρ g v) ⊗ₜ[ℂ] (matrixRepresentation ρ g w) := by
  simp [tensorSquareRepresentation, Representation.tprod_apply]

/-- The actual `End_G(V ⊗ V)` as a subspace of all endomorphisms. -/
def tensorSquareCommutant (ρ : G →* (Matrix ι ι ℂ)ˣ) :
    Submodule ℂ (Module.End ℂ (TensorSquare ι)) :=
  commutant (tensorSquareRepresentation ρ)

theorem mem_tensorSquareCommutant_iff (ρ : G →* (Matrix ι ι ℂ)ˣ)
    (T : Module.End ℂ (TensorSquare ι)) :
    T ∈ tensorSquareCommutant ρ ↔
      ∀ g, T.comp (tensorSquareRepresentation ρ g) =
        (tensorSquareRepresentation ρ g).comp T :=
  mem_commutant_iff (tensorSquareRepresentation ρ) T

theorem tensorSquare_character (ρ : G →* (Matrix ι ι ℂ)ˣ) (g : G) :
    (tensorSquareRepresentation ρ).character g =
      (matrixRepresentation ρ).character g * (matrixRepresentation ρ).character g := by
  simpa only [tensorSquareRepresentation, Pi.mul_apply] using
    congrFun (Representation.char_tensor (matrixRepresentation ρ)
      (matrixRepresentation ρ)) g

/-- The scalar calculation turning the character product into the literal
fourth power of the complex absolute value. -/
theorem star_square_mul_square (z : ℂ) :
    (star z * star z) * (z * z) = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
  have hz : star z * z = (‖z‖ : ℂ) ^ 2 := Complex.conj_mul' z
  calc
    (star z * star z) * (z * z) = (star z * z) ^ 2 := by ring
    _ = ((‖z‖ : ℂ) ^ 2) ^ 2 := by rw [hz]
    _ = ((‖z‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring

/-- The trace of actual conjugation on `End(V ⊗ V)` is `|Tr ρ(g)|⁴`.
This is a conclusion derived from the unitary matrix equation. -/
theorem tensorSquare_conjugation_character
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ) (g : G) :
    Representation.character (V := Module.End ℂ (TensorSquare ι))
      (conjugation (tensorSquareRepresentation ρ)) g =
      ((‖Matrix.trace (matrixValue ρ g)‖ ^ 4 : ℝ) : ℂ) := by
  rw [conjugation, Representation.char_linHom]
  simp only [tensorSquare_character, matrixRepresentation_character_inv ρ hρ g]
  rw [star_square_mul_square, matrixRepresentation_character]

end MatrixRepresentation

section MomentIdentity

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Complex-valued intermediate equality, with the exact uniform finite
average used by `FiniteMoment.fourthMoment`. -/
theorem fourthMoment_complex_eq_finrank
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ) :
    (FiniteMoment.fourthMoment (matrixValue ρ) : ℂ) =
      (Module.finrank ℂ (tensorSquareCommutant ρ) : ℂ) := by
  have hmean := mean_character_eq_finrank
    (conjugation (tensorSquareRepresentation ρ))
  simp only [tensorSquare_conjugation_character ρ hρ] at hmean
  calc
    (FiniteMoment.fourthMoment (matrixValue ρ) : ℂ) =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ g, ((‖Matrix.trace (matrixValue ρ g)‖ ^ 4 : ℝ) : ℂ) := by
      unfold FiniteMoment.fourthMoment FiniteMoment.finiteMean
        FiniteMoment.traceFourthWeight
      push_cast
      rw [div_eq_mul_inv, mul_comm]
    _ = (Module.finrank ℂ (tensorSquareCommutant ρ) : ℂ) := hmean

/-- The finite unitary trace/commutant identity in the source:
`|G|⁻¹ ∑ g, |Tr ρ(g)|⁴ = dimℂ End_G(V ⊗ V)`.

This theorem assumes only a genuine finite-group matrix representation and
its pointwise unitary equation. It assumes no moment/commutant equality,
no preselected commutant basis, and no classification result. -/
theorem fourthMoment_eq_finrank_tensorSquareCommutant
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ) :
    FiniteMoment.fourthMoment (matrixValue ρ) =
      (Module.finrank ℂ (tensorSquareCommutant ρ) : ℝ) := by
  exact_mod_cast fourthMoment_complex_eq_finrank ρ hρ

/-- The same result with its finite sum displayed, for direct comparison with
`eq:fourth-moment-definition`. -/
theorem sum_trace_fourth_div_card_eq_finrank
    (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ) :
    (∑ g, ‖Matrix.trace (matrixValue ρ g)‖ ^ 4) / (Fintype.card G : ℝ) =
      (Module.finrank ℂ (tensorSquareCommutant ρ) : ℝ) :=
  fourthMoment_eq_finrank_tensorSquareCommutant ρ hρ

/-- Fourth moments of finite unitary representations are nonnegative
integers, because the computed number is an actual complex dimension. -/
theorem fourthMoment_is_nat (ρ : G →* (Matrix ι ι ℂ)ˣ) (hρ : IsUnitary ρ) :
    ∃ m : ℕ, FiniteMoment.fourthMoment (matrixValue ρ) = (m : ℝ) :=
  ⟨Module.finrank ℂ (tensorSquareCommutant ρ),
    fourthMoment_eq_finrank_tensorSquareCommutant ρ hρ⟩

end MomentIdentity

end

end FiniteMomentCommutant
end AdditiveDichotomyRebuild
