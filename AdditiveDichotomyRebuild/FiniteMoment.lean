import Mathlib

/-!
# Fourth moments of finite matrix families

The fourth moment is the finite average of `‖Matrix.trace (ρ g)‖ ^ 4`.
It is invariant under pointwise phase changes and reindexing. A
surjective homomorphism of finite groups preserves the average on
pullback because its fibers have equal size.

The scope here is finite averaging and the definitions of form
preservation used in the moment calculations.
-/

open scoped BigOperators

namespace AdditiveDichotomyRebuild
namespace FiniteMoment

noncomputable section

section FiniteAverages

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The literal uniform finite average. For an empty type the value is zero,
using the usual field convention `0 / 0 = 0`. Finite groups are nonempty. -/
def finiteMean (f : A → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card A : ℝ)

theorem finiteMean_congr {f g : A → ℝ} (h : ∀ a, f a = g a) :
    finiteMean f = finiteMean g := by
  unfold finiteMean
  congr 1
  exact Finset.sum_congr rfl (fun a _ => h a)

theorem finiteMean_nonneg (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ finiteMean f := by
  unfold finiteMean
  exact div_nonneg (Finset.sum_nonneg (fun a _ => hf a)) (Nat.cast_nonneg _)

/-- Reindexing is proved by an actual bijection of the summation indices. -/
theorem finiteMean_reindex (e : A ≃ B) (f : B → ℝ) :
    finiteMean (fun a => f (e a)) = finiteMean f := by
  classical
  have hs : (∑ a, f (e a)) = ∑ b, f b := by
    apply Finset.sum_bij (fun a _ => e a)
    · intro a _
      exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h
      exact e.injective h
    · intro b _
      exact ⟨e.symm b, Finset.mem_univ _, e.apply_symm_apply b⟩
    · intro a _
      rfl
  unfold finiteMean
  rw [hs, Fintype.card_congr e]

/-- Uniform repetition by a nonempty finite factor leaves the mean unchanged.
No nonemptiness assumption on the first factor is needed. -/
theorem finiteMean_prod_left [Nonempty B] (f : A → ℝ) :
    finiteMean (fun x : A × B => f x.1) = finiteMean f := by
  classical
  have hb : (Fintype.card B : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card B ≠ 0)
  unfold finiteMean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    ((Fintype.card B : ℝ) * ∑ a, f a) *
        ((Fintype.card B : ℝ)⁻¹ * (Fintype.card A : ℝ)⁻¹) =
        ((∑ a, f a) * (Fintype.card A : ℝ)⁻¹) *
          ((Fintype.card B : ℝ) * (Fintype.card B : ℝ)⁻¹) := by ring
    _ = (∑ a, f a) * (Fintype.card A : ℝ)⁻¹ := by simp [hb]

end FiniteAverages

section MatrixMoments

variable {I J n : Type*} [Fintype I] [Fintype J] [Fintype n]

/-- The literal fourth power of the absolute value of a complex matrix trace. -/
def traceFourthWeight (M : Matrix n n ℂ) : ℝ :=
  ‖Matrix.trace M‖ ^ 4

/-- The left-hand side of `eq:fourth-moment-definition`, for an actual finite
family of complex matrices. Unitarity and the representation law are not
needed for the elementary identities below. -/
def fourthMoment (ρ : I → Matrix n n ℂ) : ℝ :=
  finiteMean (fun g => traceFourthWeight (ρ g))

theorem fourthMoment_eq_sum (ρ : I → Matrix n n ℂ) :
    fourthMoment ρ =
      (∑ g, ‖Matrix.trace (ρ g)‖ ^ 4) / (Fintype.card I : ℝ) := rfl

theorem traceFourthWeight_nonneg (M : Matrix n n ℂ) :
    0 ≤ traceFourthWeight M := by
  exact pow_nonneg (norm_nonneg _) _

theorem fourthMoment_nonneg (ρ : I → Matrix n n ℂ) :
    0 ≤ fourthMoment ρ := by
  exact finiteMean_nonneg _ (fun g => traceFourthWeight_nonneg (ρ g))

/-- A direct diagonal-sum proof; `•` is ordinary complex scalar
multiplication of every matrix entry. -/
theorem trace_scalar_mul (c : ℂ) (M : Matrix n n ℂ) :
    Matrix.trace (c • M) = c * Matrix.trace M := by
  change (∑ i, c * M i i) = c * (∑ i, M i i)
  rw [Finset.mul_sum]

theorem norm_trace_phase (c : ℂ) (hc : ‖c‖ = 1) (M : Matrix n n ℂ) :
    ‖Matrix.trace (c • M)‖ = ‖Matrix.trace M‖ := by
  rw [trace_scalar_mul, norm_mul, hc, one_mul]

theorem traceFourthWeight_phase (c : ℂ) (hc : ‖c‖ = 1)
    (M : Matrix n n ℂ) :
    traceFourthWeight (c • M) = traceFourthWeight M := by
  unfold traceFourthWeight
  rw [norm_trace_phase c hc M]

/-- The phases may vary independently with the index. Neither a character law
nor a representation law is silently assumed. -/
theorem fourthMoment_phase (ρ : I → Matrix n n ℂ) (c : I → ℂ)
    (hc : ∀ g, ‖c g‖ = 1) :
    fourthMoment (fun g => c g • ρ g) = fourthMoment ρ := by
  apply finiteMean_congr
  intro g
  exact traceFourthWeight_phase (c g) (hc g) (ρ g)

theorem fourthMoment_reindex (e : I ≃ J) (ρ : J → Matrix n n ℂ) :
    fourthMoment (fun g => ρ (e g)) = fourthMoment ρ := by
  exact finiteMean_reindex e (fun g => traceFourthWeight (ρ g))

end MatrixMoments

section GroupFibers

variable {G H : Type*} [Group G] [Group H]

/-- A preimage chosen from the given surjectivity proof. This is only a set
section and is not asserted to be a homomorphism. -/
def chosenLift (π : G →* H) (hπ : Function.Surjective π) (h : H) : G :=
  Classical.choose (hπ h)

@[simp] theorem map_chosenLift (π : G →* H) (hπ : Function.Surjective π)
    (h : H) : π (chosenLift π hπ h) = h :=
  Classical.choose_spec (hπ h)

/-- Translation by the inverse of a chosen lift identifies every fiber with
the kernel, with explicit forward and inverse functions. -/
def fiberEquivKernel (π : G →* H) (hπ : Function.Surjective π) (h : H) :
    {g : G // π g = h} ≃ {g : G // π g = 1} where
  toFun x := ⟨(chosenLift π hπ h)⁻¹ * (x : G), by
    simp [map_mul, map_inv, x.property]⟩
  invFun x := ⟨chosenLift π hπ h * (x : G), by
    simp [map_mul, x.property]⟩
  left_inv x := by
    apply Subtype.ext
    change chosenLift π hπ h * ((chosenLift π hπ h)⁻¹ * (x : G)) = (x : G)
    simp
  right_inv x := by
    apply Subtype.ext
    change (chosenLift π hπ h)⁻¹ * (chosenLift π hπ h * (x : G)) = (x : G)
    simp

/-- In particular, all fibers have the kernel's cardinality. `Nat.card`
avoids putting a choice of decidable equality into this statement. -/
theorem card_fiber_eq_card_kernel (π : G →* H)
    (hπ : Function.Surjective π) (h : H) :
    Nat.card {g : G // π g = h} = Nat.card {g : G // π g = 1} := by
  exact Nat.card_congr (fiberEquivKernel π hπ h)

/-- A concrete set equivalence `G ≃ H × ker π`. No claim of a direct-product
group decomposition is made. Its first coordinate is exactly `π`. -/
def kernelProductEquiv (π : G →* H) (hπ : Function.Surjective π) :
    G ≃ H × {g : G // π g = 1} where
  toFun g := (π g, ⟨(chosenLift π hπ (π g))⁻¹ * g, by
    simp [map_mul, map_inv]⟩)
  invFun x := chosenLift π hπ x.1 * (x.2 : G)
  left_inv g := by
    change chosenLift π hπ (π g) * ((chosenLift π hπ (π g))⁻¹ * g) = g
    simp
  right_inv x := by
    rcases x with ⟨h, k⟩
    have hx : π (chosenLift π hπ h * (k : G)) = h := by
      simp [map_mul, k.property]
    apply Prod.ext
    · exact hx
    · apply Subtype.ext
      change (chosenLift π hπ (π (chosenLift π hπ h * (k : G))))⁻¹ *
          (chosenLift π hπ h * (k : G)) = (k : G)
      rw [hx]
      simp

variable [Fintype G] [Fintype H]

/-- Uniform image averaging for an actual surjective homomorphism of finite
groups. The proof counts each image element exactly `|ker π|` times via the
explicit equivalence above. Equality of averages is the conclusion, not an
input hypothesis. -/
theorem finiteMean_surjective_hom (π : G →* H)
    (hπ : Function.Surjective π) (f : H → ℝ) :
    finiteMean (fun g => f (π g)) = finiteMean f := by
  classical
  let : Nonempty {g : G // π g = 1} := ⟨⟨1, π.map_one⟩⟩
  calc
    finiteMean (fun g => f (π g)) =
        finiteMean (fun x : H × {g : G // π g = 1} => f x.1) := by
      exact finiteMean_reindex (kernelProductEquiv π hπ)
        (fun x : H × {g : G // π g = 1} => f x.1)
    _ = finiteMean f := finiteMean_prod_left f

variable {n : Type*} [Fintype n]

theorem fourthMoment_surjective_hom (π : G →* H)
    (hπ : Function.Surjective π) (ρ : H → Matrix n n ℂ) :
    fourthMoment (fun g => ρ (π g)) = fourthMoment ρ := by
  exact finiteMean_surjective_hom π hπ (fun h => traceFourthWeight (ρ h))

/-- Combining the two elementary invariances. This applies once an actual
surjective finite-group map and a pointwise phase relation have been supplied;
it does not construct a projective representation or its scalar extension. -/
theorem fourthMoment_phase_surjective_hom (π : G →* H)
    (hπ : Function.Surjective π) (ρ : H → Matrix n n ℂ)
    (c : G → ℂ) (hc : ∀ g, ‖c g‖ = 1) :
    fourthMoment (fun g => c g • ρ (π g)) = fourthMoment ρ := by
  calc
    fourthMoment (fun g => c g • ρ (π g)) =
        fourthMoment (fun g => ρ (π g)) :=
      fourthMoment_phase (fun g => ρ (π g)) c hc
    _ = fourthMoment ρ := fourthMoment_surjective_hom π hπ ρ

end GroupFibers

section FormPredicates

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex bilinear form is symmetric when its matrix equals its ordinary
transpose. This is not the Hermitian condition. -/
def IsSymmetricForm (B : Matrix n n ℂ) : Prop := B.transpose = B

/-- Over `ℂ`, skew symmetry is the matrix condition for an alternating
bilinear form. The equivalence with vanishing on the diagonal is not proved
in this module. -/
def IsSkewSymmetricForm (B : Matrix n n ℂ) : Prop := B.transpose = -B

def IsNondegenerateForm (B : Matrix n n ℂ) : Prop := Matrix.det B ≠ 0

/-- Correct isometry equation for a complex bilinear form. -/
def PreservesBilinearForm (B A : Matrix n n ℂ) : Prop :=
  A.transpose * B * A = B

/-- The multiplier is an actual specified scalar, not an assumed moment
invariance or a classification hypothesis. -/
def PreservesBilinearFormUpToScalar (B A : Matrix n n ℂ) (c : ℂ) : Prop :=
  c ≠ 0 ∧ A.transpose * B * A = c • B

/-- Included to make the distinction from bilinear preservation explicit:
a Hermitian form uses conjugate transpose. -/
def PreservesHermitianForm (B A : Matrix n n ℂ) : Prop :=
  A.conjTranspose * B * A = B

end FormPredicates

end

end FiniteMoment
end AdditiveDichotomyRebuild
