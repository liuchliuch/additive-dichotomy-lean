import Mathlib

/-!
# Acceptance probability as a complete endpoint amplitude

On a finite basis `α` with a Boolean flag, `liftFlag Q` acts as `Q ⊗ I₂`
and `controlledFlag p` flips the flag precisely when the label satisfies `p`.
Applying the lifted matrix, the controlled flip and the lifted adjoint
gives an endpoint amplitude equal to the accepted mass in the input column.

The identity holds for every matrix `Q`. A normalized input column places
the mass in the unit interval, and unitarity implies this normalization.
-/

namespace AdditiveDichotomyRebuild.AcceptanceAmplitude

open scoped BigOperators

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The conjugate transpose, written out to make index order explicit. -/
def dagger (Q : Matrix α α ℂ) : Matrix α α ℂ :=
  fun i j => star (Q j i)

theorem dagger_eq_conjTranspose (Q : Matrix α α ℂ) :
    dagger Q = Q.conjTranspose := by
  rfl

/-- The kernel of `Q ⊗ I₂`, with the flag as the second component. -/
def liftFlag (Q : Matrix α α ℂ) : Matrix (α × Bool) (α × Bool) ℂ :=
  fun x y => if x.2 = y.2 then Q x.1 y.1 else 0

/-- Controlled NOT for an arbitrary Boolean acceptance predicate. -/
def controlledFlag (accepts : α → Bool) : Matrix (α × Bool) (α × Bool) ℂ :=
  fun x y =>
    if x.1 = y.1 then
      if x.2 = (if accepts y.1 then !y.2 else y.2) then 1 else 0
    else 0

/-- The actual finite matrix product `(Q† ⊗ I₂) C (Q ⊗ I₂)`. -/
def completeCircuit (Q : Matrix α α ℂ) (accepts : α → Bool) :
    Matrix (α × Bool) (α × Bool) ℂ :=
  liftFlag (dagger Q) * (controlledFlag accepts * liftFlag Q)

/-- Multiplication by `Q ⊗ I₂` sums over the data basis but preserves the flag. -/
theorem liftFlag_mul_apply (Q : Matrix α α ℂ)
    (B : Matrix (α × Bool) (α × Bool) ℂ)
    (i : α) (b : Bool) (y : α × Bool) :
    (liftFlag Q * B) (i, b) y = ∑ j, Q i j * B (j, b) y := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j hj
  cases b <;> simp [liftFlag]

/-- The zero-to-one flag block is exactly the acceptance projector times Q. -/
theorem controlledFlag_mul_liftFlag_one_zero
    (Q : Matrix α α ℂ) (accepts : α → Bool) (i j : α) :
    (controlledFlag accepts * liftFlag Q) (i, true) (j, false) =
      if accepts i then Q i j else 0 := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · cases hi : accepts i <;> simp [controlledFlag, liftFlag, hi]
  · intro k hk hki
    have hik : i ≠ k := Ne.symm hki
    simp [controlledFlag, hik]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The complete endpoint entry is the sum of accepted squared amplitudes.
No unitarity or normalization assumption occurs in this identity. -/
theorem completeCircuit_entry (Q : Matrix α α ℂ)
    (accepts : α → Bool) (base : α) :
    completeCircuit Q accepts (base, true) (base, false) =
      ∑ i, if accepts i then star (Q i base) * Q i base else 0 := by
  unfold completeCircuit
  rw [liftFlag_mul_apply]
  simp_rw [controlledFlag_mul_liftFlag_one_zero]
  simp [dagger, mul_ite]

/-- Squared complex modulus, expressed in coordinates rather than via sqrt. -/
def probabilityWeight (z : ℂ) : ℝ :=
  z.re * z.re + z.im * z.im

theorem probabilityWeight_nonneg (z : ℂ) : 0 ≤ probabilityWeight z := by
  unfold probabilityWeight
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

theorem star_mul_eq_probabilityWeight (z : ℂ) :
    star z * z = (probabilityWeight z : ℂ) := by
  apply Complex.ext <;>
    simp [probabilityWeight, Complex.mul_re, Complex.mul_im] <;> ring

theorem probabilityWeight_eq_norm_sq (z : ℂ) :
    probabilityWeight z = ‖z‖ ^ 2 := by
  have h := congrArg (fun w : ℂ => ‖w‖) (star_mul_eq_probabilityWeight z)
  simpa [norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (probabilityWeight_nonneg z), pow_two] using h.symm

/-- Acceptance mass in the chosen input column. Without normalization it is
not claimed to be a probability bounded above by one. -/
def acceptanceProbability (Q : Matrix α α ℂ)
    (accepts : α → Bool) (base : α) : ℝ :=
  ∑ i, if accepts i then probabilityWeight (Q i base) else 0

theorem acceptanceSum_eq_real (Q : Matrix α α ℂ)
    (accepts : α → Bool) (base : α) :
    (∑ i, if accepts i then star (Q i base) * Q i base else 0) =
      (acceptanceProbability Q accepts base : ℂ) := by
  unfold acceptanceProbability
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  cases hp : accepts i
  · simp [hp]
  · simpa only [hp, Bool.true_eq, ↓reduceIte] using
      star_mul_eq_probabilityWeight (Q i base)

/-- The amplitude from `(base, false)` to `(base, true)` equals the sum of
the squared moduli of the accepted entries in column `base` of `Q`. -/
theorem completeCircuit_entry_eq_acceptance (Q : Matrix α α ℂ)
    (accepts : α → Bool) (base : α) :
    completeCircuit Q accepts (base, true) (base, false) =
      (acceptanceProbability Q accepts base : ℂ) := by
  rw [completeCircuit_entry, acceptanceSum_eq_real]

/-- The same accepted sum written literally as a sum over accepted labels. -/
theorem acceptanceProbability_eq_sum_filter (Q : Matrix α α ℂ)
    (accepts : α → Bool) (base : α) :
    acceptanceProbability Q accepts base =
      ∑ i ∈ Finset.univ.filter (fun i => accepts i = true),
        probabilityWeight (Q i base) := by
  simp [acceptanceProbability, Finset.sum_filter]

/-- A local condition on the particular input column, not an assumption
about the desired endpoint identity. -/
def ColumnNormalized (Q : Matrix α α ℂ) (base : α) : Prop :=
  ∑ i, probabilityWeight (Q i base) = 1

/-- Genuine matrix unitarity equations, rather than an abstract oracle. -/
def UnitaryQ (Q : Matrix α α ℂ) : Prop :=
  dagger Q * Q = 1 ∧ Q * dagger Q = 1

theorem columnNormalized_of_unitary (Q : Matrix α α ℂ)
    (hQ : UnitaryQ Q) (base : α) : ColumnNormalized Q base := by
  have hdiag := congrArg (fun M : Matrix α α ℂ => M base base) hQ.1
  have hsum : (∑ i, star (Q i base) * Q i base) = (1 : ℂ) := by
    simpa [Matrix.mul_apply, dagger] using hdiag
  have hcast : ((∑ i, probabilityWeight (Q i base) : ℝ) : ℂ) = 1 := by
    calc
      ((∑ i, probabilityWeight (Q i base) : ℝ) : ℂ) =
          ∑ i, star (Q i base) * Q i base := by
        push_cast
        apply Finset.sum_congr rfl
        intro i hi
        exact (star_mul_eq_probabilityWeight (Q i base)).symm
      _ = 1 := hsum
  have hreal := congrArg Complex.re hcast
  simpa [ColumnNormalized] using hreal

theorem acceptanceProbability_nonneg (Q : Matrix α α ℂ)
    (accepts : α → Bool) (base : α) :
    0 ≤ acceptanceProbability Q accepts base := by
  apply Finset.sum_nonneg
  intro i hi
  cases hp : accepts i <;> simp [hp, probabilityWeight_nonneg]

/-- The selected amplitude is nonnegative real, so its modulus is q itself. -/
theorem completeCircuit_modulus_eq_acceptance (Q : Matrix α α ℂ)
    (accepts : α → Bool) (base : α) :
    ‖completeCircuit Q accepts (base, true) (base, false)‖ =
      acceptanceProbability Q accepts base := by
  rw [completeCircuit_entry_eq_acceptance]
  simp [Real.norm_eq_abs,
    abs_of_nonneg (acceptanceProbability_nonneg Q accepts base)]

theorem acceptanceProbability_le_column (Q : Matrix α α ℂ)
    (accepts : α → Bool) (base : α) :
    acceptanceProbability Q accepts base ≤
      ∑ i, probabilityWeight (Q i base) := by
  apply Finset.sum_le_sum
  intro i hi
  cases hp : accepts i <;> simp [hp, probabilityWeight_nonneg]

theorem acceptanceProbability_mem_unitInterval_of_column
    (Q : Matrix α α ℂ) (accepts : α → Bool) (base : α)
    (hQ : ColumnNormalized Q base) :
    acceptanceProbability Q accepts base ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact acceptanceProbability_nonneg Q accepts base
  · have h := acceptanceProbability_le_column Q accepts base
    change (∑ i, probabilityWeight (Q i base)) = 1 at hQ
    rwa [hQ] at h

/-- Unitarity is used here, and not in `completeCircuit_entry_eq_acceptance`. -/
theorem acceptanceProbability_mem_unitInterval_of_unitary
    (Q : Matrix α α ℂ) (accepts : α → Bool) (base : α)
    (hQ : UnitaryQ Q) :
    acceptanceProbability Q accepts base ∈ Set.Icc (0 : ℝ) 1 := by
  exact acceptanceProbability_mem_unitInterval_of_column Q accepts base
    (columnNormalized_of_unitary Q hQ base)

end

end AdditiveDichotomyRebuild.AcceptanceAmplitude
