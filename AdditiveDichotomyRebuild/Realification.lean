import AdditiveDichotomyRebuild.PlacementUnitary

/-!
# Realification on one shared phase rebit

For a complex matrix `A` indexed by `α`, `realify A` is a real matrix indexed
by `α × Bool`. Every factor in a matrix product uses the same phase rebit.

The acceptance flag is a separate coordinate. In the index type
`(α × Bool) × Bool`, the coordinates are data, flag, and phase, in that order.
The entry from `((base, false), false)` to `((base, true), false)` equals the
acceptance probability.

The identities concern matrices and lists of matrices on the full register.
Compiling local gates into a native library requires a separate construction.
-/

namespace AdditiveDichotomyRebuild.Realification

open scoped BigOperators

noncomputable section

variable {α β γ : Type*}

/-- In phase order `false, true`, the four blocks are
`Re A, -Im A; Im A, Re A`. Rectangular matrices are allowed. -/
def realify (A : Matrix α β ℂ) : Matrix (α × Bool) (β × Bool) ℝ :=
  fun x y =>
    match x.2, y.2 with
    | false, false => (A x.1 y.1).re
    | false, true => -(A x.1 y.1).im
    | true, false => (A x.1 y.1).im
    | true, true => (A x.1 y.1).re

@[simp] theorem realify_zero_zero (A : Matrix α β ℂ) (i : α) (j : β) :
    realify A (i, false) (j, false) = (A i j).re := rfl

@[simp] theorem realify_zero_one (A : Matrix α β ℂ) (i : α) (j : β) :
    realify A (i, false) (j, true) = -(A i j).im := rfl

@[simp] theorem realify_one_zero (A : Matrix α β ℂ) (i : α) (j : β) :
    realify A (i, true) (j, false) = (A i j).im := rfl

@[simp] theorem realify_one_one (A : Matrix α β ℂ) (i : α) (j : β) :
    realify A (i, true) (j, true) = (A i j).re := rfl

@[simp] theorem realify_zero : realify (0 : Matrix α β ℂ) = 0 := by
  funext x y
  rcases x with ⟨i, b⟩
  rcases y with ⟨j, c⟩
  cases b <;> cases c <;> simp [realify]

theorem realify_add (A B : Matrix α β ℂ) :
    realify (A + B) = realify A + realify B := by
  funext x y
  rcases x with ⟨i, b⟩
  rcases y with ⟨j, c⟩
  cases b <;> cases c <;> simp [realify, add_comm]

/-- The embedding retains both coordinates of every complex entry. -/
theorem realify_injective :
    Function.Injective (realify : Matrix α β ℂ → Matrix (α × Bool) (β × Bool) ℝ) := by
  intro A B h
  funext i j
  apply Complex.ext
  · exact congrArg (fun M : Matrix (α × Bool) (β × Bool) ℝ =>
      M (i, false) (j, false)) h
  · exact congrArg (fun M : Matrix (α × Bool) (β × Bool) ℝ =>
      M (i, true) (j, false)) h

private theorem re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

private theorem im_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

/-- Matrix multiplication sums once over `β × Bool`, not over a fresh phase
register for each factor. This is the shared-phase-rebit representation law. -/
theorem realify_mul [Fintype β] (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    realify (A * B) = realify A * realify B := by
  classical
  funext x y
  rcases x with ⟨i, b⟩
  rcases y with ⟨j, c⟩
  cases b <;> cases c <;>
    simp [realify, Matrix.mul_apply, Fintype.sum_prod_type,
      re_finset_sum, im_finset_sum, Complex.mul_re, Complex.mul_im,
      sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] <;> ring

@[simp] theorem realify_one [DecidableEq α] :
    realify (1 : Matrix α α ℂ) = (1 : Matrix (α × Bool) (α × Bool) ℝ) := by
  funext x y
  rcases x with ⟨i, b⟩
  rcases y with ⟨j, c⟩
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> simp [realify, Matrix.one_apply]
  · cases b <;> cases c <;> simp [realify, Matrix.one_apply, hij]

/-- Complex adjoints become ordinary REAL transposes. -/
theorem realify_conjTranspose (A : Matrix α β ℂ) :
    realify A.conjTranspose = (realify A).transpose := by
  funext x y
  rcases x with ⟨i, b⟩
  rcases y with ⟨j, c⟩
  cases b <;> cases c <;>
    simp [realify, Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def]

theorem realify_dagger [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    realify (AcceptanceAmplitude.dagger A) = (realify A).transpose := by
  rw [AcceptanceAmplitude.dagger_eq_conjTranspose, realify_conjTranspose]

/-- Both actual orthogonality equations, over the real coefficient field. -/
def IsOrthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Prop :=
  A.transpose * A = 1 ∧ A * A.transpose = 1

/-- No abstract unitary-to-orthogonal oracle: apply the proved representation
laws to the two displayed complex unitary matrix equations. -/
theorem realify_isOrthogonal [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ)
    (hleft : A.conjTranspose * A = 1) (hright : A * A.conjTranspose = 1) :
    IsOrthogonal (realify A) := by
  constructor
  · calc
      (realify A).transpose * realify A = realify (A.conjTranspose * A) := by
        rw [realify_mul, realify_conjTranspose]
      _ = 1 := by rw [hleft, realify_one]
  · calc
      realify A * (realify A).transpose = realify (A * A.conjTranspose) := by
        rw [realify_mul, realify_conjTranspose]
      _ = 1 := by rw [hright, realify_one]

theorem realify_isOrthogonal_of_unitaryQ [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : AcceptanceAmplitude.UnitaryQ A) :
    IsOrthogonal (realify A) := by
  apply realify_isOrthogonal A
  · simpa only [AcceptanceAmplitude.dagger_eq_conjTranspose] using hA.1
  · simpa only [AcceptanceAmplitude.dagger_eq_conjTranspose] using hA.2

/-! ## Literal chronological lists, with one fixed phase space -/

/-- A chronological list of full-register matrices: the head acts first.
This generic matrix evaluator is not a local gate description or compiler. -/
def evaluateMatrices {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] :
    List (Matrix ι ι R) → Matrix ι ι R
  | [] => 1
  | A :: rest => evaluateMatrices rest * A

theorem evaluateMatrices_append {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [Semiring R]
    (first second : List (Matrix ι ι R)) :
    evaluateMatrices (first ++ second) = evaluateMatrices second * evaluateMatrices first := by
  induction first with
  | nil => simp [evaluateMatrices]
  | cons A rest ih => simp [evaluateMatrices, ih, mul_assoc]

/-- Every list element acts on the same `α × Bool` register, including the
empty list and lists of arbitrary length. There is no accumulating rebit. -/
theorem evaluateMatrices_map_realify [Fintype α] [DecidableEq α]
    (gates : List (Matrix α α ℂ)) :
    evaluateMatrices (gates.map realify) = realify (evaluateMatrices gates) := by
  induction gates with
  | nil => simp [evaluateMatrices]
  | cons A rest ih =>
    simp only [List.map_cons, evaluateMatrices, ih, realify_mul]

theorem evaluateMatrices_phase_zero_entry [Fintype α] [DecidableEq α]
    (gates : List (Matrix α α ℂ)) (input output : α) :
    evaluateMatrices (gates.map realify) (output, false) (input, false) =
      (evaluateMatrices gates output input).re := by
  rw [evaluateMatrices_map_realify, realify_zero_zero]

/-! ## Exact real acceptance amplitude with every endpoint specified -/

open AcceptanceAmplitude

/-- The actual three-factor acceptance matrix, with the acceptance flag
inside `α × Bool` and exactly ONE shared phase rebit outside that product. -/
def completeRealCircuit [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℂ) (accepts : α → Bool) :
    Matrix ((α × Bool) × Bool) ((α × Bool) × Bool) ℝ :=
  realify (liftFlag (dagger Q)) *
    (realify (controlledFlag accepts) * realify (liftFlag Q))

theorem completeRealCircuit_eq_realify [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℂ) (accepts : α → Bool) :
    completeRealCircuit Q accepts = realify (completeCircuit Q accepts) := by
  simp only [completeRealCircuit, completeCircuit, realify_mul]

/-- The same construction as a chronological literal list: Q, flag flip,
Q-dagger. Each real matrix already includes the very same phase coordinate. -/
theorem completeRealCircuit_eq_evaluateMatrices [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℂ) (accepts : α → Bool) :
    completeRealCircuit Q accepts = evaluateMatrices
      [realify (liftFlag Q), realify (controlledFlag accepts),
        realify (liftFlag (dagger Q))] := by
  simp [completeRealCircuit, evaluateMatrices, mul_assoc]

/-- For a real selected complex entry, phase-zero to phase-zero keeps that
entry itself, not its square, modulus, or a normalized postselection ratio. -/
theorem realify_real_entry (A : Matrix α β ℂ) (output : α) (input : β)
    (q : ℝ) (h : A output input = (q : ℂ)) :
    realify A (output, false) (input, false) = q := by
  simp only [realify_zero_zero, h, Complex.ofReal_re]

/-- Complete input `((base,false),false)` and output `((base,true),false)`.
The first Bool is the acceptance flag; the second is the phase rebit.
The identity holds for every Q, without a normalization hypothesis. -/
theorem completeRealCircuit_entry_eq_acceptance [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℂ) (accepts : α → Bool) (base : α) :
    completeRealCircuit Q accepts ((base, true), false) ((base, false), false) =
      acceptanceProbability Q accepts base := by
  rw [completeRealCircuit_eq_realify]
  exact realify_real_entry (completeCircuit Q accepts) (base, true) (base, false)
    (acceptanceProbability Q accepts base)
    (completeCircuit_entry_eq_acceptance Q accepts base)

/-- The other phase output is zero because this particular complex
acceptance amplitude is real. This is another complete endpoint entry. -/
theorem completeRealCircuit_phase_one_entry [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℂ) (accepts : α → Bool) (base : α) :
    completeRealCircuit Q accepts ((base, true), true) ((base, false), false) = 0 := by
  simp only [completeRealCircuit_eq_realify, realify_one_zero,
    completeCircuit_entry_eq_acceptance, Complex.ofReal_im]

theorem completeRealCircuit_abs_entry [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℂ) (accepts : α → Bool) (base : α) :
    |completeRealCircuit Q accepts ((base, true), false) ((base, false), false)| =
      acceptanceProbability Q accepts base := by
  rw [completeRealCircuit_entry_eq_acceptance]
  exact abs_of_nonneg (acceptanceProbability_nonneg Q accepts base)

theorem completeRealCircuit_squared_entry [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℂ) (accepts : α → Bool) (base : α) :
    (completeRealCircuit Q accepts ((base, true), false) ((base, false), false)) ^ 2 =
      (acceptanceProbability Q accepts base) ^ 2 := by
  rw [completeRealCircuit_entry_eq_acceptance]

/-! ## Connection to the existing concrete circuit evaluator -/

open GateSemantics

/-- A literal list of real FULL-register matrices, not a `GateLibrary` or a
native circuit. Each source gate's ordered placement is already evaluated. -/
def realifiedMatrices {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    List (Matrix (Bits n × Bool) (Bits n × Bool) ℝ) :=
  c.map (fun a => realify a.matrix)

@[simp] theorem realifiedMatrices_length {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) : (realifiedMatrices c).length = c.length := by
  simp [realifiedMatrices]

/-- Existing chronological placed-gate semantics is preserved exactly as
a product of full-register real matrices, with one shared phase rebit. -/
theorem evaluate_realifiedMatrices {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) :
    evaluateMatrices (realifiedMatrices c) = realify (evaluate c) := by
  induction c with
  | nil => simp [realifiedMatrices, evaluateMatrices, evaluate]
  | cons a c ih =>
    change evaluateMatrices (realifiedMatrices c) * realify a.matrix =
      realify (evaluate c * a.matrix)
    rw [ih, realify_mul]

theorem evaluate_realifiedMatrices_isOrthogonal {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) : IsOrthogonal (evaluateMatrices (realifiedMatrices c)) := by
  rw [evaluate_realifiedMatrices]
  exact realify_isOrthogonal (evaluate c)
    (evaluate_isUnitary c).1 (evaluate_isUnitary c).2

/-- For a unitary target circuit, q lies in [0,1] and the complete
data, flag and phase endpoint has amplitude q. This identity is
independent of native compilation. -/
theorem completeRealCircuit_from_target_circuit {G : GateLibrary} {n : ℕ}
    (target : Circuit G n) (accepts : Bits n → Bool) (base : Bits n) :
    completeRealCircuit (evaluate target) accepts
        ((base, true), false) ((base, false), false) =
      acceptanceProbability (evaluate target) accepts base ∧
    acceptanceProbability (evaluate target) accepts base ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨completeRealCircuit_entry_eq_acceptance (evaluate target) accepts base,
    acceptanceProbability_evaluate_mem_unitInterval target accepts base⟩

end

end AdditiveDichotomyRebuild.Realification
