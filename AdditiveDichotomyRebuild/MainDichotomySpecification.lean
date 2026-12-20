import AdditiveDichotomyRebuild.ComputationalBitModel
import AdditiveDichotomyRebuild.PlacementUnitary

/-!
# Machine and circuit specifications for the additive dichotomy

`MainDichotomyClaim` defines the proposition for a fixed gate library.
It specifies additive estimation of the modulus and probability in the
structural classes and BQP-completeness of two fixed-gap promise problems
outside their union.

The quantum reference model uses H, T, and CNOT. A polynomial-time Boolean
stack machine produces the circuit encoding, with explicit polynomial
bounds on width and gate count. Starting from the all-zero state, the
acceptance probability is the Born probability of observing one on wire
zero. The reduction lemmas give sufficient conditions on constructors
of native instances.
-/
namespace AdditiveDichotomyRebuild.MainDichotomySpecification

open GateSemantics ComputationalBitModel
open scoped BigOperators

/-- A specified gap on valid native descriptions. Malformed descriptions and
values strictly between the thresholds are outside the promise. -/
noncomputable def gapProblem {S : Signature} (f : Instance S → ℝ)
    (low high : ℝ) (gap : low < high) : PromiseProblem where
  yes bits := ∃ i : Instance S, decodeInstance S bits = some i ∧ high ≤ f i
  no bits := ∃ i : Instance S, decodeInstance S bits = some i ∧ f i ≤ low
  disjoint bits := by
    rintro ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩⟩
    have hij : i = j := Option.some.inj (hi.symm.trans hj)
    subst j
    exact (not_le_of_gt gap) (hi'.trans hj')

@[simp] theorem gapProblem_yes_encode {S : Signature} (f : Instance S → ℝ)
    (low high : ℝ) (gap : low < high) (i : Instance S) :
    (gapProblem f low high gap).yes (encodeInstance i) ↔ high ≤ f i := by
  constructor
  · rintro ⟨j, hj, h⟩
    have hij : i = j := Option.some.inj ((decode_encode_instance i).symm.trans hj)
    simpa only [hij] using h
  · intro h
    exact ⟨i, decode_encode_instance i, h⟩

@[simp] theorem gapProblem_no_encode {S : Signature} (f : Instance S → ℝ)
    (low high : ℝ) (gap : low < high) (i : Instance S) :
    (gapProblem f low high gap).no (encodeInstance i) ↔ f i ≤ low := by
  constructor
  · rintro ⟨j, hj, h⟩
    have hij : i = j := Option.some.inj ((decode_encode_instance i).symm.trans hj)
    simpa only [hij] using h
  · intro h
    exact ⟨i, decode_encode_instance i, h⟩

/-- Three fixed gate symbols, with arities 1,1,2, respectively. -/
def standardArity : Fin 3 → ℕ := ![1, 1, 2]

def standardSignature : Signature := ⟨3, standardArity⟩

noncomputable def invSqrtTwo : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

@[simp] theorem star_invSqrtTwo : star invSqrtTwo = invSqrtTwo := by
  simp [invSqrtTwo]

theorem invSqrtTwo_sq : invSqrtTwo ^ 2 = (1 / 2 : ℂ) := by
  have hr : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp [invSqrtTwo, inv_pow, hr]

@[simp] theorem conjugate_invSqrtTwo : (starRingEnd ℂ) invSqrtTwo = invSqrtTwo :=
  star_invSqrtTwo

def oneBitEquiv : Bits 1 ≃ Bit where
  toFun x := x 0
  invFun b := fun _ => b
  left_inv x := by funext j; have : j = 0 := Subsingleton.elim _ _; subst j; rfl
  right_inv _ := rfl

def twoBitEquiv : Bits 2 ≃ Bit × Bit where
  toFun x := (x 0, x 1)
  invFun p := fun j => if j = 0 then p.1 else p.2
  left_inv x := by funext j; fin_cases j <;> simp
  right_inv p := by simp

noncomputable def unaryH : UnaryMatrix :=
  !![invSqrtTwo, invSqrtTwo; invSqrtTwo, -invSqrtTwo]

noncomputable def unaryT : UnaryMatrix :=
  !![1, 0; 0, (1 + Complex.I) * invSqrtTwo]

def pairCNOT : Matrix (Bit × Bit) (Bit × Bit) ℂ :=
  fun y x => if y = (x.1, if x.1 = 0 then x.2 else flipBit x.2) then 1 else 0

/-- H, T = diag(1,(1+i)/sqrt(2)), and ordered-control/target CNOT.
These are explicit matrices, not parameters of the complexity class. -/
noncomputable def standardMatrix : (g : Fin 3) → QubitMatrix (standardArity g)
  | ⟨0, _⟩ => unaryH.submatrix oneBitEquiv oneBitEquiv
  | ⟨1, _⟩ => unaryT.submatrix oneBitEquiv oneBitEquiv
  | ⟨2, _⟩ => pairCNOT.submatrix twoBitEquiv twoBitEquiv

theorem unaryH_isUnitary : IsUnitary unaryH := by
  constructor <;> ext y x <;> fin_cases y <;> fin_cases x <;>
    simp [unaryH, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    ring_nf <;> simp [invSqrtTwo_sq]

theorem unaryT_isUnitary : IsUnitary unaryT := by
  constructor <;> ext y x <;> fin_cases y <;> fin_cases x <;>
    simp [unaryT, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    ring_nf <;> norm_num [invSqrtTwo_sq, Complex.I_sq]

theorem pairCNOT_isUnitary : IsUnitary pairCNOT := by
  constructor <;> ext y x <;>
    rcases y with ⟨a, b⟩ <;> rcases x with ⟨c, d⟩ <;>
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [pairCNOT, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply, flipBit]

theorem unitary_submatrix_equiv {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {U : Matrix β β ℂ}
    (h : IsUnitary U) : IsUnitary (U.submatrix e e) := by
  constructor <;> simp only [Matrix.conjTranspose_submatrix]
  · rw [Matrix.submatrix_mul_equiv U.conjTranspose U e e e, h.1]
    exact Matrix.submatrix_one_equiv e
  · rw [Matrix.submatrix_mul_equiv U U.conjTranspose e e e, h.2]
    exact Matrix.submatrix_one_equiv e

theorem standardMatrix_isUnitary (g : Fin 3) : IsUnitary (standardMatrix g) := by
  fin_cases g
  · exact unitary_submatrix_equiv oneBitEquiv unaryH_isUnitary
  · exact unitary_submatrix_equiv oneBitEquiv unaryT_isUnitary
  · exact unitary_submatrix_equiv twoBitEquiv pairCNOT_isUnitary

noncomputable def standardApplicationMatrix {n : ℕ} (a : RawApplication)
    (h : a.Valid standardSignature n) : QubitMatrix n :=
  place (a.placement h) (standardMatrix ⟨a.1, h.choose⟩)

/-- One measured output wire requires a nonempty register. Complete dummy
endpoints remain in the serialized record, so width is charged in input size;
quantum acceptance itself always starts at zero, regardless of these fields. -/
abbrev QuantumInstance := {i : Instance standardSignature // 0 < i.width}

noncomputable def quantumMatrix (q : QuantumInstance) : QubitMatrix q.val.val.1 :=
  q.val.val.2.2.2.attach.foldl
    (fun U a => standardApplicationMatrix (n := q.val.val.1) a.val
      (q.val.property.2.2 a.val a.property) * U) 1

theorem quantumMatrix_isUnitary (q : QuantumInstance) : IsUnitary (quantumMatrix q) := by
  let f : {a // a ∈ q.val.val.2.2.2} → QubitMatrix q.val.val.1 := fun a =>
    standardApplicationMatrix (n := q.val.val.1) a.val (q.val.property.2.2 a.val a.property)
  have hf : ∀ a, IsUnitary (f a) := by
    intro a
    exact place_isUnitary _ (standardMatrix_isUnitary _)
  have hfold : ∀ (as : List {a // a ∈ q.val.val.2.2.2}) (U : QubitMatrix q.val.val.1),
      IsUnitary U → IsUnitary (as.foldl (fun U a => f a * U) U) := by
    intro as
    induction as with
    | nil => intro U hU; exact hU
    | cons a as ih => intro U hU; exact ih (f a * U) ((hf a).mul hU)
  exact hfold _ 1 isUnitary_one

/-- Exact Born acceptance mass, specified mathematically rather than computed
by a classical real-arithmetic primitive. -/
noncomputable def acceptance (q : QuantumInstance) : ℝ :=
  ∑ y : Bits q.val.val.1,
    if y ⟨0, q.property⟩ = 1 then ‖quantumMatrix q y (fun _ => 0)‖ ^ 2 else 0

theorem acceptance_nonneg (q : QuantumInstance) : 0 ≤ acceptance q := by
  apply Finset.sum_nonneg
  intro y _
  split_ifs <;> positivity

theorem acceptance_le_one (q : QuantumInstance) : acceptance q ≤ 1 := by
  calc
    acceptance q ≤ ∑ y : Bits q.val.val.1, ‖quantumMatrix q y (fun _ => 0)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro y _
      split_ifs <;> first | exact le_rfl | positivity
    _ = 1 := (quantumMatrix_isUnitary q).sum_norm_sq _

theorem acceptance_mem_unitInterval (q : QuantumInstance) :
    acceptance q ∈ Set.Icc (0 : ℝ) 1 := ⟨acceptance_nonneg q, acceptance_le_one q⟩

/-- The classical generator is a genuine polynomial-time bit machine.
Quantum width and gate count have an additional explicit polynomial bound.
The generator may depend on the input bits, but not on any nonuniform advice. -/
structure UniformQuantumFamily where
  circuit : Binary → QuantumInstance
  uniform : BitPolyTime (fun x => encodeInstance (circuit x).val)
  size : Polynomial ℕ
  size_bound : ∀ x, (circuit x).val.width +
    (circuit x).val.val.2.2.2.length ≤ size.eval x.length

/-- Promise-BQP in the fixed H,T,CNOT uniform finite-circuit model. -/
def InBQP (P : PromiseProblem) : Prop :=
  ∃ Q : UniformQuantumFamily,
    (∀ x, P.no x → acceptance (Q.circuit x) ≤ (1 / 3 : ℝ)) ∧
    (∀ x, P.yes x → (2 / 3 : ℝ) ≤ acceptance (Q.circuit x))

def BQPHard (P : PromiseProblem) : Prop :=
  ∀ Q : PromiseProblem, InBQP Q → ManyOneReduction Q P

def BQPComplete (P : PromiseProblem) : Prop := InBQP P ∧ BQPHard P

noncomputable def nativeModulusGap (G : GateLibrary) : PromiseProblem :=
  gapProblem (S := nativeSignature G) Instance.modulus (2 / 5) (3 / 5) (by norm_num)

noncomputable def nativeProbabilityGap (G : GateLibrary) : PromiseProblem :=
  gapProblem (S := nativeSignature G) Instance.probability (1 / 6) (1 / 3) (by norm_num)

/-- The dichotomy for a fixed library, with modulus thresholds `2/5` and
`3/5` and probability thresholds `1/6` and `1/3`. The library and the
witnesses of algebraicity are fixed independently of the input. Programs
and polynomial bounds may depend on the library. -/
def MainDichotomyClaim (G : GateLibrary) : Prop :=
  (InStructuralUnion G →
    AdditiveFBPP (S := nativeSignature G) Instance.modulus ∧
    AdditiveFBPP (S := nativeSignature G) Instance.probability) ∧
  (¬ InStructuralUnion G →
    BQPComplete (nativeModulusGap G) ∧ BQPComplete (nativeProbabilityGap G))

/-- The proposition that `MainDichotomyClaim` holds for every gate library. -/
def MainDichotomyForAllLibraries : Prop := ∀ G : GateLibrary, MainDichotomyClaim G

/-- A useful reduction interface: a concrete polytime constructor of valid
native instances plus the two numerical promise inequalities suffices. The
hypothesis about construction is an actual machine certificate, not a cost
annotation on an arbitrary mathematical function. -/
theorem reduction_of_native_constructor {S : Signature} (P : PromiseProblem)
    (f : Instance S → ℝ) (low high : ℝ) (gap : low < high)
    (construct : Binary → Instance S)
    (time : BitPolyTime (fun x => encodeInstance (construct x)))
    (no : ∀ x, P.no x → f (construct x) ≤ low)
    (yes : ∀ x, P.yes x → high ≤ f (construct x)) :
    ManyOneReduction P (gapProblem f low high gap) := by
  refine ⟨fun x => encodeInstance (construct x), time, ?_, ?_⟩
  · intro x hx
    exact (gapProblem_yes_encode f low high gap (construct x)).mpr (yes x hx)
  · intro x hx
    exact (gapProblem_no_encode f low high gap (construct x)).mpr (no x hx)

/-- The manuscript's numerical thresholds hold for the *same* complete native
instance. This is a numerical implication, not a compiler-existence claim. -/
theorem native_fixed_gap_bounds {G : GateLibrary}
    (i : Instance (nativeSignature G)) (q : ℝ)
    (error : |i.modulus - q| ≤ (1 / 100 : ℝ)) :
    (q ≤ 1 / 3 → i.modulus ≤ 2 / 5 ∧ i.probability ≤ 1 / 6) ∧
    (2 / 3 ≤ q → 3 / 5 ≤ i.modulus ∧ 1 / 3 ≤ i.probability) := by
  have h0 : 0 ≤ i.modulus := norm_nonneg _
  obtain ⟨hl, hu⟩ := abs_le.mp error
  constructor
  · intro hq
    have hr : i.modulus ≤ (103 / 300 : ℝ) := by linarith
    have hs := mul_self_le_mul_self h0 hr
    constructor
    · linarith
    · change i.modulus ^ 2 ≤ (1 / 6 : ℝ)
      nlinarith
  · intro hq
    have hr : (197 / 300 : ℝ) ≤ i.modulus := by linarith
    have hs := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 197 / 300) hr
    constructor
    · linarith
    · change (1 / 3 : ℝ) ≤ i.modulus ^ 2
      nlinarith

/-- A certified constructor approximating actual quantum acceptance by one
native complete amplitude yields both exact constant-gap reductions.
The same constructor and full endpoint description serve both reductions. -/
theorem native_reductions_of_acceptance_approximation {G : GateLibrary}
    (P : PromiseProblem) (Q : UniformQuantumFamily)
    (no : ∀ x, P.no x → acceptance (Q.circuit x) ≤ (1 / 3 : ℝ))
    (yes : ∀ x, P.yes x → (2 / 3 : ℝ) ≤ acceptance (Q.circuit x))
    (construct : Binary → Instance (nativeSignature G))
    (time : BitPolyTime (fun x => encodeInstance (construct x)))
    (error : ∀ x, |(construct x).modulus - acceptance (Q.circuit x)| ≤ (1 / 100 : ℝ)) :
    ManyOneReduction P (nativeModulusGap G) ∧
      ManyOneReduction P (nativeProbabilityGap G) := by
  constructor
  · apply reduction_of_native_constructor P Instance.modulus
      (2 / 5) (3 / 5) (by norm_num) construct time
    · intro x hx
      exact ((native_fixed_gap_bounds (construct x) _ (error x)).1 (no x hx)).1
    · intro x hx
      exact ((native_fixed_gap_bounds (construct x) _ (error x)).2 (yes x hx)).1
  · apply reduction_of_native_constructor P Instance.probability
      (1 / 6) (1 / 3) (by norm_num) construct time
    · intro x hx
      exact ((native_fixed_gap_bounds (construct x) _ (error x)).1 (no x hx)).2
    · intro x hx
      exact ((native_fixed_gap_bounds (construct x) _ (error x)).2 (yes x hx)).2

/-- Clean projective error on an actual complete endpoint suffices; its phase
vanishes under modulus. There is no division by a postselection amplitude. -/
theorem native_reductions_of_clean_phase_error {G : GateLibrary}
    (P : PromiseProblem) (Q : UniformQuantumFamily)
    (no : ∀ x, P.no x → acceptance (Q.circuit x) ≤ (1 / 3 : ℝ))
    (yes : ∀ x, P.yes x → (2 / 3 : ℝ) ≤ acceptance (Q.circuit x))
    (construct : Binary → Instance (nativeSignature G))
    (time : BitPolyTime (fun x => encodeInstance (construct x)))
    (phase : Binary → ℂ) (unit_phase : ∀ x, ‖phase x‖ = 1)
    (error : ∀ x, ‖(construct x).amplitude -
      phase x * (acceptance (Q.circuit x) : ℂ)‖ ≤ (1 / 100 : ℝ)) :
    ManyOneReduction P (nativeModulusGap G) ∧
      ManyOneReduction P (nativeProbabilityGap G) := by
  apply native_reductions_of_acceptance_approximation P Q no yes construct time
  intro x
  have hn : ‖phase x * (acceptance (Q.circuit x) : ℂ)‖ = acceptance (Q.circuit x) := by
    simp [norm_mul, unit_phase x, Real.norm_eq_abs,
      abs_of_nonneg (acceptance_nonneg (Q.circuit x))]
  have h := abs_norm_sub_norm_le (construct x).amplitude
    (phase x * (acceptance (Q.circuit x) : ℂ))
  rw [hn] at h
  exact h.trans (error x)

end AdditiveDichotomyRebuild.MainDichotomySpecification
