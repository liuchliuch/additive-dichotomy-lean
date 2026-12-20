import AdditiveDichotomyRebuild.NativeFreshAncillaComposition
import AdditiveDichotomyRebuild.AdmissibleLieClosure

/-!
# Positive native realization of phase-aware clean sum and bracket formulas

Inputs and outputs are actual `NativeBlock` descriptions over the same fixed
original gate library. Fresh composition changes only ordered wire labels.
The analytic estimates are transported through proved full-matrix and
complete-endpoint equalities, never an assumed endpoint-factorization or
width-transport oracle. Each clean elementary word keeps its own global
comparison phase; none is controlled, divided out, or silently cancelled.

Exact native gate-call, word-length, and auxiliary-qubit counts are proved.
Existence or bit-runtime of elementary clean synthesis is not asserted.
-/

namespace AdditiveDichotomyRebuild.NativeCleanLieRealization

open GateSemantics WeakCompressionBounds FreshCompressionRealization
  NativeFreshAncillaComposition AdmissibleLieClosure GroupCommutatorBounds

noncomputable section

abbrev NativeCleanWord (G : GateLibrary) (n : ℕ) := NativeBlock G n

/-- Reverse the chronological native list only to match `List.prod`'s
operator ordering. Every letter is an original placed native gate. -/
def nativeUnitaryWord {G : GateLibrary} {n p : ℕ} (c : Circuit G (n + p)) :
    UnitaryWord (Bits n × Bits p) where
  gates := c.reverse.map (fun a => splitMatrix a.matrix)
  letters_unitary := by
    intro U hU
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hU
    exact reindex_mem_unitary (bitsEquiv n p) _ (Unitary.mem_iff.mpr a.isUnitary)

@[simp] theorem nativeUnitaryWord_length {G : GateLibrary} {n p : ℕ}
    (c : Circuit G (n + p)) : (nativeUnitaryWord c).length = c.length := by
  simp [nativeUnitaryWord, UnitaryWord.length]

/-- The full matrix of the abstract word is exactly the original positive
native circuit, merely expressed in data/ancillary coordinates. -/
@[simp] theorem nativeUnitaryWord_eval {G : GateLibrary} {n p : ℕ}
    (c : Circuit G (n + p)) : (nativeUnitaryWord c).eval = splitMatrix (evaluate c) := by
  induction c with
  | nil =>
    exact ((Matrix.reindexAlgEquiv ℂ ℂ (bitsEquiv n p)).map_one).symm
  | cons a c ih =>
    change (List.map (fun a => splitMatrix a.matrix) (a :: c).reverse).prod = _
    rw [List.reverse_cons, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change (nativeUnitaryWord c).eval * splitMatrix a.matrix = _
    rw [ih, evaluate_cons]
    exact ((Matrix.reindexAlgEquiv ℂ ℂ (bitsEquiv n p)).map_mul _ _).symm

/-- This adapter retains every native letter; it does not replace the
circuit by one opaque matrix or change its length. -/
def toCleanWord {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) : CleanWord (Bits n) where
  Q := Bits u.auxiliary
  fintypeQ := inferInstance
  decidableQ := inferInstance
  word := nativeUnitaryWord u.circuit
  input := u.input
  output := u.output

@[simp] theorem toCleanWord_length {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) :
    (toCleanWord u).length = u.length := nativeUnitaryWord_length u.circuit

@[simp] theorem toCleanWord_block {G : GateLibrary} {n : ℕ} (u : NativeBlock G n) :
    (toCleanWord u).block = u.operator := by
  change endpoint (nativeUnitaryWord u.circuit).eval u.input u.output = _
  rw [nativeUnitaryWord_eval, endpoint_eq_matrix]
  rfl

end
end AdditiveDichotomyRebuild.NativeCleanLieRealization

namespace AdditiveDichotomyRebuild.NativeFreshAncillaComposition.NativeBlock

open GateSemantics WeakCompressionBounds FreshCompressionRealization
  NativeCleanLieRealization AdmissibleLieClosure GroupCommutatorBounds

noncomputable section
variable {G : GateLibrary} {n : ℕ}

/-- Operator contraction follows from actual gate unitarity, not a premise
supplied by a hypothetical clean synthesis routine. -/
theorem norm_operator_le_one (u : NativeBlock G n) : ‖u.operator‖ ≤ 1 := by
  rw [← toCleanWord_block]
  exact CleanWord.norm_block_le_one _

/-- One common scalar for this particular word. Different words may have
unrelated phases, all retained through product and repetition. -/
def Approximates (u : NativeBlock G n) (V : Operator (Bits n)) (ε : ℝ) : Prop :=
  ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖u.operator - ζ • V‖ ≤ ε

@[simp] theorem toCleanWord_approximates (u : NativeBlock G n) (V : Operator (Bits n)) (ε : ℝ) :
    (toCleanWord u).Approximates V ε ↔ u.Approximates V ε := by
  simp only [CleanWord.Approximates, toCleanWord_block, Approximates]

/-- Product order in the operator algebra; chronology remains reversed. -/
def mul (u v : NativeBlock G n) : NativeBlock G n := v.thenFresh u

@[simp] theorem mul_operator (u v : NativeBlock G n) :
    (u.mul v).operator = u.operator * v.operator := thenFresh_operator v u

@[simp] theorem mul_length (u v : NativeBlock G n) :
    (u.mul v).length = u.length + v.length := by simp [mul, Nat.add_comm]

@[simp] theorem mul_auxiliary (u v : NativeBlock G n) :
    (u.mul v).auxiliary = u.auxiliary + v.auxiliary := by simp [mul, Nat.add_comm]

@[simp] theorem mul_calls (u v : NativeBlock G n) (g : Fin G.size) :
    calls g (u.mul v).circuit = calls g u.circuit + calls g v.circuit := by
  exact (thenFresh_calls v u g).trans (Nat.add_comm _ _)

theorem Approximates.mul {u v : NativeBlock G n} {V W : Operator (Bits n)} {ε η : ℝ}
    (hu : u.Approximates V ε) (hv : v.Approximates W η) (hW : ‖W‖ ≤ 1) :
    (u.mul v).Approximates (V * W) (ε + η) := by
  obtain ⟨ζ, hζ, he⟩ := hu
  obtain ⟨ξ, hξ, hf⟩ := hv
  refine ⟨ζ * ξ, by simp [hζ, hξ], ?_⟩
  rw [mul_operator]
  exact (phased_product_error _ _ _ _ u.norm_operator_le_one hW ζ ξ hξ).trans (add_le_add he hf)

theorem Approximates.repeatFresh {u : NativeBlock G n} {V : Operator (Bits n)} {ε : ℝ}
    (hu : u.Approximates V ε) (hV : ‖V‖ ≤ 1) (r : ℕ) :
    (u.repeatFresh r).Approximates (V ^ r) ((r : ℝ) * ε) := by
  obtain ⟨ζ, hζ, he⟩ := hu
  refine ⟨ζ ^ r, by simp [norm_pow, hζ], ?_⟩
  rw [repeatFresh_operator]
  exact (phased_power_error _ _ u.norm_operator_le_one hV ζ hζ r).trans
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg r))

/-- Actual positive native Lie-product word with fresh registers per call. -/
def sumWord (u v : NativeBlock G n) (r : ℕ) : NativeBlock G n := (u.mul v).repeatFresh r

@[simp] theorem sumWord_length (u v : NativeBlock G n) (r : ℕ) :
    (sumWord u v r).length = r * (u.length + v.length) := by simp [sumWord]

@[simp] theorem sumWord_auxiliary (u v : NativeBlock G n) (r : ℕ) :
    (sumWord u v r).auxiliary = r * (u.auxiliary + v.auxiliary) := by simp [sumWord]

@[simp] theorem sumWord_calls (u v : NativeBlock G n) (g : Fin G.size) (r : ℕ) :
    calls g (sumWord u v r).circuit = r * (calls g u.circuit + calls g v.circuit) := by
  simp [sumWord]

/-- Same exact endpoint as the analytically checked sum construction. -/
theorem sumWord_operator (u v : NativeBlock G n) (r : ℕ) :
    (sumWord u v r).operator = (AdmissibleLieClosure.sumWord (toCleanWord u) (toCleanWord v) r).block := by
  simp [sumWord, AdmissibleLieClosure.sumWord]

/-- Phase-aware sum closure whose conclusion contains an actual positive
native circuit, with no transport or endpoint-factorization premise. -/
theorem sumWord_error (A B : Operator (Bits n))
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (hB : B ∈ skewAdjoint (Operator (Bits n)))
    (t : ℝ) (r : ℕ) (hr : 0 < r) (hsmall : |t| * (‖A‖ + ‖B‖) ≤ (r : ℝ))
    (u v : NativeBlock G n) (ε η : ℝ)
    (hu : u.Approximates (NormedSpace.exp ((t / r) • A)) ε)
    (hv : v.Approximates (NormedSpace.exp ((t / r) • B)) η) :
    (sumWord u v r).Approximates (NormedSpace.exp (t • (A + B)))
      ((r : ℝ) * (ε + η) + 3 * t ^ 2 * (‖A‖ + ‖B‖) ^ 2 / r) := by
  have h := AdmissibleLieClosure.sumWord_error A B hA hB t r hr hsmall (toCleanWord u) (toCleanWord v)
    ε η ((toCleanWord_approximates _ _ _).mpr hu) ((toCleanWord_approximates _ _ _).mpr hv)
  simpa only [Approximates, sumWord_operator, CleanWord.Approximates] using h

/-- Negative-time blocks are supplied independently. No adjoint or control
of any phase-ambiguous clean endpoint is introduced by this constructor. -/
def commutatorWord (u v uminus vminus : NativeBlock G n) : NativeBlock G n :=
  ((u.mul v).mul uminus).mul vminus

@[simp] theorem commutatorWord_length (u v um vm : NativeBlock G n) :
    (commutatorWord u v um vm).length = u.length + v.length + um.length + vm.length := by
  simp [commutatorWord]

@[simp] theorem commutatorWord_auxiliary (u v um vm : NativeBlock G n) :
    (commutatorWord u v um vm).auxiliary = u.auxiliary + v.auxiliary + um.auxiliary + vm.auxiliary := by
  simp [commutatorWord]

@[simp] theorem commutatorWord_calls (u v um vm : NativeBlock G n) (g : Fin G.size) :
    calls g (commutatorWord u v um vm).circuit =
      calls g u.circuit + calls g v.circuit + calls g um.circuit + calls g vm.circuit := by
  simp [commutatorWord]

theorem commutatorWord_operator (u v um vm : NativeBlock G n) :
    (commutatorWord u v um vm).operator =
      (AdmissibleLieClosure.commutatorWord (toCleanWord u) (toCleanWord v) (toCleanWord um) (toCleanWord vm)).block := by
  simp [commutatorWord, AdmissibleLieClosure.commutatorWord]

/-- Signed bracket orientation changes only the order of the four supplied
positive native words. Each one is still called exactly `r` times. -/
def signedBracketWord (u v um vm : NativeBlock G n) (t : ℝ) (r : ℕ) : NativeBlock G n :=
  (if 0 ≤ t then commutatorWord u v um vm else commutatorWord v u vm um).repeatFresh r

@[simp] theorem signedBracketWord_length (u v um vm : NativeBlock G n) (t : ℝ) (r : ℕ) :
    (signedBracketWord u v um vm t r).length = r * (u.length + v.length + um.length + vm.length) := by
  unfold signedBracketWord
  split <;> simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

@[simp] theorem signedBracketWord_auxiliary (u v um vm : NativeBlock G n) (t : ℝ) (r : ℕ) :
    (signedBracketWord u v um vm t r).auxiliary =
      r * (u.auxiliary + v.auxiliary + um.auxiliary + vm.auxiliary) := by
  unfold signedBracketWord
  split <;> simp [Nat.add_comm, Nat.add_left_comm]

@[simp] theorem signedBracketWord_calls (u v um vm : NativeBlock G n) (g : Fin G.size) (t : ℝ) (r : ℕ) :
    calls g (signedBracketWord u v um vm t r).circuit =
      r * (calls g u.circuit + calls g v.circuit + calls g um.circuit + calls g vm.circuit) := by
  by_cases ht : 0 ≤ t
  · have he : signedBracketWord u v um vm t r = (commutatorWord u v um vm).repeatFresh r := by
      unfold signedBracketWord
      rw [ite_eq_left ht]
    exact (congrArg (fun w : NativeBlock G n => calls g w.circuit) he).trans
      ((repeatFresh_calls (commutatorWord u v um vm) g r).trans
        (congrArg (r * ·) (commutatorWord_calls u v um vm g)))
  · have he : signedBracketWord u v um vm t r = (commutatorWord v u vm um).repeatFresh r := by
      unfold signedBracketWord
      rw [ite_eq_right ht]
    have h := (congrArg (fun w : NativeBlock G n => calls g w.circuit) he).trans
      ((repeatFresh_calls (commutatorWord v u vm um) g r).trans
        (congrArg (r * ·) (commutatorWord_calls v u vm um g)))
    apply h.trans
    congr 1
    omega

theorem signedBracketWord_operator (u v um vm : NativeBlock G n) (t : ℝ) (r : ℕ) :
    (signedBracketWord u v um vm t r).operator =
      (AdmissibleLieClosure.signedBracketWord (toCleanWord u) (toCleanWord v) (toCleanWord um) (toCleanWord vm) t r).block := by
  unfold signedBracketWord AdmissibleLieClosure.signedBracketWord
  split <;> simp only [repeatFresh_operator, CleanWord.repeat_block, commutatorWord_operator]

/-- Quantitative Lie-bracket closure for literal positive native lists and
both signs of target time; all four global phases remain existential. -/
theorem signedBracketWord_error (A B : Operator (Bits n))
    (hA : A ∈ skewAdjoint (Operator (Bits n))) (hB : B ∈ skewAdjoint (Operator (Bits n)))
    (t : ℝ) (r : ℕ) (hr : 0 < r)
    (hlarge : 4 * |t| * (‖A‖ + ‖B‖) ^ 2 ≤ (r : ℝ))
    (u v um vm : NativeBlock G n) (ε : ℝ)
    (hu : u.Approximates (NormedSpace.exp (Real.sqrt (|t| / r) • A)) ε)
    (hv : v.Approximates (NormedSpace.exp (Real.sqrt (|t| / r) • B)) ε)
    (hum : um.Approximates (NormedSpace.exp ((-Real.sqrt (|t| / r)) • A)) ε)
    (hvm : vm.Approximates (NormedSpace.exp ((-Real.sqrt (|t| / r)) • B)) ε) :
    (signedBracketWord u v um vm t r).Approximates (NormedSpace.exp (t • bracket A B))
      (4 * (r : ℝ) * ε + 14 * |t| * Real.sqrt |t| * (‖A‖ + ‖B‖) ^ 3 / Real.sqrt r) := by
  have h := AdmissibleLieClosure.signedBracketWord_error A B hA hB t r hr hlarge
    (toCleanWord u) (toCleanWord v) (toCleanWord um) (toCleanWord vm) ε
    ((toCleanWord_approximates _ _ _).mpr hu) ((toCleanWord_approximates _ _ _).mpr hv)
    ((toCleanWord_approximates _ _ _).mpr hum) ((toCleanWord_approximates _ _ _).mpr hvm)
  simpa only [Approximates, signedBracketWord_operator, CleanWord.Approximates] using h

end
end AdditiveDichotomyRebuild.NativeFreshAncillaComposition.NativeBlock
