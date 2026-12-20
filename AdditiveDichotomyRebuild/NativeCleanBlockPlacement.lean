import AdditiveDichotomyRebuild.NativePolynomialCleanControl

/-!
# Literal ordered placement of actual native clean blocks

Data wires use the specified injection, in its given order; all auxiliary
wires are assigned a fresh trailing register. Every original positive native
letter, every complete auxiliary endpoint bit, and every complex phase are
retained. Word length, auxiliary count, and per-native-gate calls are exact.
The resulting polynomial clean-generator closure is a mathematical family
statement, not an efficient classical bit-runtime or the main dichotomy.
-/

namespace AdditiveDichotomyRebuild.NativeCleanBlockPlacement

open GateSemantics WeakCompressionBounds NativeFreshAncillaComposition
  NativePolynomialCleanControl NativeInversePlacement

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Place the ordered data register and keep the full auxiliary register on
fresh trailing wires. -/
def blockWires {k n : ℕ} (p : Placement k n) (a : ℕ) :
    Placement (k + a) (n + a) where
  toFun := Fin.append (fun i => Fin.castAdd a (p i)) (Fin.natAdd n)
  inj' := by
    intro i j hij
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at hij
    · rename_i i j
      have he : p i = p j := Fin.castAdd_inj.mp hij
      exact congrArg (Fin.castAdd a) (p.injective he)
    · rename_i i j
      have h := congrArg Fin.val hij
      have hp := (p i).isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    · rename_i i j
      have h := congrArg Fin.val hij
      have hp := (p j).isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    · exact congrArg (Fin.natAdd k) ((Fin.natAdd_inj n).mp hij)

@[simp] theorem blockWires_data {k n a : ℕ} (p : Placement k n) (i : Fin k) :
    blockWires p a (Fin.castAdd a i) = Fin.castAdd a (p i) := by
  simp [blockWires]

@[simp] theorem blockWires_auxiliary {k n a : ℕ} (p : Placement k n) (j : Fin a) :
    blockWires p a (Fin.natAdd k j) = Fin.natAdd n j := by
  simp [blockWires]

@[simp] theorem restrict_blockWires {k n a : ℕ} (p : Placement k n)
    (x : Bits n) (v : Bits a) :
    restrict (blockWires p a) (Fin.append x v) = Fin.append (restrict p x) v := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
    simp [restrict]

/-- The only spectators are unoccupied data wires. All auxiliary endpoint
bits remain explicit and are not projected away or normalized. -/
theorem agreeOff_blockWires {k n a : ℕ} (p : Placement k n)
    (y x : Bits n) (b v : Bits a) :
    AgreeOff (blockWires p a) (Fin.append y b) (Fin.append x v) ↔ AgreeOff p y x := by
  constructor
  · intro h w hw
    have hout : Fin.castAdd a w ∉ Set.range (blockWires p a) := by
      rintro ⟨i, hi⟩
      induction i using Fin.addCases with
      | left i =>
        exact hw ⟨i, by simpa only [blockWires_data, Fin.castAdd_inj] using hi⟩
      | right j =>
        have he := congrArg Fin.val hi
        simp only [blockWires_auxiliary, Fin.val_natAdd, Fin.val_castAdd] at he
        have hw' := w.isLt
        omega
    simpa using h _ hout
  · intro h w hw
    induction w using Fin.addCases with
    | left w =>
      have hout : w ∉ Set.range p := by
        rintro ⟨i, rfl⟩
        exact hw ⟨Fin.castAdd a i, blockWires_data p i⟩
      simpa using h w hout
    | right j => exact False.elim (hw ⟨Fin.natAdd k j, blockWires_auxiliary p j⟩)

/-- An actual positive native circuit with exactly the original auxiliary
input and output strings. -/
def placeBlock {G : GateLibrary} {k n : ℕ} (p : Placement k n)
    (u : NativeBlock G k) : NativeBlock G n where
  auxiliary := u.auxiliary
  circuit := transportCircuit (blockWires p u.auxiliary) u.circuit
  input := u.input
  output := u.output

@[simp] theorem placeBlock_auxiliary {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (u : NativeBlock G k) :
    (placeBlock p u).auxiliary = u.auxiliary := rfl

@[simp] theorem placeBlock_input {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (u : NativeBlock G k) : (placeBlock p u).input = u.input := rfl

@[simp] theorem placeBlock_output {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (u : NativeBlock G k) : (placeBlock p u).output = u.output := rfl

@[simp] theorem placeBlock_length {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (u : NativeBlock G k) : (placeBlock p u).length = u.length :=
  transportCircuit_length _ _

@[simp] theorem placeBlock_calls {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (u : NativeBlock G k) (g : Fin G.size) :
    calls g (placeBlock p u).circuit = calls g u.circuit := calls_transportCircuit _ _ _

/-- The exact full-register native circuit matrix, before any endpoint is
selected, is the literal placement along the data-plus-auxiliary injection. -/
theorem placeBlock_evaluate {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (u : NativeBlock G k) :
    evaluate (placeBlock p u).circuit = place (blockWires p u.auxiliary) (evaluate u.circuit) :=
  evaluate_transportCircuit _ _

/-- Exact placed endpoint matrix, including its complete complex phase. -/
@[simp] theorem placeBlock_block {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (u : NativeBlock G k) :
    (placeBlock p u).block = place p u.block := by
  classical
  ext y x
  unfold NativeBlock.block
  simp only [endpointMatrix, splitMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    bitsEquiv_symm_apply, placeBlock_evaluate, placeBlock_input, placeBlock_output]
  simp only [place, agreeOff_blockWires, restrict_blockWires]
  rfl

/-- Exact equality in the actual Euclidean operator algebra. -/
@[simp] theorem placeBlock_operator {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (u : NativeBlock G k) :
    (placeBlock p u).operator = Matrix.toEuclideanCLM (𝕜 := ℂ) (place p u.block) := by
  simp only [NativeBlock.operator, placeBlock_block]

/-- Unital complex star-algebra map for literal ordered placement. -/
def placementStarAlgHom {k n : ℕ} (p : Placement k n) :
    QubitMatrix k →⋆ₐ[ℂ] QubitMatrix n where
  toFun := place p
  map_zero' := place_zero p
  map_one' := place_one p
  map_add' := place_add p
  map_mul' := place_mul p
  commutes' z := by simp only [Algebra.algebraMap_eq_smul_one, place_smul, place_one]
  map_star' A := (place_conjTranspose p A).symm

/-- The same placement acting on operators, obtained through the actual
matrix/operator equivalence rather than a separate realization oracle. -/
def operatorPlacement {k n : ℕ} (p : Placement k n) :
    Operator (Bits k) →⋆ₐ[ℂ] Operator (Bits n) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).toStarAlgHom.comp
    ((placementStarAlgHom p).comp (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm.toStarAlgHom)

@[simp] theorem operatorPlacement_matrix {k n : ℕ} (p : Placement k n) (A : QubitMatrix k) :
    operatorPlacement p (Matrix.toEuclideanCLM (𝕜 := ℂ) A) = Matrix.toEuclideanCLM (𝕜 := ℂ) (place p A) := by
  simp [operatorPlacement, placementStarAlgHom]

/-- Exact preservation of the Euclidean operator norm at every ambient width. -/
theorem operatorPlacement_norm {k n : ℕ} (p : Placement k n) (A : Operator (Bits k)) :
    ‖operatorPlacement p A‖ = ‖A‖ := by
  obtain ⟨M, rfl⟩ := (Matrix.toEuclideanCLM (𝕜 := ℂ)).surjective A
  change ‖operatorPlacement p (Matrix.toEuclideanCLM (𝕜 := ℂ) M)‖ =
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖
  rw [operatorPlacement_matrix, norm_place]

@[simp] theorem operatorPlacement_real_smul {k n : ℕ} (p : Placement k n)
    (t : ℝ) (A : Operator (Bits k)) : operatorPlacement p (t • A) = t • operatorPlacement p A := by
  exact (operatorPlacement p).toAlgHom.map_smul_of_tower t A

set_option synthInstance.maxHeartbeats 100000 in
/-- The full exponential is transported exactly, without a scalar quotient. -/
theorem operatorPlacement_exp {k n : ℕ} (p : Placement k n) (A : Operator (Bits k)) :
    operatorPlacement p (NormedSpace.exp A) = NormedSpace.exp (operatorPlacement p A) := by
  haveI : CompleteSpace (Hilbert (Bits k)) := inferInstance
  haveI : CompleteSpace (Hilbert (Bits n)) := inferInstance
  haveI : CompleteSpace (Operator (Bits k)) := inferInstance
  letI : NormedAlgebra ℚ (Operator (Bits k)) := .restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Operator (Bits n)) := .restrictScalars ℚ ℂ _
  have hc : Continuous (operatorPlacement p) :=
    ((operatorPlacement p).toAlgHom.toLinearMap.mkContinuous 1 (by
      intro x
      change ‖operatorPlacement p x‖ ≤ 1 * ‖x‖
      rw [operatorPlacement_norm, one_mul])).continuous
  exact NormedSpace.map_exp (operatorPlacement p) hc A

/-- Skew-adjointness follows from the concrete star homomorphism. -/
theorem operatorPlacement_skewAdjoint {k n : ℕ} (p : Placement k n) (A : Operator (Bits k))
    (hA : A ∈ skewAdjoint (Operator (Bits k))) :
    operatorPlacement p A ∈ skewAdjoint (Operator (Bits n)) := by
  change star A = -A at hA
  change star (operatorPlacement p A) = - operatorPlacement p A
  rw [← map_star, hA, map_neg]

/-- One global comparison phase is retained, with exactly the same error. -/
theorem placeBlock_approximates {G : GateLibrary} {k n : ℕ} (p : Placement k n)
    (u : NativeBlock G k) (A : Operator (Bits k)) (ε : ℝ)
    (h : u.Approximates A ε) : (placeBlock p u).Approximates (operatorPlacement p A) ε := by
  obtain ⟨ζ, hζ, he⟩ := h
  refine ⟨ζ, hζ, ?_⟩
  have hu : (placeBlock p u).operator = operatorPlacement p u.operator := by
    simp only [NativeBlock.operator, operatorPlacement_matrix, placeBlock_block]
  rw [hu, ← map_smul, ← map_sub, operatorPlacement_norm]
  exact he

/-- Ordered placement leaves both polynomial resource bounds unchanged. -/
theorem polynomial_native_family_place {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (A : Operator (Bits k)) (T : ℝ) (C d : ℕ)
    (h : PolynomialNativeCleanFamily G A T C d) :
    PolynomialNativeCleanFamily G (operatorPlacement p A) T C d := by
  intro t ht r hr
  obtain ⟨u, hu, hl, ha⟩ := h t ht r hr
  refine ⟨placeBlock p u, ?_, by simpa using hl, by simpa using ha⟩
  have he := placeBlock_approximates p u (NormedSpace.exp (t • A)) _ hu
  simpa only [operatorPlacement_exp, operatorPlacement_real_smul] using he

/-- Polynomial native clean generation is closed under every literal
ordered placement. This preserves actual native lists and complete endpoints. -/
theorem polynomial_native_place {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) (A : QubitMatrix k)
    (h : PolynomialNativeCleanGenerator G (Matrix.toEuclideanCLM (𝕜 := ℂ) A)) :
    PolynomialNativeCleanGenerator G (Matrix.toEuclideanCLM (𝕜 := ℂ) (place p A)) := by
  rw [← operatorPlacement_matrix]
  refine ⟨operatorPlacement_skewAdjoint p _ h.1, ?_⟩
  intro T hT
  obtain ⟨C, d, hF⟩ := h.2 T hT
  exact ⟨C, d, polynomial_native_family_place p _ T C d hF⟩

end
end AdditiveDichotomyRebuild.NativeCleanBlockPlacement
