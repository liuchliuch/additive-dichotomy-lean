import AdditiveDichotomyRebuild.NativeInversePlacement

/-!
# Elimination of formal inverses from actual chronological native words

Signed gates occur only in the input. `substitute` returns the existing
`Circuit G n`, hence uses only original library gates on their original
ordered placements. The full-register operator error telescopes with no
ambient-dimension loss. Uniform exponent choices are made at native arity.
-/

namespace AdditiveDichotomyRebuild.PositiveWordSubstitution

open GateSemantics PositiveNativeInverseApproximation NativeInversePlacement
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- A formal adjoint is permitted only in the input language. -/
structure SignedApplication (G : GateLibrary) (n : ℕ) where
  application : GateApplication G n
  inverse : Bool

/-- Literal matrices, including their scalar phases. -/
def SignedApplication.matrix {G : GateLibrary} {n : ℕ}
    (a : SignedApplication G n) : QubitMatrix n :=
  if a.inverse then a.application.matrix.conjTranspose else a.application.matrix

abbrev SignedWord (G : GateLibrary) (n : ℕ) := List (SignedApplication G n)

/-- As in `GateSemantics.evaluate`, the first listed gate acts first. -/
def evaluateSigned {G : GateLibrary} {n : ℕ} : SignedWord G n → QubitMatrix n
  | [] => 1
  | a :: w => evaluateSigned w * a.matrix

theorem SignedApplication.isUnitary {G : GateLibrary} {n : ℕ}
    (a : SignedApplication G n) : IsUnitary a.matrix := by
  have h := a.application.isUnitary
  unfold SignedApplication.matrix
  split
  · exact ⟨by simpa using h.2, by simpa using h.1⟩
  · exact h

theorem evaluateSigned_isUnitary {G : GateLibrary} {n : ℕ}
    (w : SignedWord G n) : IsUnitary (evaluateSigned w) := by
  induction w with
  | nil => exact isUnitary_one
  | cons a w ih => exact ih.mul a.isUnitary

/-- Each inverse is replaced by repetitions of that same actual application.
A forward occurrence stays unchanged. There are no inverse output gates. -/
def replacement {G : GateLibrary} {n : ℕ} (q : Fin G.size → ℕ)
    (a : SignedApplication G n) : Circuit G n :=
  if a.inverse then List.replicate (q a.application.gate) a.application
  else [a.application]

/-- Concatenate replacement blocks without changing their chronology. -/
def substitute {G : GateLibrary} {n : ℕ} (q : Fin G.size → ℕ) :
    SignedWord G n → Circuit G n
  | [] => []
  | a :: w => replacement q a ++ substitute q w

/-- Exact description length, counting multiplicity at every input occurrence. -/
theorem substitute_length {G : GateLibrary} {n : ℕ} (q : Fin G.size → ℕ)
    (w : SignedWord G n) :
    (substitute q w).length =
      (w.map (fun a => if a.inverse then q a.application.gate else 1)).sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      simp only [substitute, List.length_append, ih, List.map_cons, List.sum_cons]
      congr 1
      unfold replacement
      split <;> simp

/-- No new placement, wire or library gate is introduced by substitution. -/
theorem mem_substitute {G : GateLibrary} {n : ℕ} (q : Fin G.size → ℕ)
    (w : SignedWord G n) {b : GateApplication G n} (hb : b ∈ substitute q w) :
    ∃ a ∈ w, b = a.application := by
  induction w with
  | nil => simp [substitute] at hb
  | cons a w ih =>
      simp only [substitute, List.mem_append] at hb
      rcases hb with hb | hb
      · refine ⟨a, by simp, ?_⟩
        unfold replacement at hb
        split at hb
        · exact (List.mem_replicate.mp hb).2
        · simpa using hb
      · obtain ⟨a', ha', he⟩ := ih hb
        exact ⟨a', by simp [ha'], he⟩

/-- A uniform block-length bound gives a literal output-list bound. -/
theorem substitute_length_le {G : GateLibrary} {n : ℕ}
    (q : Fin G.size → ℕ) {B : ℕ} (hB : 1 ≤ B) (hq : ∀ g, q g ≤ B)
    (w : SignedWord G n) : (substitute q w).length ≤ w.length * B := by
  induction w with
  | nil => simp [substitute]
  | cons a w ih =>
      have hb : (replacement q a).length ≤ B := by
        unfold replacement
        split
        · simpa using hq a.application.gate
        · simpa using hB
      simp only [substitute, List.length_append, List.length_cons]
      calc
        (replacement q a).length + (substitute q w).length ≤ B + w.length * B :=
          Nat.add_le_add hb ih
        _ = (w.length + 1) * B := by ring

/-- Positive replacement powers do not erase input occurrences. -/
theorem substitute_length_ge {G : GateLibrary} {n : ℕ}
    (q : Fin G.size → ℕ) (hq : ∀ g, 0 < q g) (w : SignedWord G n) :
    w.length ≤ (substitute q w).length := by
  induction w with
  | nil => simp [substitute]
  | cons a w ih =>
      have hb : 1 ≤ (replacement q a).length := by
        unfold replacement
        split
        · simpa using Nat.succ_le_of_lt (hq a.application.gate)
        · simp
      simp only [List.length_cons, substitute, List.length_append]
      omega

/-- The telescoping step uses exact unitary invariance of the genuine
Euclidean operator norm on both sides, rather than an entrywise bound. -/
theorem norm_mul_sub_mul_le {n : ℕ} {A B C D : QubitMatrix n}
    (hB : IsUnitary B) (hC : IsUnitary C) :
    ‖A * B - C * D‖ ≤ ‖A - C‖ + ‖B - D‖ := by
  have he : A * B - C * D = (A - C) * B + C * (B - D) := by
    noncomm_ring
  rw [he]
  calc
    ‖(A - C) * B + C * (B - D)‖ ≤ ‖(A - C) * B‖ + ‖C * (B - D)‖ :=
      norm_add_le _ _
    _ = ‖A - C‖ + ‖B - D‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ (Unitary.mem_iff.mpr hB),
        CStarRing.norm_mem_unitary_mul _ (Unitary.mem_iff.mpr hC)]

/-- Actual whole-word operator telescoping. Only local inverse errors are
premises; forward gates are exact. The resulting bound is `length * δ`. -/
theorem substitute_error_le {G : GateLibrary} {n : ℕ}
    (q : Fin G.size → ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (herr : ∀ (g : Fin G.size) (p : Placement (G.arity g) n),
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
        (evaluate (List.replicate (q g) (⟨g, p⟩ : GateApplication G n)) -
          (place p (G.matrix g)).conjTranspose)‖ ≤ δ)
    (w : SignedWord G n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
      (evaluate (substitute q w) - evaluateSigned w)‖ ≤ w.length * δ := by
  change ‖evaluate (substitute q w) - evaluateSigned w‖ ≤ _
  induction w with
  | nil => simp [substitute, evaluateSigned]
  | cons a w ih =>
      have ha : ‖evaluate (replacement q a) - a.matrix‖ ≤ δ := by
        rcases a with ⟨⟨g, p⟩, inv⟩
        cases inv
        · simpa [replacement, SignedApplication.matrix] using hδ
        · have h := herr g p
          rw [Matrix.l2_opNorm_toEuclideanCLM] at h
          simpa [replacement, SignedApplication.matrix, GateApplication.matrix] using h
      simp only [substitute, evaluate_append, evaluateSigned, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      calc
        ‖evaluate (substitute q w) * evaluate (replacement q a) -
            evaluateSigned w * a.matrix‖ ≤
            ‖evaluate (substitute q w) - evaluateSigned w‖ +
              ‖evaluate (replacement q a) - a.matrix‖ :=
          norm_mul_sub_mul_le (evaluate_isUnitary _) (evaluateSigned_isUnitary _)
        _ ≤ w.length * δ + δ := add_le_add ih ha
        _ = ((w.length : ℝ) + 1) * δ := by ring

/-- One choice for the entire finite library precedes every ambient width,
placement, and word. Its only dimension parameters are native arities. -/
theorem exists_uniform_inverse_choices (G : GateLibrary) (r : ℕ) (hr : 0 < r) :
    ∃ q : Fin G.size → ℕ, ∀ g,
      0 < q g ∧ q g < inversePolynomialConstant (Bits (G.arity g)) *
        r ^ (2 * Fintype.card (Bits (G.arity g)) ^ 2) ∧
      ∀ (n : ℕ) (p : Placement (G.arity g) n),
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
          (evaluate (List.replicate (q g) (⟨g, p⟩ : GateApplication G n)) -
            (place p (G.matrix g)).conjTranspose)‖ < (1 / (r : ℝ)) / 2 := by
  exact Classical.axiomOfChoice (fun g => exists_uniform_native_inverse_reciprocal G g r hr)

/-- A positive coefficient depending only on the fixed finite native library. -/
def libraryConstant (G : GateLibrary) : ℕ :=
  1 + Finset.univ.sup (fun g => inversePolynomialConstant (Bits (G.arity g)))

/-- A degree depending only on native dimensions, never on register width. -/
def libraryDegree (G : GateLibrary) : ℕ :=
  Finset.univ.sup (fun g => 2 * Fintype.card (Bits (G.arity g)) ^ 2)

theorem libraryConstant_pos (G : GateLibrary) : 0 < libraryConstant G := by
  unfold libraryConstant
  omega

/-- All per-generator polynomials are bounded by a single fixed-library
polynomial. This includes the empty library. -/
theorem native_polynomial_le_library (G : GateLibrary) (g : Fin G.size)
    {s : ℕ} (hs : 1 ≤ s) :
    inversePolynomialConstant (Bits (G.arity g)) *
        s ^ (2 * Fintype.card (Bits (G.arity g)) ^ 2) ≤
      libraryConstant G * s ^ libraryDegree G := by
  have hc : inversePolynomialConstant (Bits (G.arity g)) ≤ libraryConstant G := by
    have h := Finset.le_sup (f := fun g => inversePolynomialConstant (Bits (G.arity g)))
      (Finset.mem_univ g)
    unfold libraryConstant
    omega
  have hd : 2 * Fintype.card (Bits (G.arity g)) ^ 2 ≤ libraryDegree G := by
    unfold libraryDegree
    exact Finset.le_sup (f := fun g : Fin G.size =>
      2 * Fintype.card (Bits (G.arity g)) ^ 2) (Finset.mem_univ g)
  exact Nat.mul_le_mul hc (pow_le_pow_right₀ hs hd)

/-- Quantitative positive compilation of every signed word up to a selected
length. Exponents are chosen once before width and word. Output is an actual
native circuit, its length is polynomial in `L` and `r`, and its entire
operator is strictly within `1/(2r)` of the literal signed-word operator.
No search implementation or classical bit-runtime is asserted. -/
theorem exists_uniform_positive_compiler (G : GateLibrary) (L r : ℕ) (hr : 0 < r) :
    ∃ q : Fin G.size → ℕ, (∀ g, 0 < q g) ∧
      ∀ (n : ℕ) (w : SignedWord G n), w.length ≤ L →
        (substitute q w).length ≤
          w.length * libraryConstant G * (((L + 1) * r) ^ libraryDegree G) ∧
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
          (evaluate (substitute q w) - evaluateSigned w)‖ < (1 / (r : ℝ)) / 2 := by
  let s := (L + 1) * r
  have hs : 0 < s := Nat.mul_pos (by omega) hr
  obtain ⟨q, hq⟩ := exists_uniform_inverse_choices G s hs
  refine ⟨q, fun g => (hq g).1, ?_⟩
  intro n w hw
  constructor
  · have hB : 1 ≤ libraryConstant G * s ^ libraryDegree G :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt
        (Nat.mul_pos (libraryConstant_pos G) (pow_pos hs _)))
    have hb : ∀ g, q g ≤ libraryConstant G * s ^ libraryDegree G := fun g =>
      (hq g).2.1.le.trans (native_polynomial_le_library G g hs)
    simpa only [s, Nat.mul_assoc] using substitute_length_le q hB hb w
  · have he := substitute_error_le q (δ := (1 / (s : ℝ)) / 2) (by positivity)
      (fun g p => ((hq g).2.2 n p).le) w
    apply he.trans_lt
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hw' : (w.length : ℝ) < (L : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hw
    have hsr : (s : ℝ) = ((L : ℝ) + 1) * (r : ℝ) := by simp [s]
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have heq : (w.length : ℝ) * (1 / (s : ℝ) / 2) * 2 = (w.length : ℝ) / s := by ring
    rw [heq]
    apply (div_lt_div_iff₀ hs' hr').mpr
    rw [hsr]
    nlinarith

/-- Specialize the uniform compiler to an explicit input word. The output is
not an existential abstract matrix: it is a list of original applications. -/
theorem exists_positive_circuit (G : GateLibrary) {n : ℕ}
    (w : SignedWord G n) (r : ℕ) (hr : 0 < r) :
    ∃ c : Circuit G n,
      c.length ≤ w.length * libraryConstant G *
        (((w.length + 1) * r) ^ libraryDegree G) ∧
      (∀ b ∈ c, ∃ a ∈ w, b = a.application) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
        (evaluate c - evaluateSigned w)‖ < (1 / (r : ℝ)) / 2 := by
  obtain ⟨q, _, hq⟩ := exists_uniform_positive_compiler G w.length r hr
  obtain ⟨hlen, herr⟩ := hq n w le_rfl
  exact ⟨substitute q w, hlen, fun _ hb => mem_substitute q w hb, herr⟩

/-- A complete computational matrix entry is bounded by the genuine
Euclidean operator norm, with constant one at every width. -/
theorem entry_norm_le_operator_norm {n : ℕ} (U : QubitMatrix n) (x y : Bits n) :
    ‖U y x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n) U‖ := by
  let e : EuclideanSpace ℂ (Bits n) := PiLp.single 2 x (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  have hentry : (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n) U e) y = U y x := by
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [e]
  calc
    ‖U y x‖ = ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n) U e) y‖ := congrArg norm hentry.symm
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n) U e‖ := PiLp.norm_apply_le _ y
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n) U‖ * ‖e‖ := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n) U).le_opNorm e
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n) U‖ := by rw [he, mul_one]

/-- Full complex amplitudes, their moduli, and their squared moduli at
complete input/output strings. No partial endpoint sum or normalization
factor occurs, and the matrices' scalar phases are not identified. -/
theorem complete_endpoint_error_le {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) (w : SignedWord G n) (x y : Bits n) :
    let E := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
      (evaluate c - evaluateSigned w)‖
    ‖amplitude c x y - evaluateSigned w y x‖ ≤ E ∧
      |modulus c x y - ‖evaluateSigned w y x‖| ≤ E ∧
      |probability c x y - ‖evaluateSigned w y x‖ ^ 2| ≤ 2 * E := by
  dsimp only
  have hamp := entry_norm_le_operator_norm (evaluate c - evaluateSigned w) x y
  change ‖amplitude c x y - evaluateSigned w y x‖ ≤ _ at hamp
  have hmod := (abs_norm_sub_norm_le (amplitude c x y) (evaluateSigned w y x)).trans hamp
  change |modulus c x y - ‖evaluateSigned w y x‖| ≤ _ at hmod
  refine ⟨hamp, hmod, ?_⟩
  have ha := modulus_le_one c x y
  have hb := (evaluateSigned_isUnitary w).entry_norm_le_one x y
  have ha0 := modulus_nonneg c x y
  have hb0 := norm_nonneg (evaluateSigned w y x)
  calc
    |probability c x y - ‖evaluateSigned w y x‖ ^ 2| =
        |modulus c x y - ‖evaluateSigned w y x‖| *
          (modulus c x y + ‖evaluateSigned w y x‖) := by
      rw [probability_eq_modulus_sq, ← abs_of_nonneg (add_nonneg ha0 hb0), ← abs_mul]
      congr 1
      ring
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
          (evaluate c - evaluateSigned w)‖ * 2 :=
      mul_le_mul hmod (by linarith) (by positivity) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- End-to-end positive-word substitution with a literal circuit, polynomial
length, unchanged native placements, full operator accuracy, and simultaneous
accuracy for every complete pair of endpoints. -/
theorem exists_positive_circuit_complete_endpoints (G : GateLibrary) {n : ℕ}
    (w : SignedWord G n) (r : ℕ) (hr : 0 < r) :
    ∃ c : Circuit G n,
      c.length ≤ w.length * libraryConstant G *
        (((w.length + 1) * r) ^ libraryDegree G) ∧
      (∀ b ∈ c, ∃ a ∈ w, b = a.application) ∧
      IsUnitary (evaluate c) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
        (evaluate c - evaluateSigned w)‖ < (1 / (r : ℝ)) / 2 ∧
      ∀ x y : Bits n,
        ‖amplitude c x y - evaluateSigned w y x‖ < (1 / (r : ℝ)) / 2 ∧
        |modulus c x y - ‖evaluateSigned w y x‖| < (1 / (r : ℝ)) / 2 ∧
        |probability c x y - ‖evaluateSigned w y x‖ ^ 2| < 1 / (r : ℝ) := by
  obtain ⟨c, hlen, hmem, herr⟩ := exists_positive_circuit G w r hr
  refine ⟨c, hlen, hmem, evaluate_isUnitary c, herr, ?_⟩
  intro x y
  obtain ⟨hamp, hmod, hprob⟩ := complete_endpoint_error_le c w x y
  exact ⟨hamp.trans_lt herr, hmod.trans_lt herr, by linarith⟩

/-- Real-tolerance form. The rounded inverse-accuracy parameter is explicit;
for a fixed native library the displayed length is polynomial in the input
word length and in `ceil(1/ε) + 1`. -/
theorem exists_positive_circuit_tolerance (G : GateLibrary) {n : ℕ}
    (w : SignedWord G n) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Circuit G n,
      c.length ≤ w.length * libraryConstant G *
        (((w.length + 1) * (⌈1 / ε⌉₊ + 1)) ^ libraryDegree G) ∧
      (∀ b ∈ c, ∃ a ∈ w, b = a.application) ∧
      IsUnitary (evaluate c) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
        (evaluate c - evaluateSigned w)‖ < ε / 2 ∧
      ∀ x y : Bits n,
        ‖amplitude c x y - evaluateSigned w y x‖ < ε / 2 ∧
        |modulus c x y - ‖evaluateSigned w y x‖| < ε / 2 ∧
        |probability c x y - ‖evaluateSigned w y x‖ ^ 2| < ε := by
  let r := ⌈1 / ε⌉₊ + 1
  have hr : 0 < r := by dsimp [r]; omega
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hlarge : 1 / ε < (r : ℝ) := by
    have h := Nat.le_ceil (1 / ε)
    dsimp [r]
    push_cast
    linarith
  have hsmall : 1 / (r : ℝ) < ε := by
    apply (div_lt_iff₀ hr').mpr
    have h := (div_lt_iff₀ hε).mp hlarge
    nlinarith
  obtain ⟨c, hlen, hmem, hu, herr, hep⟩ :=
    exists_positive_circuit_complete_endpoints G w r hr
  refine ⟨c, hlen, hmem, hu, by linarith, ?_⟩
  intro x y
  obtain ⟨ha, hm, hp⟩ := hep x y
  exact ⟨by linarith, by linarith, hp.trans hsmall⟩

end
end AdditiveDichotomyRebuild.PositiveWordSubstitution
