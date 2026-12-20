import AdditiveDichotomyRebuild.PositiveNativeInverseApproximation
import AdditiveDichotomyRebuild.PlacementUnitary

/-!
# Uniform approximation of native inverses by positive powers

Ordered placement is an injective complex star-algebra homomorphism
and hence preserves the Euclidean operator norm. For a given accuracy,
one can choose a positive exponent on the native ports alone. The same
power approximates the inverse at every width and ordered placement
with identical error and word length.
-/

namespace AdditiveDichotomyRebuild.NativeInversePlacement

open GateSemantics PositiveNativeInverseApproximation
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- Concrete ordered placement respects complex scalar multiplication. -/
theorem place_smul {k n : ℕ} (p : Placement k n) (z : ℂ) (U : QubitMatrix k) :
    place p (z • U) = z • place p U := by
  classical
  ext y x
  by_cases h : AgreeOff p y x <;> simp [place, h]

/-- The literal placement matrix, bundled only after all algebraic laws have
been proved from its entries. A non-unital bundle is sufficient for isometry;
placement also preserves the identity, by the existing `place_one`. -/
def placementHom {k n : ℕ} (p : Placement k n) :
    QubitMatrix k →⋆ₙₐ[ℂ] QubitMatrix n where
  toFun := place p
  map_zero' := place_zero p
  map_add' := place_add p
  map_mul' := place_mul p
  map_smul' := place_smul p
  map_star' U := (place_conjTranspose p U).symm

/-- Local entries can be recovered in the single spectator fiber with all
unused bits zero. This includes arity zero and arbitrary ordered injections. -/
theorem place_injective {k n : ℕ} (p : Placement k n) :
    Function.Injective (place p) := by
  intro U V h
  ext y x
  let z : Bits n := fun _ => 0
  have hoff : AgreeOff p (fillPlacement p z y) (fillPlacement p z x) :=
    (fillPlacement_agreeOff p z y).trans (fillPlacement_agreeOff p z x).symm
  have he := congrFun (congrFun h (fillPlacement p z y)) (fillPlacement p z x)
  simpa only [place, ite_eq_left hoff, restrict_fillPlacement] using he

set_option backward.isDefEq.respectTransparency false in
/-- Exact operator-norm preservation, not merely an entrywise bound or a
bound with ambient dimension. This is the C*-algebra isometry theorem applied
to the concrete injective placement homomorphism above. -/
theorem norm_place {k n : ℕ} (p : Placement k n) (U : QubitMatrix k) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n) (place p U)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits k) U‖ := by
  change ‖place p U‖ = ‖U‖
  exact NonUnitalStarAlgHom.norm_map (placementHom p) (place_injective p) U

/-- Subtraction is transported by the same actual placement homomorphism. -/
theorem place_sub {k n : ℕ} (p : Placement k n) (U V : QubitMatrix k) :
    place p (U - V) = place p U - place p V :=
  map_sub (placementHom p) U V

/-- Repetition commutes with placement, including the empty word. -/
theorem place_pow {k n : ℕ} (p : Placement k n) (U : QubitMatrix k) (q : ℕ) :
    place p (U ^ q) = (place p U) ^ q := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ, place_mul, ih, pow_succ]

/-- The inverse-approximation error is exactly invariant under every ordered
placement. No unitarity hypothesis is needed for this transport identity. -/
theorem norm_inverse_error_place {k n : ℕ} (p : Placement k n)
    (U : QubitMatrix k) (q : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
      ((place p U) ^ q - (place p U).conjTranspose)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits k)
        (U ^ q - U.conjTranspose)‖ := by
  rw [← place_pow, place_conjTranspose, ← place_sub]
  exact norm_place p _

/-- The native-dimension exponent is selected before the ambient width and
placement. The same exponent and native length bound work at every width. -/
theorem exists_uniform_positive_power_inverse {k : ℕ} (U : QubitMatrix k)
    (hU : U ∈ Matrix.unitaryGroup (Bits k) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ q < inverseLengthBound (Bits k) ε ∧
      ∀ (n : ℕ) (p : Placement k n),
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
          ((place p U) ^ q - (place p U).conjTranspose)‖ < ε / 2 := by
  obtain ⟨q, hq, hb, herr⟩ := exists_positive_power_inverse U hU hε
  refine ⟨q, hq, hb, ?_⟩
  intro n p
  rw [norm_inverse_error_place]
  exact herr

/-- Compiler-facing bridge: one nonempty positive native word, with a local
polynomial length bound, works on every ordered placement in every register.
The approximation is of the entire ambient operator, with no endpoint
projection or ancillary-state condition. -/
theorem exists_uniform_native_inverse_circuit (G : GateLibrary) (g : Fin G.size)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ q < inverseLengthBound (Bits (G.arity g)) ε ∧
      ∀ (n : ℕ) (p : Placement (G.arity g) n),
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
          (evaluate (List.replicate q (⟨g, p⟩ : GateApplication G n)) -
            (place p (G.matrix g)).conjTranspose)‖ < ε / 2 := by
  have hU : G.matrix g ∈ Matrix.unitaryGroup (Bits (G.arity g)) ℂ :=
    Unitary.mem_iff.mpr (G.unitary g)
  obtain ⟨q, hq, hb, herr⟩ := exists_uniform_positive_power_inverse (G.matrix g) hU hε
  refine ⟨q, hq, hb, ?_⟩
  intro n p
  simpa only [evaluate_replicate, GateApplication.matrix] using herr n p

/-- An explicit polynomial in integer inverse accuracy, uniform in ambient
width and placement. Its exponent counts native coordinates only. -/
theorem exists_uniform_native_inverse_reciprocal (G : GateLibrary) (g : Fin G.size)
    (r : ℕ) (hr : 0 < r) :
    ∃ q : ℕ, 0 < q ∧
      q < inversePolynomialConstant (Bits (G.arity g)) *
        r ^ (2 * Fintype.card (Bits (G.arity g)) ^ 2) ∧
      ∀ (n : ℕ) (p : Placement (G.arity g) n),
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n)
          (evaluate (List.replicate q (⟨g, p⟩ : GateApplication G n)) -
            (place p (G.matrix g)).conjTranspose)‖ < (1 / (r : ℝ)) / 2 := by
  have hε : (0 : ℝ) < 1 / (r : ℝ) := by positivity
  obtain ⟨q, hq, hb, herr⟩ := exists_uniform_native_inverse_circuit G g hε
  exact ⟨q, hq, hb.trans_le (inverseLengthBound_reciprocal_le r hr), herr⟩

end
end AdditiveDichotomyRebuild.NativeInversePlacement
