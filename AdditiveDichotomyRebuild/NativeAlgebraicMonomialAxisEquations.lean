import AdditiveDichotomyRebuild.CollectiveAlgebraicFrame
import AdditiveDichotomyRebuild.ProductProjectorTomography
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Actual common monomial frames and finite algebraic quadratic equations

Monomiality is characterized by commutation of each conjugated site axis
with every output site axis. These are quadratic equations in three real
Bloch coordinates, with algebraic coefficients supplied by the native
matrix entries. No real-closed-field solution transfer is assumed here.
-/
namespace AdditiveDichotomyRebuild.NativeAlgebraicMonomialAxisEquations
open GateSemantics CommonUnaryFrame GlobalCommonDiagonal
open OneSitePauliAlgebra hiding UnaryMatrix
open OneAxisNormalizerMonomial UnaryAxisDiagonalNormalizer CollectiveConservation
open TensorFrameReflection ProductProjectorTomography
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem monomial_conjugate_diagonal {n : ℕ} {U D : QubitMatrix n}
    (hU : IsMonomialUnitary U) (hD : IsDiagonal D) :
    IsDiagonal (U * D * U.conjTranspose) := by
  intro y x hyx
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z hz
  rw [mul_diagonal_apply U D hD, Matrix.conjTranspose_apply]
  by_cases hy : U y z = 0
  · simp [hy]
  · have hx : U x z = 0 := by
      by_contra hx
      obtain ⟨w, _, hw⟩ := hU.2.2 z
      exact hyx ((hw y hy).trans (hw x hx).symm)
    simp [hx]

theorem diagonal_commutes_z {n : ℕ} {D : QubitMatrix n}
    (hD : IsDiagonal D) (i : Fin n) : D * zPauli i = zPauli i * D := by
  ext y x
  rw [mul_zPauli_apply, zPauli_mul_apply]
  by_cases h : y = x
  · subst x; exact mul_comm _ _
  · rw [hD y x h]; simp

def AxisCommuting {n : ℕ} (U : QubitMatrix n) (N : UnaryMatrix) : Prop :=
  ∀ i j : Fin n,
    (U * siteOperator i N * U.conjTranspose) * siteOperator j N =
      siteOperator j N * (U * siteOperator i N * U.conjTranspose)

/-- The condition concerns the full tensor diagonal algebra, not only the
smaller span of one-site axes. -/
theorem monomial_inFrame_iff_axisCommuting {n : ℕ}
    (V : UnaryFrame) {N : UnaryMatrix} (hVN : unaryConj V N = pauliZ)
    {U : QubitMatrix n} (hU : IsUnitary U) :
    IsMonomialUnitary (inFrame V U) ↔ AxisCommuting U N := by
  constructor
  · intro hm i j
    apply inFrame_injective V n
    simp only [inFrame_mul, inFrame_siteOperator, hVN, siteOperator_pauliZ,
      inFrame_conjTranspose]
    apply diagonal_commutes_z
    apply monomial_conjugate_diagonal hm
    intro x y hxy
    simp [zPauli, hxy]
  · intro hc
    apply monomial_inFrame_of_forward_axis_diagonal V hVN hU
    intro i
    exact inFrame_diagonal_of_port_commutation V N hVN _ (hc i)

def frameAxis (V : UnaryFrame) : UnaryMatrix := V.matrix * pauliZ * V.matrix.conjTranspose

theorem frameAxis_isUnaryAxis (V : UnaryFrame) : IsUnaryAxis (frameAxis V) := by
  have hz : IsUnaryAxis pauliZ := (isUnaryAxis_iff _).mpr ⟨north, north_normSq, axis_north.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · change (V.matrix * pauliZ * V.matrix.conjTranspose).conjTranspose = _
    have hzH : pauliZ.conjTranspose = pauliZ := hz.1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hzH, frameAxis, mul_assoc]
  · change Matrix.trace (V.matrix * pauliZ * V.matrix.conjTranspose) = 0
    rw [Matrix.trace_mul_cycle, V.unitary.1, one_mul]
    exact hz.2.1
  · change (V.matrix * pauliZ * V.matrix.conjTranspose) *
        (V.matrix * pauliZ * V.matrix.conjTranspose) = 1
    calc
      _ = V.matrix * pauliZ * (V.matrix.conjTranspose * V.matrix) * pauliZ *
        V.matrix.conjTranspose := by noncomm_ring
      _ = V.matrix * (pauliZ * pauliZ) * V.matrix.conjTranspose := by rw [V.unitary.1]; simp [mul_assoc]
      _ = 1 := by rw [hz.2.2]; simpa using V.unitary.2

theorem unaryConj_frameAxis (V : UnaryFrame) : unaryConj V (frameAxis V) = pauliZ := by
  unfold unaryConj frameAxis
  calc
    _ = (V.matrix.conjTranspose * V.matrix) * pauliZ *
      (V.matrix.conjTranspose * V.matrix) := by noncomm_ring
    _ = pauliZ := by rw [V.unitary.1]; simp

def LibraryAxisCommuting (G : GateLibrary) (N : UnaryMatrix) : Prop :=
  ∀ g, AxisCommuting (G.matrix g) N

theorem satisfiesMonomialCondition_iff_axis (G : GateLibrary) :
    SatisfiesMonomialCondition G ↔ ∃ N : UnaryMatrix, IsUnaryAxis N ∧ LibraryAxisCommuting G N := by
  constructor
  · rintro ⟨V, hV⟩
    exact ⟨frameAxis V, frameAxis_isUnaryAxis V, fun g =>
      (monomial_inFrame_iff_axisCommuting V (unaryConj_frameAxis V) (G.unitary g)).mp (hV g)⟩
  · rintro ⟨N, hN, hG⟩
    obtain ⟨V, hV⟩ := exists_axis_frame hN
    exact ⟨V, fun g => (monomial_inFrame_iff_axisCommuting V hV (G.unitary g)).mpr (hG g)⟩

def axisCommutatorBilinear {n : ℕ} (U : QubitMatrix n) (i j : Fin n) :
    UnaryMatrix →ₗ[ℝ] UnaryMatrix →ₗ[ℝ] QubitMatrix n where
  toFun A := {
    toFun B := (conjugationLinear U (AxisLineNormalization.siteLinear i A)) *
      AxisLineNormalization.siteLinear j B - AxisLineNormalization.siteLinear j B *
        (conjugationLinear U (AxisLineNormalization.siteLinear i A))
    map_add' B C := by simp only [map_add, mul_add, add_mul]; abel
    map_smul' c B := by
      simp only [map_smul, mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply] }
  map_add' A B := by
    apply LinearMap.ext
    intro C
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, add_mul, mul_add, LinearMap.add_apply]
    abel
  map_smul' c A := by
    apply LinearMap.ext
    intro B
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_mul_assoc,
      mul_smul_comm, smul_sub, LinearMap.smul_apply, RingHom.id_apply]

abbrev AxisEquationIndex (G : GateLibrary) :=
  Σ g : Fin G.size, Fin (G.arity g) × Fin (G.arity g) ×
    Bits (G.arity g) × Bits (G.arity g) × Bool

def entryComponent {n : ℕ} (x y : Bits n) (b : Bool) : QubitMatrix n →ₗ[ℝ] ℝ where
  toFun M := realComponent b (M x y)
  map_add' M N := by cases b <;> simp [realComponent]
  map_smul' c M := by cases b <;> simp [realComponent]

def equationBilinear (G : GateLibrary) (e : AxisEquationIndex G) :
    UnaryMatrix →ₗ[ℝ] UnaryMatrix →ₗ[ℝ] ℝ :=
  (entryComponent e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2).compRight (S := ℝ) |>.comp
    (axisCommutatorBilinear (G.matrix e.1) e.2.1 e.2.2.1)

def quadraticCoefficient (G : GateLibrary) (e : AxisEquationIndex G) (a b : Fin 3) : ℝ :=
  equationBilinear G e (pauliBasis a) (pauliBasis b)

theorem quadraticCoefficient_algebraic (G : GateLibrary) (e : AxisEquationIndex G)
    (a b : Fin 3) : IsAlgebraic ℚ (quadraticCoefficient G e a b) := by
  have hs : AlgebraicMatrix (G.matrix e.1).conjTranspose := fun x y =>
    algebraic_star (G.algebraic e.1 y x)
  have hi := siteOperator_algebraic e.2.1 (pauliBasis_algebraic a)
  have hj := siteOperator_algebraic e.2.2.1 (pauliBasis_algebraic b)
  have hc := (AlgebraicMatrix.mul (G.algebraic e.1) hi).mul hs
  have he := ((hc.mul hj).sub (hj.mul hc)) e.2.2.2.1 e.2.2.2.2.1
  cases hb : e.2.2.2.2.2
  · simpa only [quadraticCoefficient, equationBilinear, LinearMap.comp_apply,
      LinearMap.compRight_apply, axisCommutatorBilinear, LinearMap.coe_mk, AddHom.coe_mk,
      entryComponent, hb, realComponent, Bool.false_eq_true, ite_false,
      conjugationLinear, AxisLineNormalization.siteLinear] using algebraic_re he
  · simpa only [quadraticCoefficient, equationBilinear, LinearMap.comp_apply,
      LinearMap.compRight_apply, axisCommutatorBilinear, LinearMap.coe_mk, AddHom.coe_mk,
      entryComponent, hb, realComponent, ite_true,
      conjugationLinear, AxisLineNormalization.siteLinear] using algebraic_im he

theorem equation_pauli_quadratic (G : GateLibrary) (e : AxisEquationIndex G)
    (v : Fin 3 → ℝ) :
    equationBilinear G e (axis (coordinatesOf v)) (axis (coordinatesOf v)) =
      ∑ a, ∑ b, quadraticCoefficient G e a b * v a * v b := by
  rw [pauli_expansion]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  unfold quadraticCoefficient
  ring

theorem equations_zero_iff_axisCommuting (G : GateLibrary) (N : UnaryMatrix) :
    (∀ e, equationBilinear G e N N = 0) ↔ LibraryAxisCommuting G N := by
  constructor
  · intro he g i j
    apply sub_eq_zero.mp
    ext x y
    apply Complex.ext
    · exact he ⟨g, i, j, x, y, false⟩
    · exact he ⟨g, i, j, x, y, true⟩
  · intro h e
    have he := sub_eq_zero.mpr (h e.1 e.2.1 e.2.2.1)
    change realComponent e.2.2.2.2.2
      ((G.matrix e.1 * siteOperator e.2.1 N * (G.matrix e.1).conjTranspose *
        siteOperator e.2.2.1 N - siteOperator e.2.2.1 N *
          (G.matrix e.1 * siteOperator e.2.1 N * (G.matrix e.1).conjTranspose))
            e.2.2.2.1 e.2.2.2.2.1) = 0
    rw [he]
    cases e.2.2.2.2.2 <;> rfl

/-- A complete finite real quadratic characterization of the original
common monomial-frame condition, in just three Bloch coordinates. -/
theorem satisfiesMonomialCondition_iff_quadratic (G : GateLibrary) :
    SatisfiesMonomialCondition G ↔ ∃ v : Fin 3 → ℝ,
      normSq (coordinatesOf v) = 1 ∧
      ∀ e : AxisEquationIndex G,
        ∑ a, ∑ b, quadraticCoefficient G e a b * v a * v b = 0 := by
  rw [satisfiesMonomialCondition_iff_axis]
  constructor
  · rintro ⟨N, hN, hG⟩
    obtain ⟨u, hu, rfl⟩ := (isUnaryAxis_iff N).mp hN
    refine ⟨coordinatesTo u, hu, ?_⟩
    intro e
    rw [← equation_pauli_quadratic]
    exact (equations_zero_iff_axisCommuting G (axis u)).mpr hG e
  · rintro ⟨v, hv, he⟩
    refine ⟨axis (coordinatesOf v), (isUnaryAxis_iff _).mpr ⟨_, hv, rfl⟩,
      (equations_zero_iff_axisCommuting G _).mp ?_⟩
    intro e
    rw [equation_pauli_quadratic]
    exact he e

end
end AdditiveDichotomyRebuild.NativeAlgebraicMonomialAxisEquations
