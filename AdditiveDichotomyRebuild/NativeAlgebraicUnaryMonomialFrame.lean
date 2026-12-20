import AdditiveDichotomyRebuild.NativeAlgebraicMonomialAxisEquations
import AdditiveDichotomyRebuild.NoncommutingUnaryNativeControl

/-! # Algebraic common frames from actual signed native axis transport

A single real linear kernel descent simultaneously preserves the signs of
all native local-axis equations. Normalizing that algebraic axis and using
the explicit Bloch eigenframe produces algebraic entries. For libraries
whose gates have at most one port, the signs are derived internally from
the original common monomial condition.
-/
namespace AdditiveDichotomyRebuild.NativeAlgebraicUnaryMonomialFrame
open GateSemantics CommonUnaryFrame GlobalCommonDiagonal
open OneSitePauliAlgebra hiding UnaryMatrix
open OneAxisNormalizerMonomial UnaryAxisDiagonalNormalizer CollectiveConservation
open NativeFrameTowerTransport NativeAlgebraicMonomialAxisEquations
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev NativePort (G : GateLibrary) := Σ g : Fin G.size, Fin (G.arity g)
abbrev SignedEquationIndex (G : GateLibrary) :=
  Σ p : NativePort G, Bits (G.arity p.1) × Bits (G.arity p.1) × Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

def signedTransportLinear (G : GateLibrary) (ε : NativePort G → Bool) (p : NativePort G) :
    UnaryMatrix →ₗ[ℝ] QubitMatrix (G.arity p.1) :=
  (conjugationLinear (G.matrix p.1)).comp (AxisLineNormalization.siteLinear p.2) -
    sign (ε p) • AxisLineNormalization.siteLinear p.2

def signedEquationLinear (G : GateLibrary) (ε : NativePort G → Bool)
    (e : SignedEquationIndex G) : UnaryMatrix →ₗ[ℝ] ℝ :=
  (entryComponent e.2.1 e.2.2.1 e.2.2.2).comp (signedTransportLinear G ε e.1)

def signedCoefficient (G : GateLibrary) (ε : NativePort G → Bool)
    (e : SignedEquationIndex G) (a : Fin 3) : ℝ :=
  signedEquationLinear G ε e (pauliBasis a)

theorem signedCoefficient_algebraic (G : GateLibrary) (ε : NativePort G → Bool)
    (e : SignedEquationIndex G) (a : Fin 3) : IsAlgebraic ℚ (signedCoefficient G ε e a) := by
  have hi := siteOperator_algebraic e.1.2 (pauliBasis_algebraic a)
  have hs : AlgebraicMatrix (G.matrix e.1.1).conjTranspose := fun x y =>
    CollectiveConservation.algebraic_star (G.algebraic e.1.1 y x)
  have hc := (AlgebraicMatrix.mul (G.algebraic e.1.1) hi).mul hs
  have hsign : AlgebraicMatrix (sign (ε e.1) • siteOperator e.1.2 (pauliBasis a)) := by
    intro x y
    cases ε e.1 <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true,
      neg_smul, one_smul, Matrix.neg_apply]
    · exact (hi x y).neg
    · exact hi x y
  have he := (hc.sub hsign) e.2.1 e.2.2.1
  cases hb : e.2.2.2
  · simpa only [signedCoefficient, signedEquationLinear, signedTransportLinear,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, entryComponent,
      LinearMap.coe_mk, AddHom.coe_mk, realComponent, hb, Bool.false_eq_true, ite_false,
      conjugationLinear, AxisLineNormalization.siteLinear] using algebraic_re he
  · simpa only [signedCoefficient, signedEquationLinear, signedTransportLinear,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, entryComponent,
      LinearMap.coe_mk, AddHom.coe_mk, realComponent, hb, ite_true,
      conjugationLinear, AxisLineNormalization.siteLinear] using algebraic_im he

theorem signed_equations_zero_iff (G : GateLibrary) (ε : NativePort G → Bool) (N : UnaryMatrix) :
    (∀ e, signedEquationLinear G ε e N = 0) ↔ ∀ p, signedTransportLinear G ε p N = 0 := by
  constructor
  · intro he p
    ext x y
    apply Complex.ext
    · exact he ⟨p, x, y, false⟩
    · exact he ⟨p, x, y, true⟩
  · intro h e
    change entryComponent e.2.1 e.2.2.1 e.2.2.2 (signedTransportLinear G ε e.1 N) = 0
    rw [h, map_zero]

/-- The real signs are selected from actual matrix equalities. A single
algebraic kernel vector satisfies all the selected equations at once. -/
theorem exists_algebraic_frame_of_signed_axis (G : GateLibrary) {N : UnaryMatrix}
    (hN : IsUnaryAxis N)
    (htransport : ∀ g (i : Fin (G.arity g)),
      G.matrix g * siteOperator i N * (G.matrix g).conjTranspose = siteOperator i N ∨
      G.matrix g * siteOperator i N * (G.matrix g).conjTranspose = -siteOperator i N) :
    ∃ V : UnaryFrame, AlgebraicFrame V ∧
      ∀ g, IsMonomialUnitary (inFrame V (G.matrix g)) := by
  have hsign : ∀ p : NativePort G, ∃ b : Bool,
      G.matrix p.1 * siteOperator p.2 N * (G.matrix p.1).conjTranspose =
        sign b • siteOperator p.2 N := by
    intro p
    rcases htransport p.1 p.2 with h | h
    · exact ⟨true, by simpa [sign] using h⟩
    · exact ⟨false, by simpa [sign] using h⟩
  choose ε hε using hsign
  have hzero : ∀ p, signedTransportLinear G ε p N = 0 := fun p => sub_eq_zero.mpr (hε p)
  obtain ⟨u, hu, rfl⟩ := (isUnaryAxis_iff N).mp hN
  let v := coordinatesTo u
  have hv : v ≠ 0 := by
    intro hz
    have he := (coordinatesOf_eq_zero_iff v).mpr hz
    change u = zeroCoordinates at he
    rw [he] at hu
    norm_num [normSq, dot, zeroCoordinates] at hu
  have hexpand (e : SignedEquationIndex G) (w : Fin 3 → ℝ) :
      signedEquationLinear G ε e (axis (coordinatesOf w)) = ∑ a, signedCoefficient G ε e a * w a := by
    rw [pauli_expansion, map_sum]
    simp only [map_smul, smul_eq_mul, signedCoefficient, mul_comm]
  have hk : ∀ e, ∑ a, signedCoefficient G ε e a * v a = 0 := by
    intro e
    rw [← hexpand]
    exact (signed_equations_zero_iff G ε (axis u)).mpr hzero e
  obtain ⟨w, hw, hwa, hwk⟩ := real_kernel_descent (signedCoefficient G ε)
    (signedCoefficient_algebraic G ε) v hv hk
  let z := coordinatesOf w
  have hz : z ≠ zeroCoordinates := fun h => hw ((coordinatesOf_eq_zero_iff w).mp h)
  have hza : AlgebraicCoordinates z := ⟨hwa 0, hwa 1, hwa 2⟩
  have hwzero : ∀ p, signedTransportLinear G ε p (axis z) = 0 := by
    apply (signed_equations_zero_iff G ε _).mp
    intro e
    rw [hexpand]
    exact hwk e
  have hnzero : ∀ p, signedTransportLinear G ε p (axis (normalizedCoordinates z)) = 0 := by
    intro p
    rw [normalizedCoordinates, axis_scale, ← AxisLineNormalization.real_smul_unary_eq,
      map_smul, hwzero, smul_zero]
  obtain ⟨V, hVa, hVN⟩ := exists_algebraic_axis_frame (normSq_normalized hz) hza.normalized
  refine ⟨V, hVa, ?_⟩
  intro g
  apply monomial_inFrame_of_forward_axis_diagonal V hVN (G.unitary g)
  intro i
  have he := sub_eq_zero.mp (hnzero ⟨g, i⟩)
  change G.matrix g * siteOperator i (axis (normalizedCoordinates z)) * (G.matrix g).conjTranspose =
    sign (ε ⟨g, i⟩) • siteOperator i (axis (normalizedCoordinates z)) at he
  rw [he]
  have hs : inFrame V (sign (ε ⟨g, i⟩) • siteOperator i (axis (normalizedCoordinates z))) =
      sign (ε ⟨g, i⟩) • zPauli i := by
    simp only [inFrame, mul_smul_comm, smul_mul_assoc]
    congr 1
    exact (inFrame_siteOperator V i _).trans (by rw [hVN, siteOperator_pauliZ])
  rw [hs]
  intro x y hxy
  simp [zPauli, hxy]

open NoncommutingUnaryNativeControl

theorem unaryMatrixEquiv_site (N : UnaryMatrix) : unaryMatrixEquiv N = siteOperator (0 : Fin 1) N := by
  ext x y
  rw [unaryMatrixEquiv_apply, siteOperator_apply]
  have he : (fun k : PortLocalAxisGeometry.OtherPort (0 : Fin 1) => x k.val) =
      (fun k : PortLocalAxisGeometry.OtherPort (0 : Fin 1) => y k.val) := by
    funext k
    exact False.elim (k.property (Subsingleton.elim _ _))
  simp only [he, ite_true]

theorem conjugate_isUnaryAxis {U N : UnaryMatrix} (hU : IsUnitary U) (hN : IsUnaryAxis N) :
    IsUnaryAxis (U * N * U.conjTranspose) := by
  refine ⟨?_, ?_, ?_⟩
  · change (U * N * U.conjTranspose).conjTranspose = _
    have hNH : N.conjTranspose = N := hN.1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hNH, mul_assoc]
  · rw [Matrix.trace_mul_cycle, hU.1, one_mul]
    exact hN.2.1
  · calc
      _ = U * N * (U.conjTranspose * U) * N * U.conjTranspose := by noncomm_ring
      _ = U * (N * N) * U.conjTranspose := by rw [hU.1]; simp [mul_assoc]
      _ = 1 := by rw [hN.2.2]; simpa using hU.2

/-- In genuine one-qubit dimension, commuting axes force the two actual
signs. These signs are conclusions of the source commutation equations. -/
theorem unary_axisCommuting_signed {U : QubitMatrix 1} (hU : IsUnitary U)
    {N : UnaryMatrix} (hN : IsUnaryAxis N) (hc : AxisCommuting U N) :
    U * siteOperator (0 : Fin 1) N * U.conjTranspose = siteOperator (0 : Fin 1) N ∨
    U * siteOperator (0 : Fin 1) N * U.conjTranspose = -siteOperator (0 : Fin 1) N := by
  let A := unaryMatrixEquiv.symm U
  have hA : IsUnitary A := by
    constructor
    · change star (unaryMatrixEquiv.symm U) * unaryMatrixEquiv.symm U = 1
      have he := congrArg unaryMatrixEquiv.symm hU.1
      change unaryMatrixEquiv.symm (star U * U) = unaryMatrixEquiv.symm 1 at he
      simpa only [map_mul, map_star, map_one] using he
    · change unaryMatrixEquiv.symm U * star (unaryMatrixEquiv.symm U) = 1
      have he := congrArg unaryMatrixEquiv.symm hU.2
      change unaryMatrixEquiv.symm (U * star U) = unaryMatrixEquiv.symm 1 at he
      simpa only [map_mul, map_star, map_one] using he
  have he := hc 0 0
  rw [← unaryMatrixEquiv_site] at he
  have he' := congrArg unaryMatrixEquiv.symm he
  change unaryMatrixEquiv.symm (U * unaryMatrixEquiv N * star U * unaryMatrixEquiv N) =
    unaryMatrixEquiv.symm (unaryMatrixEquiv N * (U * unaryMatrixEquiv N * star U)) at he'
  simp only [map_mul, map_star, StarAlgEquiv.symm_apply_apply] at he'
  have hm : A * N * A.conjTranspose = N ∨ A * N * A.conjTranspose = -N :=
    commuting_unary_axes_eq_or_neg hN (conjugate_isUnaryAxis hA hN) he'.symm
  rcases hm with h | h
  · left
    change U * siteOperator (0 : Fin 1) N * star U = siteOperator (0 : Fin 1) N
    have he := congrArg unaryMatrixEquiv h
    change unaryMatrixEquiv (unaryMatrixEquiv.symm U * N * star (unaryMatrixEquiv.symm U)) =
      unaryMatrixEquiv N at he
    simpa only [map_mul, map_star, StarAlgEquiv.apply_symm_apply, unaryMatrixEquiv_site] using he
  · right
    change U * siteOperator (0 : Fin 1) N * star U = -siteOperator (0 : Fin 1) N
    have he := congrArg unaryMatrixEquiv h
    change unaryMatrixEquiv (unaryMatrixEquiv.symm U * N * star (unaryMatrixEquiv.symm U)) =
      unaryMatrixEquiv (-N) at he
    simpa only [map_mul, map_star, map_neg, StarAlgEquiv.apply_symm_apply, unaryMatrixEquiv_site] using he

/-- Complete algebraic-frame existence for actual native libraries with
at most one port per gate, directly from the original monomial condition. -/
theorem exists_algebraic_monomial_frame_of_arity_le_one (G : GateLibrary)
    (ha : ∀ g, G.arity g ≤ 1) (hG : SatisfiesMonomialCondition G) :
    ∃ V : UnaryFrame, AlgebraicFrame V ∧
      ∀ g, IsMonomialUnitary (inFrame V (G.matrix g)) := by
  obtain ⟨N, hN, hc⟩ := (satisfiesMonomialCondition_iff_axis G).mp hG
  apply exists_algebraic_frame_of_signed_axis G hN
  intro g i
  have he : G.arity g = 1 := by have := i.isLt; have := ha g; omega
  have step (m : ℕ) (hm : m = 1) (U : QubitMatrix m) (hU : IsUnitary U)
      (hcomm : AxisCommuting U N) (j : Fin m) :
      U * siteOperator j N * U.conjTranspose = siteOperator j N ∨
      U * siteOperator j N * U.conjTranspose = -siteOperator j N := by
    subst m
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact unary_axisCommuting_signed hU hN hcomm
  exact step (G.arity g) he (G.matrix g) (G.unitary g) (hc g) i

end
end AdditiveDichotomyRebuild.NativeAlgebraicUnaryMonomialFrame
