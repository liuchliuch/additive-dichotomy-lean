import AdditiveDichotomyRebuild.NativeFiniteUnaryLift
import AdditiveDichotomyRebuild.NativeAlgebraicCliffordFramePolynomialDescent

/-! Finiteness of the determinant-one native polynomial zero set forces
the entries of its actual special-unitary lifts to be algebraic. -/
namespace AdditiveDichotomyRebuild.NativeFiniteUnaryLift

open GateSemantics ProjectiveTower UnarySymmetryGroups UnaryCharacterExactification
open ReplicaTensorEquations InvertibleUnarySolutions SingularUnarySolutions
open NativeDeterminantNormalization TensorFrameReflection TensorSquareReduction HomogeneousRayReflection
open NativeAlgebraicCliffordFramePolynomialDescent MvPolynomial
open CollectiveConservation (AlgebraicMatrix)
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- Adjoin an inverse for the product of picked coordinate gaps. A
point outside the finite algebraic zero set would then force a new
algebraic point outside the same set by polynomial descent. -/
theorem algebraic_of_finite_common_zeros {σ I : Type*} [Finite σ]
    (P : I → MvPolynomial σ ComplexAlgebraic)
    (hf : Set.Finite {x : σ → ℂ | ∀ i, aeval x (P i) = 0})
    (x : σ → ℂ) (hx : ∀ i, aeval x (P i) = 0) : ∀ s, IsAlgebraic ℚ (x s) := by
  classical
  by_contra hn
  let A : Set (σ → ℂ) := {y | (∀ i, aeval y (P i) = 0) ∧ ∀ s, IsAlgebraic ℚ (y s)}
  have hA : A.Finite := hf.subset (fun _ hy => hy.1)
  let : Fintype A := hA.fintype
  have hGap (y : A) : ∃ s, x s ≠ y.val s := by
    by_contra! hall
    exact hn ((funext hall : x = y.val).symm ▸ y.property.2)
  choose gap hgap using hGap
  let c (y : A) : ComplexAlgebraic :=
    ⟨y.val (gap y), mem_algebraicClosure_iff.mpr (y.property.2 (gap y))⟩
  let D : MvPolynomial (Option σ) ComplexAlgebraic :=
    ∏ y : A, (X (some (gap y)) - C (c y))
  have hD (z : Option σ → ℂ) :
      aeval z D = ∏ y : A, (z (some (gap y)) - y.val (gap y)) := by
    simp only [D,map_prod,map_sub,aeval_X,aeval_C,IntermediateField.algebraMap_apply] <;> rfl
  let a : ℂ := ∏ y : A, (x (gap y) - y.val (gap y))
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun y _ => sub_ne_zero.mpr (hgap y))
  let x' : Option σ → ℂ := fun
    | some s => x s
    | none => a⁻¹
  let Q : Option I → MvPolynomial (Option σ) ComplexAlgebraic := fun
    | some i => rename some (P i)
    | none => X none * D - 1
  have hx' : ∀ i, aeval x' (Q i) = 0 := by
    rintro (_ | i)
    · change aeval x' (X none*D-1) = 0
      rw [map_sub,map_mul,map_one,aeval_X,hD]
      change a⁻¹*a-1 = 0
      exact sub_eq_zero.mpr (inv_mul_cancel₀ ha)
    · change aeval x' (rename some (P i)) = 0
      rw [aeval_rename]
      exact hx i
  obtain ⟨z,hz,hQ⟩ := complex_algebraic_point Q x' hx'
  have hzP (i : I) : aeval (fun s => z (some s)) (P i) = 0 := by
    have he : aeval z (rename some (P i)) = 0 := hQ (some i)
    rwa [aeval_rename] at he
  let y : A := ⟨fun s => z (some s),hzP,fun s => hz (some s)⟩
  have hzero : aeval z D = 0 := by
    rw [hD]
    apply Finset.prod_eq_zero (Finset.mem_univ y)
    exact sub_self _
  have hb : aeval z (X none*D-1) = 0 := hQ none
  rw [map_sub,map_mul,map_one,hzero,mul_zero,zero_sub] at hb
  exact neg_ne_zero.mpr one_ne_zero hb

section Actual

private abbrev UnaryVariable := Bits 1 × Bits 1
private abbrev UnaryPolynomial := MvPolynomial UnaryVariable ComplexAlgebraic

private def matrixAt (x : UnaryVariable → ℂ) : LocalMatrix 1 := fun i j => x (i,j)

private def gateCoefficient (G : GateLibrary) (g : Fin G.size)
    (y x : SiteBits (G.arity g) 1) : ComplexAlgebraic :=
  ⟨replicated 1 (G.matrix g) y x, mem_algebraicClosure_iff.mpr (by
    rw [replicated_apply,Fin.prod_univ_one]
    exact G.algebraic g _ _)⟩

private def entryPolynomial {n : ℕ} (y x : SiteBits n 1) : UnaryPolynomial :=
  ∏ i : Fin n, X (y i,x i)

private def nativePolynomial (G : GateLibrary) (e : EquationIndex G 1) : UnaryPolynomial :=
  (∑ z : SiteBits (G.arity e.1) 1, C (gateCoefficient G e.1 e.2.1 z) * entryPolynomial z e.2.2) -
  (∑ z : SiteBits (G.arity e.1) 1, entryPolynomial e.2.1 z * C (gateCoefficient G e.1 z e.2.2))

private theorem eval_nativePolynomial (G : GateLibrary) (x : UnaryVariable → ℂ)
    (e : EquationIndex G 1) : aeval x (nativePolynomial G e) = tensorEquation G 1 e (matrixAt x) := by
  simp [nativePolynomial,gateCoefficient,entryPolynomial,aeval_C,IntermediateField.algebraMap_apply,
    tensorEquation,localResidual,Matrix.mul_apply,homogeneous,matrixTensorPower,matrixAt]

private def determinantPolynomial : UnaryPolynomial :=
  X (bitsOneEquiv.symm 0,bitsOneEquiv.symm 0) *
    X (bitsOneEquiv.symm 1,bitsOneEquiv.symm 1) -
  X (bitsOneEquiv.symm 0,bitsOneEquiv.symm 1) *
    X (bitsOneEquiv.symm 1,bitsOneEquiv.symm 0) - 1

private theorem eval_determinantPolynomial (x : UnaryVariable → ℂ) :
    aeval x determinantPolynomial = (matrixAt x).det - 1 := by
  have hdet : (matrixAt x).det =
      x (bitsOneEquiv.symm 0,bitsOneEquiv.symm 0) *
        x (bitsOneEquiv.symm 1,bitsOneEquiv.symm 1) -
      x (bitsOneEquiv.symm 0,bitsOneEquiv.symm 1) *
        x (bitsOneEquiv.symm 1,bitsOneEquiv.symm 0) := by
    rw [← Matrix.det_reindex_self bitsOneEquiv (matrixAt x),Matrix.det_fin_two]
    rfl
  rw [hdet]
  simp [determinantPolynomial]

private def liftPolynomial (G : GateLibrary) : Option (EquationIndex G 1) → UnaryPolynomial
  | some e => nativePolynomial G e
  | none => determinantPolynomial

private def liftCoordinates (G : GateLibrary) (A : lift G) : UnaryVariable → ℂ :=
  fun p => encodeUnaryMatrix (matrix A.val) p.1 p.2

/-- Every invertible exact native solution with determinant one is a
literal member of the existing lift. -/
private theorem determinant_one_solution_in_lift {G : GateLibrary}
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (x : UnaryVariable → ℂ) (hN : NativeTensorEquations G 1 (matrixAt x))
    (hdet : (matrixAt x).det = 1) : x ∈ Set.range (liftCoordinates G) := by
  have hu : IsUnit (matrixAt x) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [hdet]; exact isUnit_one)
  obtain ⟨c,hc,u,hK,he⟩ := (residual_invertible_native_iff_scalar_K hf hm (matrixAt x)).mp ⟨hu,hN⟩
  have hmat : matrixAt x = encodeUnaryMatrix (c • matrix u) := by
    rw [he] <;> rfl
  have hedet : (c • matrix u).det = 1 := by
    rw [hmat] at hdet
    change (Matrix.reindex bitsOneEquiv.symm bitsOneEquiv.symm (c • matrix u)).det = 1 at hdet
    rw [Matrix.det_reindex_self] at hdet
    exact hdet
  have hcNorm : ‖c‖ = 1 := by
    have he : ‖c‖^2 = (1 : ℝ)^2 := by
      have hScalarDet : c^2 * (matrix u).det = 1 := by
        rw [Matrix.det_smul] at hedet
        simpa only [Bit,Fintype.card_fin] using hedet
      have hnorm := congrArg norm hScalarDet
      rw [norm_mul,norm_pow,unitary_det_norm (matrix_unitary u),mul_one,norm_one] at hnorm
      simpa only [one_pow] using hnorm
    exact (pow_left_inj₀ (norm_nonneg c) zero_le_one (by decide : (2:ℕ) ≠ 0)).mp he
  let A := ofFrame ⟨c • matrix u,unitary_smul_of_norm_one (matrix_unitary u) hcNorm⟩
  have hproj : projectivize A = projectivize u :=
    ((projectivize_eq_iff u A).mpr ⟨c,hc,rfl⟩).symm
  have hA : A ∈ lift G := by
    refine ⟨hedet,?_⟩
    change projectivize A ∈ H G
    rw [hproj]
    exact K_le_H G hK
  refine ⟨⟨A,hA⟩,?_⟩
  funext p
  exact congrArg (fun M : LocalMatrix 1 => M p.1 p.2) hmat.symm

private theorem liftPolynomial_finite_zero_set {G : GateLibrary}
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G) :
    Set.Finite {x : UnaryVariable → ℂ | ∀ i, aeval x (liftPolynomial G i) = 0} := by
  let : Finite (lift G) := residual_lift_finite hf hm
  apply (Set.finite_range (liftCoordinates G)).subset
  intro x hx
  apply determinant_one_solution_in_lift hf hm x
  · apply (nativeTensorEquations_iff_coordinates G 1 (matrixAt x)).2
    intro e
    have he : aeval x (nativePolynomial G e) = 0 := hx (some e)
    rwa [eval_nativePolynomial] at he
  · have hdet : aeval x determinantPolynomial = 0 := hx none
    rw [eval_determinantPolynomial] at hdet
    exact sub_eq_zero.mp hdet

/-- Every representative of the actual determinant-one lift of the
finite exact unary symmetry group has algebraic complex entries. -/
theorem lift_entries_algebraic {G : GateLibrary}
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (A : lift G) : AlgebraicMatrix (matrix A.val) := by
  have hN : NativeTensorEquations G 1 (matrixAt (liftCoordinates G A)) :=
    (exactUnarySymmetry_iff_native G (toFrame A.val)).mp (lift_exactUnarySymmetry hexact A)
  have hdet : (matrixAt (liftCoordinates G A)).det = 1 := by
    change (Matrix.reindex bitsOneEquiv.symm bitsOneEquiv.symm (matrix A.val)).det = 1
    rw [Matrix.det_reindex_self]
    exact A.property.1
  have hZero : ∀ i, aeval (liftCoordinates G A) (liftPolynomial G i) = 0 := by
    rintro (_ | i)
    · change aeval (liftCoordinates G A) determinantPolynomial = 0
      rw [eval_determinantPolynomial,hdet,sub_self]
    · change aeval (liftCoordinates G A) (nativePolynomial G i) = 0
      rw [eval_nativePolynomial]
      exact (nativeTensorEquations_iff_coordinates G 1 _).mp hN i
  have hAlg := algebraic_of_finite_common_zeros (liftPolynomial G)
    (liftPolynomial_finite_zero_set hf hm) (liftCoordinates G A) hZero
  intro i j
  simpa [liftCoordinates,encodeUnaryMatrix,TensorMonomialReflection.reindex] using
    hAlg (bitsOneEquiv.symm i,bitsOneEquiv.symm j)

end Actual
end
end AdditiveDichotomyRebuild.NativeFiniteUnaryLift
