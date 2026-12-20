import AdditiveDichotomyRebuild.AxisLineNormalization
import AdditiveDichotomyRebuild.NumberConservingTower
import AdditiveDichotomyRebuild.NativeFrameTowerTransport

/-!
# Real descent and an algebraic frame for collective conservation

The conserved one-qubit observable may be any nonzero traceless
Hermitian matrix. Applying one coordinate functional over the real
algebraic numbers to the commutation equations produces a nonzero
algebraic solution. Normalizing this solution and using the Bloch
bisector, with a separate case at the south pole, gives a common
algebraic frame in which the native gates conserve excitation number.
-/

namespace AdditiveDichotomyRebuild.CollectiveConservation

open GateSemantics
open OneSitePauliAlgebra hiding UnaryMatrix
open CommonUnaryFrame GlobalCommonDiagonal
open LocalPauliLineClassification
open NumberConservingTower ProjectiveTower
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## Algebraic scalars, with the real/complex distinction retained -/

def realToComplexQ : ℝ →ₐ[ℚ] ℂ where
  toRingHom := Complex.ofRealHom
  commutes' q := by simp

theorem algebraic_ofReal_iff (x : ℝ) :
    IsAlgebraic ℚ (x : ℂ) ↔ IsAlgebraic ℚ x :=
  isAlgebraic_algHom_iff realToComplexQ Complex.ofReal_injective

theorem algebraic_star {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (star z) :=
  IsAlgebraic.algHom FixedNumberField.complexConjQ hz

theorem algebraic_I : IsAlgebraic ℚ Complex.I := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ)).neg

theorem algebraic_re {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ z.re := by
  apply (algebraic_ofReal_iff _).mp
  have he : (z.re : ℂ) = (z + star z) / (1 + 1) := by
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  rw [he]
  rw [div_eq_mul_inv]
  exact (hz.add (algebraic_star hz)).mul (isAlgebraic_one.add isAlgebraic_one).inv

theorem algebraic_im {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ z.im := by
  have he : (-Complex.I * z).re = z.im := by simp
  rw [← he]
  exact algebraic_re (algebraic_I.neg.mul hz)

theorem algebraic_sqrt {x : ℝ} (hx : IsAlgebraic ℚ x) (hpos : 0 ≤ x) :
    IsAlgebraic ℚ (Real.sqrt x) := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  simpa only [Real.sq_sqrt hpos] using hx

theorem algebraic_finset_sum {ι R : Type*} [Field R] [Algebra ℚ R]
    (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, IsAlgebraic ℚ (f i)) :
    IsAlgebraic ℚ (∑ i ∈ s, f i) := by
  apply mem_algebraicClosure_iff.mp
  exact (algebraicClosure ℚ R).sum_mem
    (fun i hi => mem_algebraicClosure_iff.mpr (hf i hi))

def AlgebraicMatrix {ι κ : Type*} (M : Matrix ι κ ℂ) : Prop :=
  ∀ i j, IsAlgebraic ℚ (M i j)

theorem AlgebraicMatrix.mul {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : AlgebraicMatrix A) (hB : AlgebraicMatrix B) :
    AlgebraicMatrix (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact algebraic_finset_sum _ _ (fun k _ => (hA i k).mul (hB k j))

theorem AlgebraicMatrix.sub {ι κ : Type*} {A B : Matrix ι κ ℂ}
    (hA : AlgebraicMatrix A) (hB : AlgebraicMatrix B) :
    AlgebraicMatrix (A - B) := fun i j => (hA i j).sub (hB i j)

/-! ## A genuine descent theorem for homogeneous real equations -/

/-- A nonzero vector in the real kernel of a matrix with real algebraic
entries gives a nonzero kernel vector with real algebraic entries.
The row type need not even be finite. One basis coordinate is used for ALL
rows and columns; applying different functionals would not prove descent. -/
theorem real_kernel_descent {J I : Type*} [Fintype I]
    (A : J → I → ℝ) (hA : ∀ j i, IsAlgebraic ℚ (A j i))
    (v : I → ℝ) (hv : v ≠ 0)
    (hker : ∀ j, ∑ i, A j i * v i = 0) :
    ∃ w : I → ℝ, w ≠ 0 ∧ (∀ i, IsAlgebraic ℚ (w i)) ∧
      ∀ j, ∑ i, A j i * w i = 0 := by
  classical
  let K : IntermediateField ℚ ℝ := algebraicClosure ℚ ℝ
  let b := Module.Basis.ofVectorSpace K ℝ
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    have he : ∀ i, v i = 0 := by simpa only [not_exists, not_not] using h
    apply hv
    funext i
    exact he i
  have hb : b.repr (v i₀) ≠ 0 := by
    intro he
    apply hi₀
    apply b.repr.injective
    simpa using he
  obtain ⟨k, hk⟩ : ∃ k, b.repr (v i₀) k ≠ 0 := by
    by_contra h
    have he : ∀ k, b.repr (v i₀) k = 0 := by
      simpa only [not_exists, not_not] using h
    apply hb
    apply Finsupp.ext
    intro k
    exact he k
  let φ : ℝ →ₗ[K] K := (Finsupp.lapply k).comp b.repr.toLinearMap
  let w : I → ℝ := fun i => (φ (v i) : ℝ)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro hw
    apply hk
    apply Subtype.ext
    exact congrFun hw i₀
  · intro i
    exact mem_algebraicClosure_iff.mp (φ (v i)).property
  · intro j
    let a : I → K := fun i => ⟨A j i, mem_algebraicClosure_iff.mpr (hA j i)⟩
    have hzero : ∑ i, a i • v i = 0 := hker j
    have he := congrArg φ hzero
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at he
    have he' := congrArg (fun t : K => (t : ℝ)) he
    simpa [a, w] using he'

/-! ## The literal native commutation equations -/

def collectiveOperator (h : UnaryMatrix) (n : ℕ) : QubitMatrix n :=
  ∑ i : Fin n, siteOperator i h

def collectiveLinear (n : ℕ) : UnaryMatrix →ₗ[ℝ] QubitMatrix n :=
  ∑ i : Fin n, AxisLineNormalization.siteLinear i

@[simp] theorem collectiveLinear_apply (n : ℕ) (h : UnaryMatrix) :
    collectiveLinear n h = collectiveOperator h n := by
  simp [collectiveLinear, collectiveOperator, AxisLineNormalization.siteLinear]

def LibraryCollectivelyConserves (G : GateLibrary) (h : UnaryMatrix) : Prop :=
  ∀ a, G.matrix a * collectiveOperator h (G.arity a) =
    collectiveOperator h (G.arity a) * G.matrix a

def nativeCommutatorLinear (G : GateLibrary) (a : Fin G.size) :
    UnaryMatrix →ₗ[ℝ] QubitMatrix (G.arity a) where
  toFun h := G.matrix a * collectiveLinear (G.arity a) h -
    collectiveLinear (G.arity a) h * G.matrix a
  map_add' h k := by simp only [map_add, mul_add, add_mul]; abel
  map_smul' c h := by
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply]

abbrev EquationIndex (G : GateLibrary) :=
  Σ a : Fin G.size, Bits (G.arity a) × Bits (G.arity a) × Bool

def realComponent (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

def equationLinear (G : GateLibrary) (e : EquationIndex G) :
    UnaryMatrix →ₗ[ℝ] ℝ where
  toFun h := realComponent e.2.2.2 (nativeCommutatorLinear G e.1 h e.2.1 e.2.2.1)
  map_add' h k := by cases e.2.2.2 <;> simp [realComponent, map_add]
  map_smul' c h := by cases e.2.2.2 <;> simp [realComponent, map_smul]

theorem equations_zero_iff (G : GateLibrary) (h : UnaryMatrix) :
    (∀ e, equationLinear G e h = 0) ↔ LibraryCollectivelyConserves G h := by
  constructor
  · intro he a
    apply sub_eq_zero.mp
    ext y x
    apply Complex.ext
    · simpa [equationLinear, realComponent, nativeCommutatorLinear] using
        he ⟨a, y, x, false⟩
    · simpa [equationLinear, realComponent, nativeCommutatorLinear] using
        he ⟨a, y, x, true⟩
  · intro hh e
    have hz : nativeCommutatorLinear G e.1 h = 0 := by
      change G.matrix e.1 * collectiveLinear (G.arity e.1) h -
        collectiveLinear (G.arity e.1) h * G.matrix e.1 = 0
      rw [collectiveLinear_apply, hh e.1, sub_self]
    change realComponent e.2.2.2
      ((nativeCommutatorLinear G e.1 h) e.2.1 e.2.2.1) = 0
    rw [hz]
    cases e.2.2.2 <;> rfl

def pauliBasis : Fin 3 → UnaryMatrix := ![pauliX, pauliY, pauliZ]

def coordinatesOf (v : Fin 3 → ℝ) : Coordinates := ⟨v 0, v 1, v 2⟩

def coordinatesTo (u : Coordinates) : Fin 3 → ℝ := ![u.x, u.y, u.z]

theorem pauli_expansion (v : Fin 3 → ℝ) :
    axis (coordinatesOf v) = ∑ j : Fin 3, v j • pauliBasis j := by
  rw [axis, matrix_eq_pauli_expansion]
  simp [Fin.sum_univ_succ, pauliBasis, coordinatesOf, add_assoc]

theorem coordinatesOf_eq_zero_iff (v : Fin 3 → ℝ) :
    coordinatesOf v = zeroCoordinates ↔ v = 0 := by
  constructor
  · intro hv
    funext i
    fin_cases i
    · exact congrArg Coordinates.x hv
    · exact congrArg Coordinates.y hv
    · exact congrArg Coordinates.z hv
  · rintro rfl
    rfl

theorem pauliBasis_algebraic (j : Fin 3) : AlgebraicMatrix (pauliBasis j) := by
  intro y x
  fin_cases j <;> fin_cases y <;> fin_cases x <;>
    dsimp [pauliBasis, pauliX, pauliY, pauliZ] <;>
    first | exact isAlgebraic_zero | exact isAlgebraic_one |
      exact (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ)).neg |
      exact algebraic_I | exact algebraic_I.neg

theorem siteOperator_algebraic {n : ℕ} (i : Fin n)
    {h : UnaryMatrix} (hh : AlgebraicMatrix h) :
    AlgebraicMatrix (siteOperator i h) := by
  intro y x
  rw [siteOperator_apply]
  split_ifs
  · exact hh _ _
  · exact isAlgebraic_zero

theorem collectiveOperator_algebraic {h : UnaryMatrix} (hh : AlgebraicMatrix h)
    (n : ℕ) : AlgebraicMatrix (collectiveOperator h n) := by
  intro y x
  simp only [collectiveOperator, Matrix.sum_apply]
  exact algebraic_finset_sum _ _ (fun i _ => siteOperator_algebraic i hh y x)

def commutationCoefficients (G : GateLibrary) : EquationIndex G → Fin 3 → ℝ :=
  fun e j => equationLinear G e (pauliBasis j)

theorem commutationCoefficients_algebraic (G : GateLibrary)
    (e : EquationIndex G) (j : Fin 3) :
    IsAlgebraic ℚ (commutationCoefficients G e j) := by
  have hA := collectiveOperator_algebraic (pauliBasis_algebraic j) (G.arity e.1)
  have hC := ((AlgebraicMatrix.mul (G.algebraic e.1) hA).sub
    (hA.mul (G.algebraic e.1))) e.2.1 e.2.2.1
  cases hb : e.2.2.2
  · simpa [commutationCoefficients, equationLinear, realComponent, hb,
      nativeCommutatorLinear] using algebraic_re hC
  · simpa [commutationCoefficients, equationLinear, realComponent, hb,
      nativeCommutatorLinear] using algebraic_im hC

theorem equation_pauli_expansion (G : GateLibrary) (e : EquationIndex G)
    (v : Fin 3 → ℝ) :
    equationLinear G e (axis (coordinatesOf v)) =
      ∑ j, commutationCoefficients G e j * v j := by
  rw [pauli_expansion, map_sum]
  simp only [map_smul, smul_eq_mul, commutationCoefficients, mul_comm]

/-- The source's real h is used only to witness a nonzero real kernel.
The resulting nonzero vector has algebraic REAL Pauli coordinates. -/
theorem exists_algebraic_conserved_coordinates {G : GateLibrary}
    {h : UnaryMatrix} (hH : Hermitian h) (ht : Matrix.trace h = 0)
    (hne : h ≠ 0) (hc : LibraryCollectivelyConserves G h) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ (∀ j, IsAlgebraic ℚ (v j)) ∧
      LibraryCollectivelyConserves G (axis (coordinatesOf v)) := by
  have hh : h = axis (vectorPart h) := (hermitian_trace_zero_iff hH).mp ht
  let v := coordinatesTo (vectorPart h)
  have hcoord : coordinatesOf v = vectorPart h := by rfl
  have hv : v ≠ 0 := by
    intro he
    apply hne
    rw [hh, ← hcoord, (coordinatesOf_eq_zero_iff v).mpr he]
    exact matrix_zero
  have hk : ∀ e, ∑ j, commutationCoefficients G e j * v j = 0 := by
    intro e
    rw [← equation_pauli_expansion, hcoord, ← hh]
    exact (equations_zero_iff G h).mpr hc e
  obtain ⟨w, hw, hwa, hwk⟩ := real_kernel_descent (commutationCoefficients G)
    (commutationCoefficients_algebraic G) v hv hk
  refine ⟨w, hw, hwa, (equations_zero_iff _ _).mp ?_⟩
  intro e
  rw [equation_pauli_expansion]
  exact hwk e

/-! ## Algebraicity of the explicit orthonormal eigenframe -/

def AlgebraicCoordinates (u : Coordinates) : Prop :=
  IsAlgebraic ℚ u.x ∧ IsAlgebraic ℚ u.y ∧ IsAlgebraic ℚ u.z

theorem AlgebraicCoordinates.scale {u : Coordinates} (hu : AlgebraicCoordinates u)
    {c : ℝ} (hc : IsAlgebraic ℚ c) : AlgebraicCoordinates (scale c u) :=
  ⟨hc.mul hu.1, hc.mul hu.2.1, hc.mul hu.2.2⟩

theorem AlgebraicCoordinates.normSq {u : Coordinates} (hu : AlgebraicCoordinates u) :
    IsAlgebraic ℚ (normSq u) :=
  ((hu.1.mul hu.1).add (hu.2.1.mul hu.2.1)).add (hu.2.2.mul hu.2.2)

theorem AlgebraicCoordinates.normalized {u : Coordinates}
    (hu : AlgebraicCoordinates u) : AlgebraicCoordinates (normalizedCoordinates u) :=
  hu.scale (algebraic_sqrt hu.normSq (normSq_nonneg u)).inv

theorem AlgebraicCoordinates.axis {u : Coordinates} (hu : AlgebraicCoordinates u) :
    AlgebraicMatrix (axis u) := by
  have hx := (algebraic_ofReal_iff u.x).mpr hu.1
  have hy := (algebraic_ofReal_iff u.y).mpr hu.2.1
  have hz := (algebraic_ofReal_iff u.z).mpr hu.2.2
  have hm (x y : ℝ) : Complex.mk x y = (x : ℂ) + (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [OneSitePauliAlgebra.axis, OneSitePauliAlgebra.matrix] <;>
    simp only [zero_add, zero_sub, hm, Complex.ofReal_zero, zero_mul,
      add_zero, Complex.ofReal_neg]
  · exact hz
  · exact hx.add (hy.neg.mul algebraic_I)
  · exact hx.add (hy.mul algebraic_I)
  · exact hz.neg

/-- The actual replacement observable, not merely a vector in an abstract
kernel. It remains nonzero, Hermitian, traceless, and conserves every native
gate simultaneously; all four entries are algebraic. -/
theorem exists_algebraic_conserved_observable {G : GateLibrary}
    {h : UnaryMatrix} (hH : Hermitian h) (ht : Matrix.trace h = 0)
    (hne : h ≠ 0) (hc : LibraryCollectivelyConserves G h) :
    ∃ k : UnaryMatrix, k ≠ 0 ∧ Hermitian k ∧ Matrix.trace k = 0 ∧
      AlgebraicMatrix k ∧ LibraryCollectivelyConserves G k := by
  obtain ⟨v, hv, hva, hvc⟩ := exists_algebraic_conserved_coordinates hH ht hne hc
  refine ⟨axis (coordinatesOf v), ?_, matrix_hermitian _ _, ?_, ?_, hvc⟩
  · intro hz
    exact hv ((coordinatesOf_eq_zero_iff v).mp ((matrix_eq_zero_iff _ _).mp hz).2)
  · simp [axis, matrix_trace]
  · exact (show AlgebraicCoordinates (coordinatesOf v) from
      ⟨hva 0, hva 1, hva 2⟩).axis

/-- This follows the actual constructive frame in CommonUnaryFrame. It
does not infer algebraicity from the existence of an arbitrary unitary. -/
theorem exists_algebraic_axis_frame {u : Coordinates}
    (hu : normSq u = 1) (ha : AlgebraicCoordinates u) :
    ∃ V : UnaryFrame, AlgebraicMatrix V.matrix ∧ unaryConj V (axis u) = pauliZ := by
  by_cases hz : u.z = -1
  · refine ⟨axisFrame east east_normSq, ?_, ?_⟩
    · change AlgebraicMatrix (axis east)
      rw [axis_east]
      exact pauliBasis_algebraic 0
    · apply unaryConj_eq_of_intertwines
      change axis u * axis east = axis east * pauliZ
      simpa only [axis_east] using south_pole_intertwines hu hz
  · let w := normalizedCoordinates (northBisector u)
    have hw : normSq w = 1 := normSq_normalized (northBisector_ne_zero hz)
    have hwa : AlgebraicCoordinates w :=
      (show AlgebraicCoordinates (northBisector u) from
        ⟨ha.1, ha.2.1, ha.2.2.add isAlgebraic_one⟩).normalized
    refine ⟨axisFrame w hw, hwa.axis, ?_⟩
    apply unaryConj_eq_of_intertwines
    exact normalized_northBisector_intertwines hu

/-! ## Conjugating the collective observable really conserves excitation -/

theorem collectiveOperator_smul (c : ℝ) (h : UnaryMatrix) (n : ℕ) :
    collectiveOperator (c • h) n = c • collectiveOperator h n := by
  simpa only [collectiveLinear_apply] using (collectiveLinear n).map_smul c h

theorem conserved_of_scale {G : GateLibrary} {h : UnaryMatrix} {c : ℝ}
    (hc : c ≠ 0) (hh : LibraryCollectivelyConserves G (c • h)) :
    LibraryCollectivelyConserves G h := by
  intro a
  have he := hh a
  rw [collectiveOperator_smul, mul_smul_comm, smul_mul_assoc] at he
  have he' := congrArg (fun M : QubitMatrix (G.arity a) => c⁻¹ • M) he
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using he'

theorem inFrame_collective (V : UnaryFrame) (h : UnaryMatrix) (n : ℕ) :
    inFrame V (collectiveOperator h n) = collectiveOperator (unaryConj V h) n := by
  unfold collectiveOperator
  simp only [inFrame, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => inFrame_siteOperator V i h)

theorem collective_Z_diagonal (n : ℕ) :
    collectiveOperator pauliZ n =
      Matrix.diagonal (fun x : Bits n => (n : ℂ) - 2 * (weight x : ℂ)) := by
  classical
  ext y x
  simp only [collectiveOperator, siteOperator_pauliZ, Matrix.sum_apply]
  by_cases hyx : y = x
  · subst y
    simp only [zPauli, Matrix.diagonal_apply_eq]
    have hb (i : Fin n) : (if x i = 0 then (1 : ℂ) else -1) =
        1 - 2 * ((x i).val : ℂ) := by
      generalize hb : x i = b
      fin_cases b <;> norm_num [hb]
    simp_rw [hb]
    simp [Finset.sum_sub_distrib, Finset.mul_sum, weight, Nat.cast_sum]
  · simp [zPauli, hyx, Matrix.diagonal]

theorem collective_Z_eq_number (n : ℕ) :
    collectiveOperator pauliZ n = (n : ℂ) • (1 : QubitMatrix n) -
      (2 : ℂ) • excitationNumber n := by
  rw [collective_Z_diagonal, excitationNumber_eq_diagonal]
  ext y x
  by_cases hyx : y = x <;> simp [hyx, Matrix.diagonal]

theorem conservesNumber_of_commutes_collective_Z {n : ℕ} {U : QubitMatrix n}
    (h : U * collectiveOperator pauliZ n = collectiveOperator pauliZ n * U) :
    ConservesNumber U := by
  rw [collective_Z_eq_number] at h
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at h
  have he : (2 : ℂ) • (U * excitationNumber n) =
      (2 : ℂ) • (excitationNumber n * U) := sub_right_injective h
  have he' := congrArg (fun M : QubitMatrix n => (2 : ℂ)⁻¹ • M) he
  simpa only [ConservesNumber, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    one_smul] using he'

/-- Arbitrary h supplies an algebraic frame in which EVERY native matrix
commutes with the ACTUAL excitation-number operator. No projective
finiteness is needed until the final number-conservation rigidity step. -/
theorem exists_algebraic_number_frame {G : GateLibrary} {h : UnaryMatrix}
    (hH : Hermitian h) (ht : Matrix.trace h = 0) (hne : h ≠ 0)
    (hc : LibraryCollectivelyConserves G h) :
    ∃ V : UnaryFrame, AlgebraicMatrix V.matrix ∧
      ∀ a, ConservesNumber (inFrame V (G.matrix a)) := by
  obtain ⟨v, hv, hva, hvc⟩ := exists_algebraic_conserved_coordinates hH ht hne hc
  let u := coordinatesOf v
  have hu : u ≠ zeroCoordinates := fun he => hv ((coordinatesOf_eq_zero_iff v).mp he)
  have hua : AlgebraicCoordinates u := ⟨hva 0, hva 1, hva 2⟩
  let c := Real.sqrt (normSq u)
  have hc₀ : c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hu))
  have hscale : axis u = c • axis (normalizedCoordinates u) := by
    calc
      axis u = axis (scale c (normalizedCoordinates u)) := by
        rw [recover_from_normalized hu]
      _ = c • axis (normalizedCoordinates u) := by
        rw [axis_scale, AxisLineNormalization.real_smul_unary_eq]
  have hnormalized : LibraryCollectivelyConserves G (axis (normalizedCoordinates u)) := by
    apply conserved_of_scale hc₀
    rw [← hscale]
    exact hvc
  obtain ⟨V, hVa, hV⟩ := exists_algebraic_axis_frame (normSq_normalized hu) hua.normalized
  refine ⟨V, hVa, ?_⟩
  intro a
  apply conservesNumber_of_commutes_collective_Z
  have he := congrArg (inFrame V) (hnormalized a)
  simpa only [inFrame_mul, inFrame_collective, hV] using he


end

end AdditiveDichotomyRebuild.CollectiveConservation
