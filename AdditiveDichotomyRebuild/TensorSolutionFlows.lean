import AdditiveDichotomyRebuild.InvertibleTensorLinearization

/-!
# Exponential flows and the projective Jacobian

At an invertible solution `A` of the native tensor equations, the flows
`A * NormedSpace.exp (s • Z)` associated with collective commutants give
curves of solutions. Local isolation in a projective chart forces every
such tangent to be a scalar multiple of `A`.

Consequently the kernel of the native Jacobian at a projectively isolated
invertible solution is precisely the scalar direction. Restriction to the
tangent space of any chart defined by a nonzero entry gives an injective
map.
-/

namespace AdditiveDichotomyRebuild.TensorSolutionFlows

open GateSemantics ReplicaTensorEquations InvertibleTensorLinearization
open scoped BigOperators Topology

open scoped Matrix.Norms.Elementwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ## Heterogeneous literal tensors and the one-site algebra maps -/

/-- A possibly different literal complex matrix at each site. -/
def tensorFamily {n t : ℕ} (A : Fin n → LocalMatrix t) : SiteMatrix n t :=
  fun y x => ∏ i : Fin n, A i (y i) (x i)

@[simp] theorem tensorFamily_const {n t : ℕ} (A : LocalMatrix t) :
    tensorFamily (fun _ : Fin n => A) = homogeneous A n := rfl

@[simp] theorem tensorFamily_one (n t : ℕ) :
    tensorFamily (fun _ : Fin n => (1 : LocalMatrix t)) = 1 :=
  homogeneous_one n t

/-- Multiplication factors site by site by distributivity over the actual
finite intermediate-bit sum. -/
theorem tensorFamily_mul {n t : ℕ} (A B : Fin n → LocalMatrix t) :
    tensorFamily (fun i => A i * B i) = tensorFamily A * tensorFamily B := by
  classical
  ext y x
  calc
    (∏ i : Fin n, (A i * B i) (y i) (x i)) =
        ∏ i : Fin n, ∑ z : Bits t, A i (y i) z * B i z (x i) := rfl
    _ = ∑ z : Fin n → Bits t,
        ∏ i : Fin n, A i (y i) (z i) * B i (z i) (x i) := by
      rw [Fintype.prod_sum]
    _ = (tensorFamily A * tensorFamily B) y x := by
      simp only [Matrix.mul_apply, tensorFamily, Finset.prod_mul_distrib]

/-- The existing erased-product insertion is the tensor whose other
factors are identities. -/
theorem tensorFamily_singleSite {n t : ℕ} (i : Fin n) (A : LocalMatrix t) :
    tensorFamily (fun j => if j = i then A else 1) = singleSite A n i := by
  classical
  ext y x
  rw [tensorFamily, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [ite_true]
  change (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      (if j = i then A else 1) (y j) (x j)) * A (y i) (x i) = _
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg (Finset.mem_erase.mp hj).1]

@[simp] theorem singleSite_zero {n t : ℕ} (i : Fin n) :
    singleSite (0 : LocalMatrix t) n i = 0 := by
  ext y x
  simp [singleSite]

theorem singleSite_add {n t : ℕ} (i : Fin n) (A B : LocalMatrix t) :
    singleSite (A + B) n i = singleSite A n i + singleSite B n i := by
  ext y x
  simp [singleSite, mul_add]

theorem singleSite_mul {n t : ℕ} (i : Fin n) (A B : LocalMatrix t) :
    singleSite (A * B) n i = singleSite A n i * singleSite B n i := by
  classical
  rw [← tensorFamily_singleSite i (A * B), ← tensorFamily_singleSite i A,
    ← tensorFamily_singleSite i B, ← tensorFamily_mul]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

/-- Inserting at one specified physical site is an actual unital complex
algebra homomorphism. No tensor representation is supplied as a premise. -/
def singleSiteAlgHom {n t : ℕ} (i : Fin n) :
    LocalMatrix t →ₐ[ℂ] SiteMatrix n t where
  toFun A := singleSite A n i
  map_one' := singleSite_one i
  map_zero' := singleSite_zero i
  map_add' := singleSite_add i
  map_mul' := singleSite_mul i
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      singleSite_smul, singleSite_one]

/-- Operators at different sites commute even when the local matrices
do not. This follows from the two literal tensor products. -/
theorem singleSite_commute {n t : ℕ} (i j : Fin n) (hij : i ≠ j)
    (A B : LocalMatrix t) : Commute (singleSite A n i) (singleSite B n j) := by
  classical
  change singleSite A n i * singleSite B n j =
    singleSite B n j * singleSite A n i
  rw [← tensorFamily_singleSite i A, ← tensorFamily_singleSite j B,
    ← tensorFamily_mul, ← tensorFamily_mul]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k
    simp [hij]
  · by_cases hj : k = j
    · subst k
      simp [Ne.symm hij]
    · simp [hi, hj]

/-! ## The actual matrix exponential respects these algebra maps -/

/-- The exponential is topological and independent of a choice of norm.
The submultiplicative matrix norms are installed only inside this proof
of an equality, not in the derivative or chart definitions. -/
theorem map_matrix_exp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (f : Matrix α α ℂ →ₐ[ℂ] Matrix β β ℂ) (A : Matrix α α ℂ) :
    f (NormedSpace.exp A) = NormedSpace.exp (f A) := by
  open scoped Matrix.Norms.Operator in
    haveI : CompleteSpace (Matrix α α ℂ) := FiniteDimensional.complete ℂ _
    exact NormedSpace.map_exp f f.toLinearMap.continuous_of_finiteDimensional A

theorem singleSite_exp {n t : ℕ} (i : Fin n) (Z : LocalMatrix t) :
    singleSite (NormedSpace.exp Z) n i = NormedSpace.exp (singleSite Z n i) :=
  map_matrix_exp (singleSiteAlgHom i) Z

/-- Partial tensor product of the exponential factors. An induction on
the finite set avoids treating matrix multiplication as commutative. -/
theorem tensorFamily_partial_exp {n t : ℕ} (Z : Fin n → LocalMatrix t)
    (s : Finset (Fin n)) :
    tensorFamily (fun i => if i ∈ s then NormedSpace.exp (Z i) else 1) =
      NormedSpace.exp (∑ i ∈ s, singleSite (Z i) n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorFamily_one]
  | @insert i s hi ih =>
    have hcomm : Commute (singleSite (Z i) n i)
        (∑ j ∈ s, singleSite (Z j) n j) := by
      change singleSite (Z i) n i * (∑ j ∈ s, singleSite (Z j) n j) =
        (∑ j ∈ s, singleSite (Z j) n j) * singleSite (Z i) n i
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      exact (singleSite_commute i j (fun h => hi (h.symm ▸ hj)) (Z i) (Z j)).eq
    have hfactor :
        tensorFamily (fun j => if j ∈ insert i s then NormedSpace.exp (Z j) else 1) =
          singleSite (NormedSpace.exp (Z i)) n i *
            tensorFamily (fun j => if j ∈ s then NormedSpace.exp (Z j) else 1) := by
      rw [← tensorFamily_singleSite, ← tensorFamily_mul]
      congr 1
      funext j
      by_cases hji : j = i
      · subst j
        simp [hi]
      · by_cases hjs : j ∈ s <;> simp [hji, hjs]
    rw [hfactor, ih, singleSite_exp, Finset.sum_insert hi,
      Matrix.exp_add_of_commute _ _ hcomm]

/-- Exponentiating genuinely independent local matrices gives the
exponential of their literal sum of one-site insertions. -/
theorem tensorFamily_exp {n t : ℕ} (Z : Fin n → LocalMatrix t) :
    tensorFamily (fun i => NormedSpace.exp (Z i)) =
      NormedSpace.exp (∑ i : Fin n, singleSite (Z i) n i) := by
  simpa using tensorFamily_partial_exp Z Finset.univ

theorem collective_smul {t : ℕ} (c : ℂ) (Z : LocalMatrix t) (n : ℕ) :
    collective (c • Z) n = c • collective Z n := by
  simp only [collective, singleSite_smul, Finset.smul_sum]

/-- The source's exponential identity, including width zero, for every
complex parameter and every complex local matrix. -/
theorem homogeneous_exp_smul {t : ℕ} (Z : LocalMatrix t) (n : ℕ) (s : ℂ) :
    homogeneous (NormedSpace.exp (s • Z)) n =
      NormedSpace.exp (s • collective Z n) := by
  have h := tensorFamily_exp (n := n) (fun _ => s • Z)
  change homogeneous (NormedSpace.exp (s • Z)) n =
    NormedSpace.exp (collective (s • Z) n) at h
  rw [collective_smul] at h
  exact h

/-! ## Exact, invertible native solution curves -/

/-- This is an explicit matrix expression, not an existential curve
witness or an assumed integration operation. -/
def solutionFlow {t : ℕ} (A Z : LocalMatrix t) (s : ℂ) : LocalMatrix t :=
  A * NormedSpace.exp (s • Z)

@[simp] theorem solutionFlow_zero {t : ℕ} (A Z : LocalMatrix t) :
    solutionFlow A Z 0 = A := by
  simp [solutionFlow]

theorem solutionFlow_isUnit {t : ℕ} {A : LocalMatrix t} (hA : IsUnit A)
    (Z : LocalMatrix t) (s : ℂ) : IsUnit (solutionFlow A Z s) :=
  hA.mul (Matrix.isUnit_exp (s • Z))

/-- Collective commutation integrates to the original native equations,
for all complex parameters, without a unitary or positive basepoint. -/
theorem solutionFlow_native {G : GateLibrary} {t : ℕ} {A Z : LocalMatrix t}
    (hA : NativeTensorEquations G t A) (hZ : CollectiveCommutes G t Z) (s : ℂ) :
    NativeTensorEquations G t (solutionFlow A Z s) := by
  intro g
  have hs : Commute (replicated t (G.matrix g)) (s • collective Z (G.arity g)) := by
    change replicated t (G.matrix g) * (s • collective Z (G.arity g)) = _
    rw [mul_smul_comm, smul_mul_assoc, hZ g]
  have he := hs.exp_right.eq
  change replicated t (G.matrix g) * homogeneous (A * NormedSpace.exp (s • Z))
      (G.arity g) = _
  simp only [solutionFlow]
  rw [homogeneous_mul, homogeneous_exp_smul]
  calc
    _ = (replicated t (G.matrix g) * homogeneous A (G.arity g)) *
        NormedSpace.exp (s • collective Z (G.arity g)) := by simp only [mul_assoc]
    _ = (homogeneous A (G.arity g) * replicated t (G.matrix g)) *
        NormedSpace.exp (s • collective Z (G.arity g)) := by rw [hA g]
    _ = _ := by
      simpa only [mul_assoc] using
        congrArg (fun M => homogeneous A (G.arity g) * M) he

theorem solutionFlow_tensorSolution {G : GateLibrary} {t : ℕ}
    {A Z : LocalMatrix t} (hA : IsUnit A) (hsol : NativeTensorEquations G t A)
    (hZ : CollectiveCommutes G t Z) (s : ℂ) :
    TensorSolution G t (solutionFlow A Z s) :=
  ⟨(solutionFlow_isUnit hA Z s).ne_zero, solutionFlow_native hsol hZ s⟩

/-! ## Derivative in the same matrix norm as the original Jacobian -/

abbrev MatrixOperator (D : Type*) [Fintype D] :=
  EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D

/-- Finite-dimensional continuity is used to transport the genuine
Banach-algebra derivative back to the original entrywise matrix space.
No global matrix norm is changed. -/
def matrixOperatorEquiv (D : Type*) [Fintype D] [DecidableEq D] :
    Matrix D D ℂ ≃L[ℂ] MatrixOperator D := by
  letI : ContinuousSMul ℂ (EuclideanSpace ℂ D) := IsBoundedSMul.continuousSMul
  letI : ContinuousSMul ℂ (MatrixOperator D) :=
    ContinuousLinearMap.continuousSMul (σ := RingHom.id ℂ)
  letI : T2Space (MatrixOperator D) :=
    ContinuousLinearMap.instT2Space (σ := RingHom.id ℂ)
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

/-- Compatibility with the topological exponential, proved as an
identity before returning to the original matrix derivative norm. -/
theorem matrixOperatorEquiv_symm_exp {D : Type*} [Fintype D] [DecidableEq D]
    (X : MatrixOperator D) :
    (matrixOperatorEquiv D).symm (NormedSpace.exp X) =
      NormedSpace.exp ((matrixOperatorEquiv D).symm X) := by
  letI : ContinuousSMul ℂ (EuclideanSpace ℂ D) := IsBoundedSMul.continuousSMul
  letI : ContinuousSMul ℂ (MatrixOperator D) :=
    ContinuousLinearMap.continuousSMul (σ := RingHom.id ℂ)
  letI : T2Space (MatrixOperator D) :=
    ContinuousLinearMap.instT2Space (σ := RingHom.id ℂ)
  letI : NormedAlgebra ℚ (MatrixOperator D) :=
    NormedAlgebra.restrictScalars ℚ ℂ (MatrixOperator D)
  letI : CompleteSpace (MatrixOperator D) := FiniteDimensional.complete ℂ _
  open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D)).symm
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D)).symm.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional X

/-- The actual matrix exponential has derivative `Z` at parameter zero
in the very same finite-product matrix norm used by the native Jacobian. -/
theorem hasDerivAt_matrix_exp_smul_zero {D : Type*} [Fintype D] [DecidableEq D]
    (Z : Matrix D D ℂ) :
    HasDerivAt (fun s : ℂ => NormedSpace.exp (s • Z)) Z 0 := by
  open scoped Matrix.Norms.Operator in
    letI : CompleteSpace (Matrix D D ℂ) := FiniteDimensional.complete ℂ _
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const Z (0 : ℂ)

theorem hasDerivAt_solutionFlow_zero {t : ℕ} (A Z : LocalMatrix t) :
    HasDerivAt (solutionFlow A Z) (A * Z) 0 := by
  change HasDerivAt (fun s : ℂ => A * NormedSpace.exp (s • Z)) (A * Z) 0
  have h := (leftMulCLM A).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
    (hasDerivAt_matrix_exp_smul_zero Z)
  simpa only [Function.comp_def, leftMulCLM_apply, solutionFlow] using h

/-! ## A concrete nonzero-entry projective chart -/

/-- The affine chart representative has the same designated entry as
`A`. Its domain is the open set on which `B y x ≠ 0`. -/
def projectiveChart {t : ℕ} (y x : Bits t) (A B : LocalMatrix t) : LocalMatrix t :=
  (A y x / B y x) • B

@[simp] theorem projectiveChart_self {t : ℕ} {y x : Bits t} {A : LocalMatrix t}
    (ha : A y x ≠ 0) : projectiveChart y x A A = A := by
  simp [projectiveChart, ha]

theorem projectiveChart_entry {t : ℕ} {y x : Bits t} (A : LocalMatrix t)
    {B : LocalMatrix t} (hb : B y x ≠ 0) : projectiveChart y x A B y x = A y x := by
  simp [projectiveChart, div_eq_mul_inv, hb, mul_assoc]

/-- Changing a nonzero representative of a ray leaves its chart
representative unchanged. -/
theorem projectiveChart_smul {t : ℕ} {y x : Bits t} (A : LocalMatrix t)
    {B : LocalMatrix t} (hb : B y x ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    projectiveChart y x A (c • B) = projectiveChart y x A B := by
  change (A y x / (c * B y x)) • (c • B) = (A y x / B y x) • B
  rw [smul_smul]
  congr 1
  field_simp [hc, hb] <;> ring

theorem continuousAt_projectiveChart {t : ℕ} {y x : Bits t}
    (A : LocalMatrix t) {B : LocalMatrix t} (hb : B y x ≠ 0) :
    ContinuousAt (projectiveChart y x A) B := by
  exact (continuousAt_const.div (entryCLM y x).continuous.continuousAt hb).smul
    continuousAt_id

theorem nativeTensorEquations_smul {G : GateLibrary} {t : ℕ}
    {B : LocalMatrix t} (hB : NativeTensorEquations G t B) (c : ℂ) :
    NativeTensorEquations G t (c • B) := by
  intro g
  rw [homogeneous_smul, mul_smul_comm, smul_mul_assoc, hB g]

/-- Chart equality really means scalar proportionality of the original
matrices, rather than equality of an unrelated invariant. -/
theorem eq_smul_of_projectiveChart_eq {t : ℕ} {y x : Bits t}
    {A B : LocalMatrix t} (ha : A y x ≠ 0) (hb : B y x ≠ 0)
    (h : projectiveChart y x A B = A) : B = (B y x / A y x) • A := by
  have hc : (B y x / A y x) * (A y x / B y x) = 1 := by
    field_simp [ha, hb] <;> ring
  calc
    B = (B y x / A y x) • projectiveChart y x A B := by
      rw [projectiveChart, smul_smul, hc, one_smul]
    _ = (B y x / A y x) • A := by rw [h]

/-- Actual topological isolation of the solution in one projective chart.
`V` is a neighborhood in the usual finite-dimensional complex matrix
topology. The slice equation fixes a nonzero entry, hence removes precisely
the scalar ray. There is no derivative condition in this definition. -/
def ProjectivelyIsolated (G : GateLibrary) (t : ℕ) (A : LocalMatrix t) : Prop :=
  ∃ y x : Bits t, A y x ≠ 0 ∧
    ∃ V : Set (LocalMatrix t), V ∈ 𝓝 A ∧
      ∀ B ∈ V, NativeTensorEquations G t B → B y x = A y x → B = A

/-- A differentiable genuine solution curve through a topologically
isolated chart point has scalar tangent. This general calculus lemma is
applied below to the explicit exponential curve already constructed. -/
theorem solution_curve_tangent_scalar {G : GateLibrary} {t : ℕ}
    {A H : LocalMatrix t} (hiso : ProjectivelyIsolated G t A)
    {γ : ℂ → LocalMatrix t} (hzero : γ 0 = A) (hd : HasDerivAt γ H 0)
    (hsol : ∀ s : ℂ, NativeTensorEquations G t (γ s)) :
    ∃ c : ℂ, H = c • A := by
  rcases hiso with ⟨y, x, ha, V, hV, hisoV⟩
  have hentry : HasDerivAt (fun s : ℂ => γ s y x) (H y x) 0 :=
    (entryCLM y x).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hd
  have hentry0 : γ 0 y x ≠ 0 := by simpa only [hzero] using ha
  have hn : ∀ᶠ s in 𝓝 (0 : ℂ), γ s y x ≠ 0 :=
    hentry.continuousAt.tendsto.eventually (eventually_ne_nhds hentry0)
  have hc : ContinuousAt (fun s : ℂ => projectiveChart y x A (γ s)) 0 :=
    (continuousAt_projectiveChart A hentry0).comp hd.continuousAt
  have hchart0 : projectiveChart y x A (γ 0) = A := by
    rw [hzero, projectiveChart_self ha]
  have hv : ∀ᶠ s in 𝓝 (0 : ℂ), projectiveChart y x A (γ s) ∈ V := by
    apply hc.tendsto.eventually
    change V ∈ 𝓝 (projectiveChart y x A (γ 0))
    rw [hchart0]
    exact hV
  have heq : γ =ᶠ[𝓝 (0 : ℂ)] (fun s => (γ s y x / A y x) • A) := by
    filter_upwards [hn, hv] with s hs hsV
    have hi : projectiveChart y x A (γ s) = A :=
      hisoV _ hsV (nativeTensorEquations_smul (hsol s) _)
        (projectiveChart_entry A hs)
    exact eq_smul_of_projectiveChart_eq ha hs hi
  have hscalar : HasDerivAt (fun s : ℂ => (γ s y x / A y x) • A)
      ((H y x / A y x) • A) 0 :=
    (hentry.div_const (A y x)).smul_const A
  exact ⟨H y x / A y x, hd.unique (hscalar.congr_of_eventuallyEq heq)⟩

/-! ## The remaining assertion of `tensor:reduced-invertible` -/

/-- The integration step essential to the source argument: isolation
forces every collective-commuting right tangent to be an actual scalar
matrix. The basepoint is only assumed complex invertible. -/
theorem collectiveCommutes_scalar_of_isolated {G : GateLibrary} {t : ℕ}
    {A : LocalMatrix t} (hA : IsUnit A) (hsol : NativeTensorEquations G t A)
    (hiso : ProjectivelyIsolated G t A) {Z : LocalMatrix t}
    (hZ : CollectiveCommutes G t Z) : ∃ c : ℂ, Z = c • (1 : LocalMatrix t) := by
  obtain ⟨c, hc⟩ := solution_curve_tangent_scalar hiso (solutionFlow_zero A Z)
    (hasDerivAt_solutionFlow_zero A Z) (solutionFlow_native hsol hZ)
  rcases hA with ⟨a, rfl⟩
  refine ⟨c, ?_⟩
  have hcancel := congrArg (fun B : LocalMatrix t =>
    ((a⁻¹ : (LocalMatrix t)ˣ) : LocalMatrix t) * B) hc
  simpa [← mul_assoc, mul_smul_comm] using hcancel

/-- At an isolated invertible projective solution, the full actual
Jacobian kernel consists exactly of the unavoidable scalar ray. -/
theorem native_jacobian_kernel_iff_scalar {G : GateLibrary} {t : ℕ}
    {A : LocalMatrix t} (hA : IsUnit A) (hsol : NativeTensorEquations G t A)
    (hiso : ProjectivelyIsolated G t A) (H : LocalMatrix t) :
    (fderiv ℂ (nativeEquationMap G t) A) H = 0 ↔ ∃ c : ℂ, H = c • A := by
  constructor
  · intro h
    obtain ⟨Z, rfl, hZ⟩ := (native_jacobian_kernel_iff_exists hA hsol H).mp h
    obtain ⟨c, rfl⟩ := collectiveCommutes_scalar_of_isolated hA hsol hiso hZ
    exact ⟨c, by rw [mul_smul_comm, mul_one]⟩
  · rintro ⟨c, rfl⟩
    exact scalar_tangent_in_native_jacobian_kernel hA hsol c

/-- Tangent space of the explicit affine projective chart. -/
def chartTangent {t : ℕ} (y x : Bits t) : Submodule ℂ (LocalMatrix t) :=
  (entryCLM y x).ker

/-- Restriction of the genuine native Jacobian to that chart's tangent
space. Neither the matrix equations nor the derivative is replaced. -/
def chartJacobian (G : GateLibrary) (t : ℕ) (A : LocalMatrix t) (y x : Bits t) :
    chartTangent y x →ₗ[ℂ] (EquationIndex G t → ℂ) :=
  (fderiv ℂ (nativeEquationMap G t) A).toLinearMap.comp (chartTangent y x).subtype

/-- The projective Jacobian is injective in every nonzero-entry chart.
This conclusion follows from topological isolation through the actual
exponential integration above, rather than assuming nonsingularity. -/
theorem chartJacobian_injective {G : GateLibrary} {t : ℕ} {A : LocalMatrix t}
    (hA : IsUnit A) (hsol : NativeTensorEquations G t A)
    (hiso : ProjectivelyIsolated G t A) {y x : Bits t} (ha : A y x ≠ 0) :
    Function.Injective (chartJacobian G t A y x) := by
  intro H K hHK
  have hzero : (fderiv ℂ (nativeEquationMap G t) A)
      ((H : LocalMatrix t) - (K : LocalMatrix t)) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hHK
  obtain ⟨c, hc⟩ := (native_jacobian_kernel_iff_scalar hA hsol hiso _).mp hzero
  have hH : (H : LocalMatrix t) y x = 0 := H.property
  have hK : (K : LocalMatrix t) y x = 0 := K.property
  have hentry := congrArg (fun B : LocalMatrix t => B y x) hc
  have hca : c * A y x = 0 := by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hH, hK, sub_self]
      using hentry.symm
  have hc0 : c = 0 := (mul_eq_zero.mp hca).resolve_right ha
  apply Subtype.ext
  apply sub_eq_zero.mp
  simpa only [hc0, zero_smul] using hc

end

end AdditiveDichotomyRebuild.TensorSolutionFlows
