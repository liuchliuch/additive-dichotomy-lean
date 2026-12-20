import AdditiveDichotomyRebuild.ReplicaTensorEquations

/-!
# Linearization at an invertible tensor solution

Differentiating the matrix entries of `ReplicaTensorEquations` gives the
complex Fréchet derivative of the native equation map. At an invertible
solution `A`, the direction `A * Z` belongs to its kernel exactly when
`CollectiveCommutes G t Z` holds. Invertibility permits cancellation of
the tensor power of `A`. The matrices may be arbitrary complex matrices
subject to these hypotheses.

The result describes the infinitesimal equations. Exponentiation and
projective isolation are separate questions.
-/

namespace AdditiveDichotomyRebuild.InvertibleTensorLinearization

open GateSemantics HomogeneousRayReflection ReplicaTensorEquations
open scoped BigOperators

open scoped Matrix.Norms.Elementwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ## Continuous linear maps with literal matrix entries -/

/-- Evaluation at an actual row and column, for the finite product norm. -/
def entryCLM {α β : Type*} [Fintype α] [Fintype β]
    (y : α) (x : β) : Matrix α β ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : β => ℂ) x).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α => β → ℂ) y)

@[simp] theorem entryCLM_apply {α β : Type*} [Fintype α] [Fintype β]
    (y : α) (x : β) (A : Matrix α β ℂ) : entryCLM y x A = A y x := rfl

/-- Left multiplication, built from finite entry sums. This avoids
requiring a particular normed-ring instance on complex matrices. -/
def leftMulCLM {α : Type*} [Fintype α] (B : Matrix α α ℂ) :
    Matrix α α ℂ →L[ℂ] Matrix α α ℂ :=
  ContinuousLinearMap.pi fun y => ContinuousLinearMap.pi fun x =>
    ∑ z : α, (B y z) • entryCLM z x

@[simp] theorem leftMulCLM_apply {α : Type*} [Fintype α]
    (B A : Matrix α α ℂ) : leftMulCLM B A = B * A := by
  ext y x
  change (∑ z : α, (B y z) • entryCLM z x) A = ∑ z : α, B y z * A z x
  simp

/-- Right multiplication, with the same literal finite matrix product. -/
def rightMulCLM {α : Type*} [Fintype α] (B : Matrix α α ℂ) :
    Matrix α α ℂ →L[ℂ] Matrix α α ℂ :=
  ContinuousLinearMap.pi fun y => ContinuousLinearMap.pi fun x =>
    ∑ z : α, (B z x) • entryCLM y z

@[simp] theorem rightMulCLM_apply {α : Type*} [Fintype α]
    (B A : Matrix α α ℂ) : rightMulCLM B A = A * B := by
  ext y x
  change (∑ z : α, (B z x) • entryCLM y z) A = ∑ z : α, A y z * B z x
  simp [mul_comm]

/-! ## The finite-product Fréchet derivative -/

/-- Each term replaces exactly one factor by the tangent entry. This
formula includes the empty product and empty sum at width zero. -/
def tensorDerivative {t : ℕ} (A : LocalMatrix t) (n : ℕ) :
    LocalMatrix t →L[ℂ] SiteMatrix n t := by
  classical
  exact ContinuousLinearMap.pi fun y => ContinuousLinearMap.pi fun x =>
    ∑ i : Fin n,
      (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, A (y j) (x j)) •
        entryCLM (y i) (x i)

@[simp] theorem tensorDerivative_apply {t : ℕ} (A H : LocalMatrix t)
    (n : ℕ) (y x : SiteBits n t) :
    tensorDerivative A n H y x =
      ∑ i : Fin n,
        (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, A (y j) (x j)) *
          H (y i) (x i) := by
  classical
  change (∑ i : Fin n,
    (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, A (y j) (x j)) •
      entryCLM (y i) (x i)) H = _
  simp

/-- An actual multivariable derivative, obtained from the finite product
rule and two finite-product-coordinate derivative equivalences. -/
theorem hasFDerivAt_homogeneous {t : ℕ} (A : LocalMatrix t) (n : ℕ) :
    HasFDerivAt (fun B : LocalMatrix t => homogeneous B n)
      (tensorDerivative A n) A := by
  classical
  unfold tensorDerivative
  apply hasFDerivAt_pi.mpr
  intro y
  apply hasFDerivAt_pi.mpr
  intro x
  change HasFDerivAt
    (fun B : LocalMatrix t => ∏ i : Fin n, B (y i) (x i))
    (∑ i : Fin n,
      (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, A (y j) (x j)) •
        entryCLM (y i) (x i)) A
  exact HasFDerivAt.finsetProd
    (fun i _ => (entryCLM (y i) (x i)).hasFDerivAt)

theorem fderiv_homogeneous {t : ℕ} (A : LocalMatrix t) (n : ℕ) :
    fderiv ℂ (fun B : LocalMatrix t => homogeneous B n) A =
      tensorDerivative A n :=
  (hasFDerivAt_homogeneous A n).fderiv

/-! ## Literal insertion on a single site and the collective operator -/

/-- The actual matrix `Z^(i)`: use `Z` at site `i` and Kronecker deltas
on every other site. Products are complex scalar products, not abstract
tensor placeholders. -/
def singleSite {t : ℕ} (Z : LocalMatrix t) (n : ℕ) (i : Fin n) :
    SiteMatrix n t := by
  classical
  exact fun y x =>
    (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      (1 : LocalMatrix t) (y j) (x j)) * Z (y i) (x i)

/-- The manuscript's sum of one-site insertions. -/
def collective {t : ℕ} (Z : LocalMatrix t) (n : ℕ) : SiteMatrix n t :=
  ∑ i : Fin n, singleSite Z n i

@[simp] theorem collective_zero_width {t : ℕ} (Z : LocalMatrix t) :
    collective Z 0 = 0 := by
  simp [collective]

/-- The derivative at identity really is the sum of the explicit
single-site matrices. No commutant or linearization hypothesis is used. -/
theorem tensorDerivative_one {t : ℕ} (Z : LocalMatrix t) (n : ℕ) :
    tensorDerivative (1 : LocalMatrix t) n Z = collective Z n := by
  classical
  ext y x
  simp [collective, Matrix.sum_apply, singleSite]

theorem homogeneous_mul {t : ℕ} (A B : LocalMatrix t) (n : ℕ) :
    homogeneous (A * B) n = homogeneous A n * homogeneous B n :=
  matrixTensorPower_mul A B n

@[simp] theorem homogeneous_one (n t : ℕ) :
    homogeneous (1 : LocalMatrix t) n = 1 :=
  matrixTensorPower_one n

/-- Inserting an identity at one site leaves the full identity, including
all the untouched-site Kronecker deltas. -/
@[simp] theorem singleSite_one {t n : ℕ} (i : Fin n) :
    singleSite (1 : LocalMatrix t) n i = 1 := by
  classical
  ext y x
  change (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      (1 : LocalMatrix t) (y j) (x j)) * (1 : LocalMatrix t) (y i) (x i) =
    (1 : SiteMatrix n t) y x
  calc
    _ = ∏ j : Fin n, (1 : LocalMatrix t) (y j) (x j) :=
      Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)
    _ = _ := congrFun (congrFun (homogeneous_one n t) y) x

theorem singleSite_smul {t : ℕ} (c : ℂ) (Z : LocalMatrix t)
    (n : ℕ) (i : Fin n) : singleSite (c • Z) n i = c • singleSite Z n i := by
  classical
  ext y x
  simp only [singleSite, Matrix.smul_apply, smul_eq_mul]
  ring

theorem collective_smul_one {t : ℕ} (c : ℂ) (n : ℕ) :
    collective (c • (1 : LocalMatrix t)) n = n • (c • (1 : SiteMatrix n t)) := by
  simp [collective, singleSite_smul]

/-- The genuine one-parameter derivative of the source's right tangent
curve. The parameter is complex and the basepoint is arbitrary. -/
theorem hasDerivAt_right_tangent {t : ℕ} (A Z : LocalMatrix t) :
    HasDerivAt (fun ε : ℂ => A * (1 + ε • Z)) (A * Z) 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).smul_const (A * Z)).const_add A
  simpa only [id_eq, one_smul, mul_add, mul_one, mul_smul_comm] using h

theorem hasDerivAt_identity_tensor_curve {t : ℕ} (Z : LocalMatrix t) (n : ℕ) :
    HasDerivAt (fun ε : ℂ => homogeneous (1 + ε • Z) n)
      (collective Z n) 0 := by
  have hcurve : HasDerivAt (fun ε : ℂ => (1 : LocalMatrix t) + ε • Z) Z 0 := by
    simpa only [one_mul] using hasDerivAt_right_tangent (1 : LocalMatrix t) Z
  have hbase : HasFDerivAt (fun B : LocalMatrix t => homogeneous B n)
      (tensorDerivative (1 : LocalMatrix t) n)
      ((1 : LocalMatrix t) + (0 : ℂ) • Z) := by
    simpa using hasFDerivAt_homogeneous (1 : LocalMatrix t) n
  simpa only [Function.comp_def, tensorDerivative_one] using
    hbase.comp_hasDerivAt (0 : ℂ) hcurve

/-- Differentiate after factoring the genuine tensor power as
`A^tensor * (I + ε Z)^tensor`. -/
theorem hasDerivAt_right_tensor_curve {t : ℕ} (A Z : LocalMatrix t) (n : ℕ) :
    HasDerivAt (fun ε : ℂ => homogeneous (A * (1 + ε • Z)) n)
      (homogeneous A n * collective Z n) 0 := by
  have h := (leftMulCLM (homogeneous A n)).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
    (hasDerivAt_identity_tensor_curve Z n)
  simpa only [Function.comp_def, leftMulCLM_apply, homogeneous_mul] using h

/-- This is the source's derivative identity, now as the value of the
proved multivariable Fréchet derivative. It needs no invertibility. -/
theorem tensorDerivative_right_tangent {t : ℕ} (A Z : LocalMatrix t) (n : ℕ) :
    tensorDerivative A n (A * Z) = homogeneous A n * collective Z n := by
  have hbase : HasFDerivAt (fun B : LocalMatrix t => homogeneous B n)
      (tensorDerivative A n) (A * (1 + (0 : ℂ) • Z)) := by
    simpa using hasFDerivAt_homogeneous A n
  have hd : HasDerivAt (fun ε : ℂ => homogeneous (A * (1 + ε • Z)) n)
      (tensorDerivative A n (A * Z)) 0 := by
    simpa only [Function.comp_def] using
      hbase.comp_hasDerivAt (0 : ℂ) (hasDerivAt_right_tangent A Z)
  exact hd.unique (hasDerivAt_right_tensor_curve A Z n)

/-! ## The derivative of the literal native residual -/

/-- The commutator is a continuous linear map on the literal matrix
space; composing with the tensor derivative is a derived formula. -/
def residualDerivative {r t : ℕ} (U : QubitMatrix r) (A : LocalMatrix t) :
    LocalMatrix t →L[ℂ] SiteMatrix r t :=
  (leftMulCLM (replicated t U) - rightMulCLM (replicated t U)).comp
    (tensorDerivative A r)

@[simp] theorem residualDerivative_apply {r t : ℕ}
    (U : QubitMatrix r) (A H : LocalMatrix t) :
    residualDerivative U A H =
      replicated t U * tensorDerivative A r H -
        tensorDerivative A r H * replicated t U := by
  simp [residualDerivative]

theorem hasFDerivAt_localResidual {r t : ℕ} (U : QubitMatrix r)
    (A : LocalMatrix t) :
    HasFDerivAt (localResidual U) (residualDerivative U A) A := by
  change HasFDerivAt (fun B : LocalMatrix t =>
    replicated t U * homogeneous B r - homogeneous B r * replicated t U)
    (residualDerivative U A) A
  have h := (leftMulCLM (replicated t U) - rightMulCLM (replicated t U)).hasFDerivAt.comp
    A (hasFDerivAt_homogeneous A r)
  simpa only [Function.comp_def, ContinuousLinearMap.sub_apply, leftMulCLM_apply,
    rightMulCLM_apply, localResidual, residualDerivative] using h

theorem fderiv_localResidual {r t : ℕ} (U : QubitMatrix r) (A : LocalMatrix t) :
    fderiv ℂ (localResidual U) A = residualDerivative U A :=
  (hasFDerivAt_localResidual U A).fderiv

/-- Commutation of the basepoint tensor power extracts that factor from
the differentiated residual. This is an identity, not merely a kernel
implication, and is valid for singular solutions too. -/
theorem residualDerivative_right_tangent {r t : ℕ} (U : QubitMatrix r)
    (A Z : LocalMatrix t)
    (hsol : replicated t U * homogeneous A r = homogeneous A r * replicated t U) :
    residualDerivative U A (A * Z) = homogeneous A r *
      (replicated t U * collective Z r - collective Z r * replicated t U) := by
  rw [residualDerivative_apply, tensorDerivative_right_tangent]
  calc
    replicated t U * (homogeneous A r * collective Z r) -
        (homogeneous A r * collective Z r) * replicated t U =
      (replicated t U * homogeneous A r) * collective Z r -
        (homogeneous A r * collective Z r) * replicated t U := by
          simp only [mul_assoc]
    _ = (homogeneous A r * replicated t U) * collective Z r -
        (homogeneous A r * collective Z r) * replicated t U := by rw [hsol]
    _ = _ := by simp only [mul_sub, mul_assoc]

/-- A tensor power of the explicit inverse is the inverse tensor power. -/
theorem homogeneous_left_inverse {t : ℕ} {A B : LocalMatrix t}
    (hBA : B * A = 1) (n : ℕ) : homogeneous B n * homogeneous A n = 1 := by
  rw [← homogeneous_mul, hBA, homogeneous_one]

/-- Arbitrary complex invertibility, with no positivity or unitarity
assumption on the unknown `A`, is exactly what cancellation requires. -/
theorem homogeneous_mul_eq_zero_iff {t : ℕ} {A : LocalMatrix t}
    (hA : IsUnit A) (n : ℕ) (X : SiteMatrix n t) :
    homogeneous A n * X = 0 ↔ X = 0 := by
  rcases hA with ⟨a, rfl⟩
  constructor
  · intro h
    have hi : homogeneous ((a⁻¹ : (LocalMatrix t)ˣ) : LocalMatrix t) n *
        homogeneous (a : LocalMatrix t) n = 1 :=
      homogeneous_left_inverse (by simp) n
    calc
      X = (1 : SiteMatrix n t) * X := (one_mul X).symm
      _ = (homogeneous ((a⁻¹ : (LocalMatrix t)ˣ) : LocalMatrix t) n *
          homogeneous (a : LocalMatrix t) n) * X := by rw [hi]
      _ = 0 := by rw [mul_assoc, h, mul_zero]
  · intro h
    rw [h, mul_zero]

/-- The first assertion of `tensor:reduced-invertible`, for one native
gate, stated with Mathlib's actual Fréchet derivative. -/
theorem local_jacobian_kernel_iff {r t : ℕ} (U : QubitMatrix r)
    {A : LocalMatrix t} (hA : IsUnit A)
    (hsol : replicated t U * homogeneous A r = homogeneous A r * replicated t U)
    (Z : LocalMatrix t) :
    (fderiv ℂ (localResidual U) A) (A * Z) = 0 ↔
      replicated t U * collective Z r = collective Z r * replicated t U := by
  rw [fderiv_localResidual, residualDerivative_right_tangent U A Z hsol,
    homogeneous_mul_eq_zero_iff hA, sub_eq_zero]

/-! ## One Jacobian for every coordinate of every native gate -/

/-- The vector of the already-defined literal coordinate polynomials,
evaluated at `A`. No new equation set is substituted. -/
def nativeEquationMap (G : GateLibrary) (t : ℕ) :
    LocalMatrix t → EquationIndex G t → ℂ :=
  fun A e => tensorEquation G t e A

/-- Explicit adapter to the polynomial equation family, not merely to
another equation predicate with a similar name. -/
theorem nativeEquationMap_eq_polynomial_eval (G : GateLibrary) (t : ℕ)
    (A : LocalMatrix t) (e : EquationIndex G t) :
    nativeEquationMap G t A e =
      MvPolynomial.eval (fun b : Bits t × Bits t => A b.1 b.2)
        (tensorEquationPolynomial G t e) :=
  (eval_tensorEquationPolynomial G t e A).symm

def nativeDerivative (G : GateLibrary) (t : ℕ) (A : LocalMatrix t) :
    LocalMatrix t →L[ℂ] (EquationIndex G t → ℂ) :=
  ContinuousLinearMap.pi fun e =>
    (entryCLM e.2.1 e.2.2).comp (residualDerivative (G.matrix e.1) A)

@[simp] theorem nativeDerivative_apply (G : GateLibrary) (t : ℕ)
    (A H : LocalMatrix t) (e : EquationIndex G t) :
    nativeDerivative G t A H e = residualDerivative (G.matrix e.1) A H e.2.1 e.2.2 := rfl

theorem hasFDerivAt_nativeEquationMap (G : GateLibrary) (t : ℕ) (A : LocalMatrix t) :
    HasFDerivAt (nativeEquationMap G t) (nativeDerivative G t A) A := by
  unfold nativeDerivative
  apply hasFDerivAt_pi.mpr
  intro e
  exact (entryCLM e.2.1 e.2.2).hasFDerivAt.comp A
    (hasFDerivAt_localResidual (G.matrix e.1) A)

theorem fderiv_nativeEquationMap (G : GateLibrary) (t : ℕ) (A : LocalMatrix t) :
    fderiv ℂ (nativeEquationMap G t) A = nativeDerivative G t A :=
  (hasFDerivAt_nativeEquationMap G t A).fderiv

/-- Coordinatewise zero of the assembled derivative is exactly matrix
zero for every native residual, including empty libraries/zero arities. -/
theorem nativeDerivative_eq_zero_iff (G : GateLibrary) (t : ℕ)
    (A H : LocalMatrix t) :
    nativeDerivative G t A H = 0 ↔
      ∀ g : Fin G.size, residualDerivative (G.matrix g) A H = 0 := by
  constructor
  · intro h g
    ext y x
    exact congrFun h ⟨g, y, x⟩
  · intro h
    funext e
    exact congrFun (congrFun (h e.1) e.2.1) e.2.2

/-- The simultaneous dual-Lie equations use actual regrouped replicas
and actual one-site insertions. -/
def CollectiveCommutes (G : GateLibrary) (t : ℕ) (Z : LocalMatrix t) : Prop :=
  ∀ g : Fin G.size,
    replicated t (G.matrix g) * collective Z (G.arity g) =
      collective Z (G.arity g) * replicated t (G.matrix g)

/-- The unavoidable scalar direction is present. This is only the
inclusion needed before projectivization, not injectivity on a quotient. -/
theorem scalar_collective_commutes (G : GateLibrary) (t : ℕ) (c : ℂ) :
    CollectiveCommutes G t (c • (1 : LocalMatrix t)) := by
  intro g
  rw [collective_smul_one]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- Complete invertible first-order kernel identity for the entire
native tensor equation map. Scalar/projective quotienting and isolation
are NOT assumed or concluded. -/
theorem native_jacobian_kernel_iff {G : GateLibrary} {t : ℕ}
    {A : LocalMatrix t} (hA : IsUnit A) (hsol : NativeTensorEquations G t A)
    (Z : LocalMatrix t) :
    (fderiv ℂ (nativeEquationMap G t) A) (A * Z) = 0 ↔
      CollectiveCommutes G t Z := by
  rw [fderiv_nativeEquationMap, nativeDerivative_eq_zero_iff]
  constructor
  · intro h g
    apply (local_jacobian_kernel_iff (G.matrix g) hA (hsol g) Z).mp
    simpa only [fderiv_localResidual] using h g
  · intro h g
    have hg := (local_jacobian_kernel_iff (G.matrix g) hA (hsol g) Z).mpr (h g)
    simpa only [fderiv_localResidual] using hg

/-- Writing a tangent as `A * Z` loses no directions at an invertible
basepoint, and its right coordinate `Z` is unique. -/
theorem exists_unique_right_tangent {t : ℕ} {A : LocalMatrix t}
    (hA : IsUnit A) (H : LocalMatrix t) : ∃! Z : LocalMatrix t, A * Z = H := by
  rcases hA with ⟨a, rfl⟩
  refine ⟨((a⁻¹ : (LocalMatrix t)ˣ) : LocalMatrix t) * H, ?_, ?_⟩
  · simp [← mul_assoc]
  · intro Z hZ
    calc
      Z = (((a⁻¹ : (LocalMatrix t)ˣ) : LocalMatrix t) * (a : LocalMatrix t)) * Z := by
        simp
      _ = ((a⁻¹ : (LocalMatrix t)ˣ) : LocalMatrix t) * H := by
        rw [mul_assoc, hZ]

/-- A tangent written without choosing coordinates has zero Jacobian
exactly when its unique right coordinate obeys the dual-Lie equations. -/
theorem native_jacobian_kernel_iff_exists {G : GateLibrary} {t : ℕ}
    {A : LocalMatrix t} (hA : IsUnit A) (hsol : NativeTensorEquations G t A)
    (H : LocalMatrix t) :
    (fderiv ℂ (nativeEquationMap G t) A) H = 0 ↔
      ∃ Z : LocalMatrix t, H = A * Z ∧ CollectiveCommutes G t Z := by
  constructor
  · intro h
    obtain ⟨Z, hZ, _⟩ := exists_unique_right_tangent hA H
    refine ⟨Z, hZ.symm, ?_⟩
    apply (native_jacobian_kernel_iff hA hsol Z).mp
    simpa only [hZ] using h
  · rintro ⟨Z, rfl, hZ⟩
    exact (native_jacobian_kernel_iff hA hsol Z).mpr hZ

/-- Multiples of the basepoint lie in the actual Jacobian kernel, as
required for any later construction of its projective quotient. -/
theorem scalar_tangent_in_native_jacobian_kernel {G : GateLibrary} {t : ℕ}
    {A : LocalMatrix t} (hA : IsUnit A) (hsol : NativeTensorEquations G t A)
    (c : ℂ) : (fderiv ℂ (nativeEquationMap G t) A) (c • A) = 0 := by
  have h := (native_jacobian_kernel_iff hA hsol (c • (1 : LocalMatrix t))).mpr
    (scalar_collective_commutes G t c)
  simpa only [mul_smul_comm, mul_one] using h

end

end AdditiveDichotomyRebuild.InvertibleTensorLinearization
