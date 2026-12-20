import AdditiveDichotomyRebuild.SingularUnarySolutions
import AdditiveDichotomyRebuild.TensorSolutionFlows
import AdditiveDichotomyRebuild.UnarySymmetryGroups
import AdditiveDichotomyRebuild.CollectiveConservation

/-!
# Invertible unary solutions and the positive logarithm

For an invertible solution `A`, the spectral theorem gives a unitary
diagonalization of `Aᴴ * A` with positive eigenvalues. Applying `Real.log_prod`
to tensor entries shows that the spectral logarithm commutes collectively
with every gate. In the absence of a nonzero traceless Hermitian conserved
observable, the logarithm is scalar. Thus `A` is a nonzero scalar multiple
of a representative of `UnarySymmetryGroups.K`.

Projective finiteness at every width and the absence of a common monomial
frame imply the required conservation hypothesis. The complex collective
commutant also gives injectivity of the projective Jacobian directly,
without any finiteness or isolation assumption on the unary solutions.
Native gates of arity zero are included.
-/

namespace AdditiveDichotomyRebuild.InvertibleUnarySolutions

open GateSemantics TensorMonomialReflection TensorFrameReflection
open ReplicaTensorEquations InvertibleTensorLinearization TensorSolutionFlows
open SingularUnarySolutions UnaryCharacterExactification
open scoped BigOperators Matrix

open scoped Matrix.Norms.Elementwise ComplexOrder

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ## The hypothesis and actual closure operations -/

/-- Exactly the geometric residual hypothesis, on the existing t=1
matrix and collective insertion, with no scalar-unitarity premise. -/
def NoUnaryConservation (G : GateLibrary) : Prop :=
  ∀ Z : LocalMatrix 1, Z.conjTranspose = Z → Matrix.trace Z = 0 →
    CollectiveCommutes G 1 Z → Z = 0

@[simp] theorem homogeneous_adjoint {t : ℕ} (A : LocalMatrix t) (r : ℕ) :
    homogeneous A.conjTranspose r = (homogeneous A r).conjTranspose := by
  ext y x
  simp [homogeneous_apply, Matrix.conjTranspose_apply]

theorem homogeneous_unitary {t : ℕ} {V : LocalMatrix t}
    (hV : IsUnitary V) (r : ℕ) : IsUnitary (homogeneous V r) := by
  constructor
  · rw [← homogeneous_adjoint, ← homogeneous_mul, hV.1, homogeneous_one]
  · rw [← homogeneous_adjoint, ← homogeneous_mul, hV.2, homogeneous_one]

theorem native_mul {G : GateLibrary} {t : ℕ} {A B : LocalMatrix t}
    (hA : NativeTensorEquations G t A) (hB : NativeTensorEquations G t B) :
    NativeTensorEquations G t (A * B) := by
  intro g
  rw [homogeneous_mul]
  calc
    _ = (replicated t (G.matrix g) * homogeneous A (G.arity g)) *
        homogeneous B (G.arity g) := by rw [mul_assoc]
    _ = (homogeneous A (G.arity g) * replicated t (G.matrix g)) *
        homogeneous B (G.arity g) := by rw [hA g]
    _ = _ := by rw [mul_assoc, hB g, ← mul_assoc]

theorem native_adjoint {G : GateLibrary} {t : ℕ} {A : LocalMatrix t}
    (hA : NativeTensorEquations G t A) :
    NativeTensorEquations G t A.conjTranspose := by
  intro g
  rw [homogeneous_adjoint]
  exact unitary_commutes_adjoint (replicated_isUnitary t (G.unitary g)) (hA g)

theorem native_gram {G : GateLibrary} {t : ℕ} {A : LocalMatrix t}
    (hA : NativeTensorEquations G t A) :
    NativeTensorEquations G t (A.conjTranspose * A) := native_mul (native_adjoint hA) hA

/-! ## Conjugation and the genuine single-site sum -/

theorem conjugate_adjoint_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : IsUnitary V) (X : Matrix ι ι ℂ) :
    conjugate V.conjTranspose (conjugate V X) = X := by
  simp only [conjugate, Matrix.conjTranspose_conjTranspose]
  calc
    _ = (V.conjTranspose * V) * X * (V.conjTranspose * V) := by
      simp only [mul_assoc]
    _ = X := by rw [hV.1]; simp

theorem conjugate_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : IsUnitary V) : Function.Injective (conjugate V) := by
  intro X Y h
  have he := congrArg (conjugate V.conjTranspose) h
  simpa only [conjugate_adjoint_cancel hV] using he

theorem conjugate_commutes {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V X Y : Matrix ι ι ℂ} (hV : IsUnitary V) (h : X * Y = Y * X) :
    conjugate V X * conjugate V Y = conjugate V Y * conjugate V X := by
  rw [← conjugate_mul hV, ← conjugate_mul hV, h]

theorem homogeneous_conjugate {t : ℕ} (V X : LocalMatrix t) (r : ℕ) :
    homogeneous (conjugate V X) r = conjugate (homogeneous V r) (homogeneous X r) := by
  simp only [conjugate, homogeneous_mul, homogeneous_adjoint]

theorem singleSite_adjoint {t n : ℕ} (Z : LocalMatrix t) (i : Fin n) :
    singleSite Z.conjTranspose n i = (singleSite Z n i).conjTranspose := by
  ext y x
  simp [singleSite, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm, mul_comm]

theorem collective_adjoint {t : ℕ} (Z : LocalMatrix t) (n : ℕ) :
    collective Z.conjTranspose n = (collective Z n).conjTranspose := by
  simp only [collective, singleSite_adjoint, Matrix.conjTranspose_sum]

theorem collective_add {t : ℕ} (X Y : LocalMatrix t) (n : ℕ) :
    collective (X + Y) n = collective X n + collective Y n := by
  simp only [collective, singleSite_add, Finset.sum_add_distrib]

theorem collective_neg {t : ℕ} (X : LocalMatrix t) (n : ℕ) :
    collective (-X) n = -collective X n := by
  simpa using collective_smul (-1) X n

theorem collective_sub {t : ℕ} (X Y : LocalMatrix t) (n : ℕ) :
    collective (X - Y) n = collective X n - collective Y n := by
  simp only [sub_eq_add_neg, collective_add, collective_neg]

theorem collective_conjugate {t : ℕ} {V : LocalMatrix t}
    (hV : IsUnitary V) (Z : LocalMatrix t) (n : ℕ) :
    collective (conjugate V Z) n =
      conjugate (homogeneous V n) (collective Z n) := by
  have hsite (i : Fin n) : singleSite (conjugate V Z) n i =
      conjugate (homogeneous V n) (singleSite Z n i) := by
    rw [← tensorFamily_singleSite, ← tensorFamily_singleSite]
    change tensorFamily (fun j => if j = i then conjugate V Z else 1) =
      tensorFamily (fun _ => V) * tensorFamily (fun j => if j = i then Z else 1) *
        (homogeneous V n).conjTranspose
    rw [← homogeneous_adjoint, ← tensorFamily_const, ← tensorFamily_mul,
      ← tensorFamily_mul]
    congr 1
    funext j
    by_cases hji : j = i
    · simp only [hji, ite_true, conjugate]
    · simp only [hji, ite_false, mul_one, hV.2]
  simp only [collective, hsite]
  simp only [conjugate, Finset.mul_sum, Finset.sum_mul]

theorem collectiveCommutes_add {G : GateLibrary} {t : ℕ} {X Y : LocalMatrix t}
    (hX : CollectiveCommutes G t X) (hY : CollectiveCommutes G t Y) :
    CollectiveCommutes G t (X + Y) := by
  intro g
  rw [collective_add, mul_add, add_mul, hX g, hY g]

theorem collectiveCommutes_smul {G : GateLibrary} {t : ℕ} {X : LocalMatrix t}
    (hX : CollectiveCommutes G t X) (c : ℂ) : CollectiveCommutes G t (c • X) := by
  intro g
  rw [collective_smul, mul_smul_comm, smul_mul_assoc, hX g]

theorem collectiveCommutes_sub {G : GateLibrary} {t : ℕ} {X Y : LocalMatrix t}
    (hX : CollectiveCommutes G t X) (hY : CollectiveCommutes G t Y) :
    CollectiveCommutes G t (X - Y) := by
  intro g
  rw [collective_sub, mul_sub, sub_mul, hX g, hY g]

theorem collectiveCommutes_adjoint {G : GateLibrary} {t : ℕ} {X : LocalMatrix t}
    (hX : CollectiveCommutes G t X) : CollectiveCommutes G t X.conjTranspose := by
  intro g
  rw [collective_adjoint]
  exact unitary_commutes_adjoint (replicated_isUnitary t (G.unitary g)) (hX g)

/-! ## Tensor logarithms proved by actual diagonal entries -/

theorem tensorFamily_diagonal {t n : ℕ} (d : Fin n → Bits t → ℂ) :
    tensorFamily (fun i => Matrix.diagonal (d i)) =
      Matrix.diagonal (fun x : SiteBits n t => ∏ i, d i (x i)) := by
  classical
  ext y x
  by_cases h : y = x
  · subst y
    simp [tensorFamily, Matrix.diagonal_apply]
  · have hi : ∃ i, y i ≠ x i := by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hi
    simp only [tensorFamily, Matrix.diagonal_apply, if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem homogeneous_diagonal {t : ℕ} (d : Bits t → ℂ) (n : ℕ) :
    homogeneous (Matrix.diagonal d) n =
      Matrix.diagonal (fun x : SiteBits n t => ∏ i, d (x i)) :=
  tensorFamily_diagonal (fun _ => d)

theorem singleSite_diagonal {t n : ℕ} (d : Bits t → ℂ) (i : Fin n) :
    singleSite (Matrix.diagonal d) n i =
      Matrix.diagonal (fun x : SiteBits n t => d (x i)) := by
  classical
  rw [← tensorFamily_singleSite]
  have hf : (fun j : Fin n => if j = i then Matrix.diagonal d else 1) =
      (fun j => Matrix.diagonal (fun x => if j = i then d x else 1)) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [hf, tensorFamily_diagonal]
  congr 1
  funext x
  simp

theorem collective_diagonal {t : ℕ} (d : Bits t → ℂ) (n : ℕ) :
    collective (Matrix.diagonal d) n =
      Matrix.diagonal (fun x : SiteBits n t => ∑ i, d (x i)) := by
  classical
  ext y x
  simp only [collective, singleSite_diagonal, Matrix.sum_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- Equality of positive tensor eigenvalue products forces equality of
sums of their real logarithms, including the empty product/sum. -/
theorem sum_log_eq_of_prod_eq {n t : ℕ} («λ» : Bits t → ℝ)
    («hλ» : ∀ x, 0 < «λ» x) (x y : SiteBits n t)
    (hp : (∏ i, («λ» (x i) : ℂ)) = ∏ i, («λ» (y i) : ℂ)) :
    (∑ i, (Real.log («λ» (x i)) : ℂ)) = ∑ i, (Real.log («λ» (y i)) : ℂ) := by
  have hpr : (∏ i, «λ» (x i)) = ∏ i, «λ» (y i) := by exact_mod_cast hp
  have hl := congrArg Real.log hpr
  rw [Real.log_prod (fun i _ => ne_of_gt («hλ» (x i))),
    Real.log_prod (fun i _ => ne_of_gt («hλ» (y i)))] at hl
  exact_mod_cast hl

/-- The diagonal functional-calculus step is a literal matrix calculation.
No tensor logarithm or Lie-algebra preservation is supplied as a premise. -/
theorem commutes_collective_diagonal_log {n t : ℕ} (U : SiteMatrix n t)
    («λ» : Bits t → ℝ) («hλ» : ∀ x, 0 < «λ» x)
    (h : U * homogeneous (Matrix.diagonal (fun x => («λ» x : ℂ))) n =
      homogeneous (Matrix.diagonal (fun x => («λ» x : ℂ))) n * U) :
    U * collective (Matrix.diagonal (fun x => (Real.log («λ» x) : ℂ))) n =
      collective (Matrix.diagonal (fun x => (Real.log («λ» x) : ℂ))) n * U := by
  rw [homogeneous_diagonal] at h
  rw [collective_diagonal]
  ext y x
  have he := congrFun (congrFun h y) x
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he ⊢
  by_cases hu : U y x = 0
  · simp [hu]
  · have hp : (∏ i, («λ» (x i) : ℂ)) = ∏ i, («λ» (y i) : ℂ) := by
      apply mul_left_cancel₀ hu
      exact he.trans (mul_comm _ _)
    rw [sum_log_eq_of_prod_eq «λ» «hλ» x y hp, mul_comm]

/-- The same assertion after the actual unitary spectral change of basis. -/
theorem commutes_collective_spectral_log {n t : ℕ} (U : SiteMatrix n t)
    {V : LocalMatrix t} (hV : IsUnitary V) («λ» : Bits t → ℝ)
    («hλ» : ∀ x, 0 < «λ» x)
    (h : U * homogeneous (conjugate V (Matrix.diagonal (fun x => («λ» x : ℂ)))) n =
      homogeneous (conjugate V (Matrix.diagonal (fun x => («λ» x : ℂ)))) n * U) :
    U * collective (conjugate V (Matrix.diagonal
        (fun x => (Real.log («λ» x) : ℂ)))) n =
      collective (conjugate V (Matrix.diagonal
        (fun x => (Real.log («λ» x) : ℂ)))) n * U := by
  let W := homogeneous V n
  have hW : IsUnitary W := homogeneous_unitary hV n
  rw [homogeneous_conjugate] at h
  have hdiag := conjugate_commutes (conjTranspose_isUnitary hW) h
  rw [conjugate_adjoint_cancel hW] at hdiag
  have hlog := commutes_collective_diagonal_log (conjugate W.conjTranspose U) «λ» «hλ» hdiag
  have hout := conjugate_commutes hW hlog
  have hc : conjugate W (conjugate W.conjTranspose U) = U := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      conjugate_adjoint_cancel (conjTranspose_isUnitary hW) U
  rw [hc] at hout
  rw [collective_conjugate hV]
  exact hout

/-! ## An actual positive spectral witness, not a supplied diagonalization -/

theorem mulVec_injective_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) : Function.Injective A.mulVec := by
  rcases hA with ⟨a, rfl⟩
  intro x y h
  have hh := congrArg (((a⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ).mulVec) h
  simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using hh

/-- Positivity follows from the actual inverse, then diagonalization and
strictly positive eigenvalues follow from Mathlib's spectral theorem. -/
theorem gram_positive_spectrum {t : ℕ} {A : LocalMatrix t} (hA : IsUnit A) :
    ∃ V : LocalMatrix t, IsUnitary V ∧ ∃ «λ» : Bits t → ℝ,
      (∀ x, 0 < «λ» x) ∧
      A.conjTranspose * A = conjugate V (Matrix.diagonal (fun x => («λ» x : ℂ))) := by
  have hp : (A.conjTranspose * A).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self A (mulVec_injective_of_isUnit hA)
  let hH := hp.isHermitian
  refine ⟨(hH.eigenvectorUnitary : LocalMatrix t), ?_, hH.eigenvalues, ?_, ?_⟩
  · exact hH.eigenvectorUnitary.property
  · exact hp.eigenvalues_pos
  · simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal, Matrix.star_eq_conjTranspose, conjugate]
      using hH.spectral_theorem

/-! ## Removing only the scalar Hermitian part -/

/-- Hermitian scalarity is deduced by subtracting the actual normalized
trace and applying the no-conservation hypothesis to that difference. -/
theorem hermitian_collective_scalar {G : GateLibrary} (hG : NoUnaryConservation G)
    {Z : LocalMatrix 1} (hH : Z.conjTranspose = Z)
    (hc : CollectiveCommutes G 1 Z) : ∃ c : ℂ, Z = c • (1 : LocalMatrix 1) := by
  let c : ℂ := Matrix.trace Z / 2
  have htraceStar : star (Matrix.trace Z) = Matrix.trace Z := by
    rw [← Matrix.trace_conjTranspose, hH]
  have hcs : star c = c := by simp only [c, star_div₀, star_ofNat, htraceStar]
  have hherm : (Z - c • (1 : LocalMatrix 1)).conjTranspose =
      Z - c • (1 : LocalMatrix 1) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hH, hcs]
  have hcard : Fintype.card (Bits 1) = 2 := by simp [Bits, Bit]
  have htr : Matrix.trace (Z - c • (1 : LocalMatrix 1)) = 0 := by
    rw [Matrix.trace_sub, trace_smul, Matrix.trace_one, hcard]
    dsimp [c]
    ring
  have hz := hG _ hherm htr
    (collectiveCommutes_sub hc (scalar_collective_commutes G 1 c))
  exact ⟨c, sub_eq_zero.mp hz⟩

/-- Logarithms of the actual strictly positive eigenvalues are forced to
be equal. Exponentiating them proves scalarity of the actual Gram matrix. -/
theorem gram_eq_positive_scalar {G : GateLibrary} (hG : NoUnaryConservation G)
    {A : LocalMatrix 1} (hA : IsUnit A) (hsol : NativeTensorEquations G 1 A) :
    ∃ ρ : ℝ, 0 < ρ ∧ A.conjTranspose * A = (ρ : ℂ) • (1 : LocalMatrix 1) := by
  obtain ⟨V, hV, «λ», «hλ», hspec⟩ := gram_positive_spectrum hA
  let L : LocalMatrix 1 := conjugate V
    (Matrix.diagonal (fun x => (Real.log («λ» x) : ℂ)))
  have hdH : (Matrix.diagonal (fun x => (Real.log («λ» x) : ℂ))).conjTranspose =
      Matrix.diagonal (fun x => (Real.log («λ» x) : ℂ)) := by
    ext y x
    by_cases hyx : y = x
    · subst y
      simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hyx, Ne.symm hyx]
  have hLH : L.conjTranspose = L := by
    dsimp [L, conjugate]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hdH, mul_assoc]
  have hLC : CollectiveCommutes G 1 L := by
    intro g
    apply commutes_collective_spectral_log _ hV «λ» «hλ»
    rw [← hspec]
    exact native_gram hsol g
  obtain ⟨c, hc⟩ := hermitian_collective_scalar hG hLH hLC
  have hd : Matrix.diagonal (fun x => (Real.log («λ» x) : ℂ)) =
      c • (1 : LocalMatrix 1) := by
    have he := congrArg (conjugate V.conjTranspose) hc
    rw [show L = conjugate V (Matrix.diagonal (fun x => (Real.log («λ» x) : ℂ))) from rfl,
      conjugate_adjoint_cancel hV, conjugate_smul] at he
    simpa only [conjugate, mul_one, hV.1, Matrix.conjTranspose_conjTranspose] using he
  let x₀ : Bits 1 := fun _ => 0
  have hconstant (x : Bits 1) : «λ» x = «λ» x₀ := by
    have hx := congrArg (fun M : LocalMatrix 1 => M x x) hd
    have h0 := congrArg (fun M : LocalMatrix 1 => M x₀ x₀) hd
    have hx' : (Real.log («λ» x) : ℂ) = c := by simpa using hx
    have h0' : (Real.log («λ» x₀) : ℂ) = c := by simpa using h0
    have hlogs : Real.log («λ» x) = Real.log («λ» x₀) := by
      exact_mod_cast hx'.trans h0'.symm
    have he := congrArg Real.exp hlogs
    simpa only [Real.exp_log («hλ» x), Real.exp_log («hλ» x₀)] using he
  refine ⟨«λ» x₀, «hλ» x₀, ?_⟩
  have he : Matrix.diagonal (fun x => («λ» x : ℂ)) =
      («λ» x₀ : ℂ) • (1 : LocalMatrix 1) := by
    ext y x
    simp [Matrix.diagonal_apply, Matrix.one_apply, hconstant]
  rw [hspec, he, conjugate_smul]
  simp only [conjugate, mul_one, hV.2]

/-! ## Normalization and membership in the genuine projective group K -/

theorem isUnit_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) {c : ℂ} (hc : c ≠ 0) : IsUnit (c • A) := by
  rcases hA with ⟨a, rfl⟩
  refine ⟨{ val := c • (a : Matrix ι ι ℂ)
            inv := c⁻¹ • ((a⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)
            val_inv := ?_
            inv_val := ?_ }, rfl⟩
  · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Units.mul_inv,
      mul_inv_cancel₀ hc, inv_mul_cancel₀ hc, one_smul]
  · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Units.inv_mul,
      inv_mul_cancel₀ hc, mul_inv_cancel₀ hc, one_smul]

theorem unitary_of_isUnit_of_adjoint_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) (hl : A.conjTranspose * A = 1) :
    IsUnitary A := by
  rcases hA with ⟨a, rfl⟩
  refine ⟨hl, ?_⟩
  have he : (a : Matrix ι ι ℂ).conjTranspose =
      ((a⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
    calc
      _ = (a : Matrix ι ι ℂ).conjTranspose *
          ((a : Matrix ι ι ℂ) * ((a⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)) := by simp
      _ = _ := by rw [← mul_assoc, hl, one_mul]
  rw [he]
  simp

theorem scalar_unitary_of_no_conservation {G : GateLibrary} (hG : NoUnaryConservation G)
    {A : LocalMatrix 1} (hA : IsUnit A) (hsol : NativeTensorEquations G 1 A) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ W : LocalMatrix 1,
      IsUnitary W ∧ NativeTensorEquations G 1 W ∧ A = c • W := by
  obtain ⟨ρ, hρ, hgram⟩ := gram_eq_positive_scalar hG hA hsol
  let c : ℂ := Real.sqrt ρ
  have hc : c ≠ 0 := by
    change (Real.sqrt ρ : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr hρ))
  have hcs : star c = c := by simp [c]
  have hsq : c * c = (ρ : ℂ) := by
    dsimp [c]
    exact_mod_cast (Real.mul_self_sqrt (le_of_lt hρ))
  let W : LocalMatrix 1 := c⁻¹ • A
  have hW : IsUnitary W := by
    apply unitary_of_isUnit_of_adjoint_mul (isUnit_smul hA (inv_ne_zero hc))
    change (c⁻¹ • A).conjTranspose * (c⁻¹ • A) = 1
    rw [Matrix.conjTranspose_smul, star_inv₀, hcs, smul_mul_assoc,
      mul_smul_comm, smul_smul, hgram, smul_smul, ← hsq]
    have he : c⁻¹ * c⁻¹ * (c * c) = 1 := by field_simp [hc]
    rw [he, one_smul]
  refine ⟨c, hc, W, hW, nativeTensorEquations_smul hsol _, ?_⟩
  dsimp [W]
  rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- The exact native character equation is equivalent to commutation;
the unitary gate's adjoint is cancelled, never discarded. -/
theorem exactUnarySymmetry_iff_native (G : GateLibrary) (V : UnaryFrame) :
    ExactUnarySymmetry G V ↔ NativeTensorEquations G 1 (encodeUnaryMatrix V.matrix) := by
  rw [nativeTensorEquations_encode_iff]
  constructor
  · intro h g
    have he := h g
    change G.matrix g * tensorPower V.matrix (G.arity g) * (G.matrix g).conjTranspose =
      (1 : ℂ) • tensorPower V.matrix (G.arity g) at he
    have hh := congrArg (fun X => X * G.matrix g) he
    simpa only [one_smul, mul_assoc, (G.unitary g).1, mul_one] using hh
  · intro h g
    change G.matrix g * tensorPower V.matrix (G.arity g) * (G.matrix g).conjTranspose =
      (1 : ℂ) • tensorPower V.matrix (G.arity g)
    rw [h g, mul_assoc, (G.unitary g).2, mul_one, one_smul]

/-- Every invertible actual unary solution is a nonzero scalar multiple
of an actual representative of the existing subgroup K. -/
theorem invertible_native_is_scalar_K {G : GateLibrary} (hG : NoUnaryConservation G)
    {A : LocalMatrix 1} (hA : IsUnit A) (hsol : NativeTensorEquations G 1 A) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ u : UnarySymmetryGroups.U2,
      UnarySymmetryGroups.projectivize u ∈ UnarySymmetryGroups.K G ∧
      A = c • encodeUnaryMatrix (UnarySymmetryGroups.matrix u) := by
  obtain ⟨c, hc, W, hW, hsolW, hAW⟩ := scalar_unitary_of_no_conservation hG hA hsol
  let V : UnaryFrame := ⟨decodeUnaryMatrix W, reindex_isUnitary bitsOneEquiv.symm hW⟩
  refine ⟨c, hc, UnarySymmetryGroups.ofFrame V, ?_, ?_⟩
  · apply (UnarySymmetryGroups.frame_mem_K_iff G V).mpr
    apply (exactUnarySymmetry_iff_native G V).mpr
    simpa only [V, encode_decodeUnaryMatrix] using hsolW
  · simpa only [UnarySymmetryGroups.matrix_ofFrame, V, encode_decodeUnaryMatrix] using hAW

/-- The reverse direction has no no-conservation hypothesis. -/
theorem scalar_K_is_invertible_native {G : GateLibrary} {c : ℂ} (hc : c ≠ 0)
    (u : UnarySymmetryGroups.U2)
    (hu : UnarySymmetryGroups.projectivize u ∈ UnarySymmetryGroups.K G) :
    IsUnit (c • encodeUnaryMatrix (UnarySymmetryGroups.matrix u)) ∧
      NativeTensorEquations G 1 (c • encodeUnaryMatrix (UnarySymmetryGroups.matrix u)) := by
  have hunit : IsUnit (UnarySymmetryGroups.matrix u) := u.val.isUnit
  have hn := (exactUnarySymmetry_iff_native G (UnarySymmetryGroups.toFrame u)).mp
    ((UnarySymmetryGroups.projectivize_mem_K_iff G u).mp hu)
  exact ⟨isUnit_smul ((reindex_isUnit_iff bitsOneEquiv _).mpr hunit) hc,
    nativeTensorEquations_smul hn c⟩

theorem invertible_native_iff_scalar_K {G : GateLibrary} (hG : NoUnaryConservation G)
    (A : LocalMatrix 1) :
    (IsUnit A ∧ NativeTensorEquations G 1 A) ↔
      ∃ c : ℂ, c ≠ 0 ∧ ∃ u : UnarySymmetryGroups.U2,
        UnarySymmetryGroups.projectivize u ∈ UnarySymmetryGroups.K G ∧
        A = c • encodeUnaryMatrix (UnarySymmetryGroups.matrix u) := by
  constructor
  · rintro ⟨hA, hsol⟩
    exact invertible_native_is_scalar_K hG hA hsol
  · rintro ⟨c, hc, u, hu, rfl⟩
    exact scalar_K_is_invertible_native hc u hu

/-! ## Full complex tangents and the actual projective Jacobian -/

/-- No-conservation eliminates complex nonscalar tangents too: apply it
to the two Hermitian parts, not just to Hermitian tangent directions. -/
theorem collective_scalar_of_no_conservation {G : GateLibrary} (hG : NoUnaryConservation G)
    {Z : LocalMatrix 1} (hZ : CollectiveCommutes G 1 Z) :
    ∃ c : ℂ, Z = c • (1 : LocalMatrix 1) := by
  let R : LocalMatrix 1 := (1 / 2 : ℂ) • (Z + Z.conjTranspose)
  let J : LocalMatrix 1 := (-Complex.I / 2) • (Z - Z.conjTranspose)
  have hRH : R.conjTranspose = R := by
    simp only [R, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose]
    norm_num [add_comm]
  have hJH : J.conjTranspose = J := by
    ext y x
    simp only [J, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, star_mul, star_sub, star_star, star_div₀, star_neg,
      Complex.star_def, Complex.conj_conj, Complex.conj_I, map_ofNat]
    ring
  have hRC : CollectiveCommutes G 1 R :=
    collectiveCommutes_smul (collectiveCommutes_add hZ (collectiveCommutes_adjoint hZ)) _
  have hJC : CollectiveCommutes G 1 J :=
    collectiveCommutes_smul (collectiveCommutes_sub hZ (collectiveCommutes_adjoint hZ)) _
  have hdecomp : Z = R + Complex.I • J := by
    ext y x
    simp only [R, J, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hI := Complex.I_mul_I
    calc
      _ = (1 / 2 : ℂ) * (Z y x + Z.conjTranspose y x) +
          (-(Complex.I * Complex.I) / 2) * (Z y x - Z.conjTranspose y x) := by
            rw [hI]; ring
      _ = _ := by ring
  obtain ⟨a, ha⟩ := hermitian_collective_scalar hG hRH hRC
  obtain ⟨b, hb⟩ := hermitian_collective_scalar hG hJH hJC
  refine ⟨a + Complex.I * b, ?_⟩
  rw [hdecomp, ha, hb, smul_smul, add_smul]

/-- Kernel equality for the genuine Fréchet derivative, without a
projective-isolation or finite-K premise. -/
theorem unary_native_jacobian_kernel {G : GateLibrary} (hG : NoUnaryConservation G)
    {A : LocalMatrix 1} (hA : IsUnit A) (hsol : NativeTensorEquations G 1 A)
    (H : LocalMatrix 1) :
    (fderiv ℂ (nativeEquationMap G 1) A) H = 0 ↔ ∃ c : ℂ, H = c • A := by
  constructor
  · intro h
    obtain ⟨Z, rfl, hZ⟩ := (native_jacobian_kernel_iff_exists hA hsol H).mp h
    obtain ⟨c, rfl⟩ := collective_scalar_of_no_conservation hG hZ
    exact ⟨c, by rw [mul_smul_comm, mul_one]⟩
  · rintro ⟨c, rfl⟩
    exact scalar_tangent_in_native_jacobian_kernel hA hsol c

/-- The projective Jacobian is the existing chart Jacobian, with a proved
injectivity conclusion at every invertible solution and every nonzero chart. -/
theorem unary_chartJacobian_injective {G : GateLibrary} (hG : NoUnaryConservation G)
    {A : LocalMatrix 1} (hA : IsUnit A) (hsol : NativeTensorEquations G 1 A)
    {y x : Bits 1} (ha : A y x ≠ 0) :
    Function.Injective (chartJacobian G 1 A y x) := by
  intro H K hHK
  have hz : (fderiv ℂ (nativeEquationMap G 1) A)
      ((H : LocalMatrix 1) - (K : LocalMatrix 1)) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hHK
  obtain ⟨c, hc⟩ := (unary_native_jacobian_kernel hG hA hsol _).mp hz
  have hH : (H : LocalMatrix 1) y x = 0 := H.property
  have hK : (K : LocalMatrix 1) y x = 0 := K.property
  have he := congrArg (fun B : LocalMatrix 1 => B y x) hc
  have hca : c * A y x = 0 := by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hH, hK, sub_self] using he.symm
  have hc0 : c = 0 := (mul_eq_zero.mp hca).resolve_right ha
  apply Subtype.ext
  apply sub_eq_zero.mp
  simpa only [hc0, zero_smul] using hc

/-! ## Exact transport from the manuscript's residual hypotheses -/

/-- The two reconstructions use precisely the same physical single-site
operator, after the explicit length-one-bitstring change of coordinates. -/
theorem singleSite_encode_bridge (h : UnaryMatrix) {n : ℕ} (i : Fin n) :
    singleSite (encodeUnaryMatrix h) n i =
      reindex (siteOneEquiv n) (siteOneEquiv n)
        (GlobalCommonDiagonal.siteOperator i h) := by
  classical
  rw [← tensorFamily_singleSite]
  have hf : (fun j : Fin n => if j = i then encodeUnaryMatrix h else 1) =
      (fun j => encodeUnaryMatrix (if j = i then h else 1)) := by
    funext j
    by_cases hj : j = i
    · simp only [hj, ite_true]
    · simp only [hj, ite_false, encodeUnaryMatrix, reindex_one]
  rw [hf]
  ext y x
  rfl

theorem collective_encode_bridge (h : UnaryMatrix) (n : ℕ) :
    collective (encodeUnaryMatrix h) n =
      reindex (siteOneEquiv n) (siteOneEquiv n)
        (CollectiveConservation.collectiveOperator h n) := by
  ext y x
  simp only [collective, singleSite_encode_bridge,
    CollectiveConservation.collectiveOperator, reindex, Matrix.sum_apply]

theorem collectiveCommutes_encode_iff (G : GateLibrary) (h : UnaryMatrix) :
    CollectiveCommutes G 1 (encodeUnaryMatrix h) ↔
      CollectiveConservation.LibraryCollectivelyConserves G h := by
  constructor
  · intro hc g
    have he := hc g
    rw [replicated_one_bridge, collective_encode_bridge,
      ← reindex_mul, ← reindex_mul] at he
    exact reindex_injective (siteOneEquiv _) (siteOneEquiv _) he
  · intro hc g
    rw [replicated_one_bridge, collective_encode_bridge,
      ← reindex_mul, ← reindex_mul, hc g]

/-- Trace is preserved by the actual Bits 1 / Bit bijection. -/
theorem trace_decodeUnaryMatrix (Z : LocalMatrix 1) :
    Matrix.trace (decodeUnaryMatrix Z) = Matrix.trace Z :=
  sum_equiv bitsOneEquiv.symm (fun x => Z x x)

/-- No residual geometric hypothesis is hidden in this adapter: it uses
the other module's conservation theorem with its stated all-width and
not-monomial assumptions, and transports the actual matrices/equations. -/
theorem noUnaryConservation_of_not_monomial {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) : NoUnaryConservation G := by
  intro Z hH ht hc
  have hHd : (decodeUnaryMatrix Z).conjTranspose = decodeUnaryMatrix Z := by
    change (reindex bitsOneEquiv.symm bitsOneEquiv.symm Z).conjTranspose =
      reindex bitsOneEquiv.symm bitsOneEquiv.symm Z
    rw [← reindex_conjTranspose, hH]
  have htd : Matrix.trace (decodeUnaryMatrix Z) = 0 := by
    rw [trace_decodeUnaryMatrix, ht]
  have hcd : CollectiveConservation.LibraryCollectivelyConserves G
      (decodeUnaryMatrix Z) := by
    apply (collectiveCommutes_encode_iff G _).mp
    simpa only [encode_decodeUnaryMatrix] using hc
  have he := CollectiveConservation.conserved_eq_zero_of_not_monomial hf hm hHd htd hcd
  exact (decodeUnaryMatrix_eq_zero_iff Z).mp he

/-- If all projective width groups are finite and no common monomial frame
exists, the invertible unary solutions are the nonzero scalar multiples
of representatives of `UnarySymmetryGroups.K G`. -/
theorem residual_invertible_native_iff_scalar_K {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (A : LocalMatrix 1) :
    (IsUnit A ∧ NativeTensorEquations G 1 A) ↔
      ∃ c : ℂ, c ≠ 0 ∧ ∃ u : UnarySymmetryGroups.U2,
        UnarySymmetryGroups.projectivize u ∈ UnarySymmetryGroups.K G ∧
        A = c • encodeUnaryMatrix (UnarySymmetryGroups.matrix u) :=
  invertible_native_iff_scalar_K (noUnaryConservation_of_not_monomial hf hm) A

theorem residual_unary_chartJacobian_injective {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G)
    {A : LocalMatrix 1} (hA : IsUnit A) (hsol : NativeTensorEquations G 1 A)
    {y x : Bits 1} (ha : A y x ≠ 0) :
    Function.Injective (chartJacobian G 1 A y x) :=
  unary_chartJacobian_injective (noUnaryConservation_of_not_monomial hf hm) hA hsol ha

end

end AdditiveDichotomyRebuild.InvertibleUnarySolutions
