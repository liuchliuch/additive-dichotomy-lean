import AdditiveDichotomyRebuild.InvertibleUnarySolutions

/-!
# Range and source projections of native tensor solutions

For any replica count `t`, the orthogonal projections onto the ranges of
`A` and `Aᴴ` satisfy `NativeTensorEquations G t` whenever `A` does. Both
projections have rank `Matrix.rank A`. No assumptions on the projective
tower or the three classes of libraries are required.

The spectral pseudoinverse `D` of `Aᴴ * A` inverts its nonzero eigenvalues
and fixes zero. The source projection is the spectral support of `Aᴴ * A`,
and the range projection is `A * D * Aᴴ`. Inverting finite products of
eigenvalues preserves the native equations, including at arity zero.
-/

namespace AdditiveDichotomyRebuild.TensorSolutionSupportProjections

open GateSemantics TensorFrameReflection ReplicaTensorEquations
open UnaryCharacterExactification SingularUnarySolutions InvertibleUnarySolutions
open scoped BigOperators Matrix

noncomputable section

/-! ## Zero-safe scalar calculus and literal tensor entries -/

/-- The actual indicator of a nonzero eigenvalue. -/
def supportValue (z : ℂ) : ℂ := if z = 0 then 0 else 1

theorem supportValue_eq_mul_inv (z : ℂ) : supportValue z = z * z⁻¹ := by
  classical
  by_cases hz : z = 0 <;> simp [supportValue, hz]

@[simp] theorem supportValue_idempotent (z : ℂ) :
    supportValue z * supportValue z = supportValue z := by
  classical
  by_cases hz : z = 0 <;> simp [supportValue, hz]

@[simp] theorem supportValue_mul (z : ℂ) : supportValue z * z = z := by
  classical
  by_cases hz : z = 0 <;> simp [supportValue, hz]

@[simp] theorem supportValue_mul_inv (z : ℂ) :
    supportValue z * z⁻¹ = z⁻¹ := by
  classical
  by_cases hz : z = 0 <;> simp [supportValue, hz]

@[simp] theorem star_supportValue (z : ℂ) : star (supportValue z) = supportValue z := by
  classical
  by_cases hz : z = 0 <;> simp [supportValue, hz]

/-- The tensor support indicator is the support of the product, also for
the empty product. Zero eigenvalues are not discarded or excluded. -/
theorem prod_supportValue {ι : Type*} [Fintype ι] (d : ι → ℂ) :
    (∏ i, supportValue (d i)) = supportValue (∏ i, d i) := by
  simp only [supportValue_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]

/-- This is a finite entry calculation, not a pseudoinverse-preservation
assumption. Complex inversion is total and sends zero to zero. -/
theorem commutes_homogeneous_diagonal_inv {n t : ℕ} (U : SiteMatrix n t)
    (d : Bits t → ℂ)
    (h : U * homogeneous (Matrix.diagonal d) n =
      homogeneous (Matrix.diagonal d) n * U) :
    U * homogeneous (Matrix.diagonal (fun x => (d x)⁻¹)) n =
      homogeneous (Matrix.diagonal (fun x => (d x)⁻¹)) n * U := by
  simp only [homogeneous_diagonal] at h ⊢
  ext y x
  have he := congrFun (congrFun h y) x
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he ⊢
  by_cases hu : U y x = 0
  · simp [hu]
  · have hp : (∏ i, d (x i)) = ∏ i, d (y i) := by
      apply mul_left_cancel₀ hu
      exact he.trans (mul_comm _ _)
    simp only [Finset.prod_inv_distrib]
    rw [hp, mul_comm]

/-- The corresponding zero/nonzero indicator calculation. This also
shows support compatibility with tensor powers directly. -/
theorem commutes_homogeneous_diagonal_support {n t : ℕ} (U : SiteMatrix n t)
    (d : Bits t → ℂ)
    (h : U * homogeneous (Matrix.diagonal d) n =
      homogeneous (Matrix.diagonal d) n * U) :
    U * homogeneous (Matrix.diagonal (fun x => supportValue (d x))) n =
      homogeneous (Matrix.diagonal (fun x => supportValue (d x))) n * U := by
  simp only [homogeneous_diagonal] at h ⊢
  ext y x
  have he := congrFun (congrFun h y) x
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he ⊢
  by_cases hu : U y x = 0
  · simp [hu]
  · have hp : (∏ i, d (x i)) = ∏ i, d (y i) := by
      apply mul_left_cancel₀ hu
      exact he.trans (mul_comm _ _)
    simp only [prod_supportValue, hp]
    exact mul_comm _ _

theorem commutes_homogeneous_spectral_inv {n t : ℕ} (U : SiteMatrix n t)
    {V : LocalMatrix t} (hV : IsUnitary V) (d : Bits t → ℂ)
    (h : U * homogeneous (conjugate V (Matrix.diagonal d)) n =
      homogeneous (conjugate V (Matrix.diagonal d)) n * U) :
    U * homogeneous (conjugate V (Matrix.diagonal (fun x => (d x)⁻¹))) n =
      homogeneous (conjugate V (Matrix.diagonal (fun x => (d x)⁻¹))) n * U := by
  let W := homogeneous V n
  have hW : IsUnitary W := homogeneous_unitary hV n
  simp only [homogeneous_conjugate] at h
  have hdiag := conjugate_commutes (conjTranspose_isUnitary hW) h
  rw [conjugate_adjoint_cancel hW] at hdiag
  have hinv := commutes_homogeneous_diagonal_inv (conjugate W.conjTranspose U) d hdiag
  have hout := conjugate_commutes hW hinv
  have hc : conjugate W (conjugate W.conjTranspose U) = U := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      conjugate_adjoint_cancel (conjTranspose_isUnitary hW) U
  simp only [hc] at hout
  simp only [homogeneous_conjugate]
  exact hout

/-! ## Spectral objects of the actual Hermitian matrix -/

def spectralUnitary {t : ℕ} (H : LocalMatrix t) (hH : H.IsHermitian) :
    LocalMatrix t := hH.eigenvectorUnitary

def spectralValue {t : ℕ} (H : LocalMatrix t) (hH : H.IsHermitian) (x : Bits t) : ℂ :=
  hH.eigenvalues x

def hermitianPseudoInverse {t : ℕ} (H : LocalMatrix t) (hH : H.IsHermitian) :
    LocalMatrix t := conjugate (spectralUnitary H hH)
      (Matrix.diagonal (fun x => (spectralValue H hH x)⁻¹))

def hermitianSupport {t : ℕ} (H : LocalMatrix t) (hH : H.IsHermitian) :
    LocalMatrix t := conjugate (spectralUnitary H hH)
      (Matrix.diagonal (fun x => supportValue (spectralValue H hH x)))

theorem spectralUnitary_isUnitary {t : ℕ} (H : LocalMatrix t) (hH : H.IsHermitian) :
    IsUnitary (spectralUnitary H hH) := hH.eigenvectorUnitary.property

theorem hermitian_spectral_reconstruct {t : ℕ} (H : LocalMatrix t)
    (hH : H.IsHermitian) :
    H = conjugate (spectralUnitary H hH) (Matrix.diagonal (spectralValue H hH)) := by
  change H = conjugate (hH.eigenvectorUnitary : LocalMatrix t)
    (Matrix.diagonal (fun x => (hH.eigenvalues x : ℂ)))
  simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def,
    RCLike.ofReal_eq_complex_ofReal, Matrix.star_eq_conjTranspose, conjugate]
    using hH.spectral_theorem

theorem conjugate_conjTranspose {ι : Type*} [Fintype ι]
    (V X : Matrix ι ι ℂ) :
    (conjugate V X).conjTranspose = conjugate V X.conjTranspose := by
  simp only [conjugate, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, mul_assoc]

theorem diagonal_conjTranspose_of_star_eq {ι : Type*} [DecidableEq ι]
    (d : ι → ℂ) (hd : ∀ x, star (d x) = d x) :
    (Matrix.diagonal d).conjTranspose = Matrix.diagonal d := by
  ext y x
  by_cases hxy : x = y
  · subst y
    simpa using hd x
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hxy, Ne.symm hxy]

theorem hermitianPseudoInverse_conjTranspose {t : ℕ} (H : LocalMatrix t)
    (hH : H.IsHermitian) :
    (hermitianPseudoInverse H hH).conjTranspose = hermitianPseudoInverse H hH := by
  unfold hermitianPseudoInverse
  rw [conjugate_conjTranspose, diagonal_conjTranspose_of_star_eq]
  intro x
  simp [spectralValue]

theorem hermitianSupport_conjTranspose {t : ℕ} (H : LocalMatrix t)
    (hH : H.IsHermitian) :
    (hermitianSupport H hH).conjTranspose = hermitianSupport H hH := by
  unfold hermitianSupport
  rw [conjugate_conjTranspose, diagonal_conjTranspose_of_star_eq]
  exact fun x => star_supportValue _

theorem hermitian_mul_pseudoInverse {t : ℕ} (H : LocalMatrix t)
    (hH : H.IsHermitian) : H * hermitianPseudoInverse H hH = hermitianSupport H hH := by
  calc
    _ = conjugate (spectralUnitary H hH) (Matrix.diagonal (spectralValue H hH)) *
        hermitianPseudoInverse H hH :=
      congrArg (fun X => X * hermitianPseudoInverse H hH)
        (hermitian_spectral_reconstruct H hH)
    _ = hermitianSupport H hH := by
      unfold hermitianPseudoInverse hermitianSupport
      rw [← conjugate_mul (spectralUnitary_isUnitary H hH), Matrix.diagonal_mul_diagonal]
      simp only [supportValue_eq_mul_inv]

theorem pseudoInverse_mul_hermitian {t : ℕ} (H : LocalMatrix t)
    (hH : H.IsHermitian) : hermitianPseudoInverse H hH * H = hermitianSupport H hH := by
  have he := congrArg Matrix.conjTranspose (hermitian_mul_pseudoInverse H hH)
  simpa only [Matrix.conjTranspose_mul, hermitianPseudoInverse_conjTranspose,
    hermitianSupport_conjTranspose, hH.eq] using he

theorem hermitianSupport_idempotent {t : ℕ} (H : LocalMatrix t)
    (hH : H.IsHermitian) : hermitianSupport H hH * hermitianSupport H hH =
      hermitianSupport H hH := by
  unfold hermitianSupport
  rw [← conjugate_mul (spectralUnitary_isUnitary H hH), Matrix.diagonal_mul_diagonal]
  simp only [supportValue_idempotent]

theorem hermitianSupport_mul_hermitian {t : ℕ} (H : LocalMatrix t)
    (hH : H.IsHermitian) : hermitianSupport H hH * H = H := by
  calc
    _ = hermitianSupport H hH *
        conjugate (spectralUnitary H hH) (Matrix.diagonal (spectralValue H hH)) :=
      congrArg (fun X => hermitianSupport H hH * X)
        (hermitian_spectral_reconstruct H hH)
    _ = conjugate (spectralUnitary H hH) (Matrix.diagonal (spectralValue H hH)) := by
      unfold hermitianSupport
      rw [← conjugate_mul (spectralUnitary_isUnitary H hH), Matrix.diagonal_mul_diagonal]
      simp only [supportValue_mul]
    _ = H := (hermitian_spectral_reconstruct H hH).symm

theorem hermitian_mul_support {t : ℕ} (H : LocalMatrix t)
    (hH : H.IsHermitian) : H * hermitianSupport H hH = H := by
  have he := congrArg Matrix.conjTranspose (hermitianSupport_mul_hermitian H hH)
  simpa only [Matrix.conjTranspose_mul, hermitianSupport_conjTranspose, hH.eq] using he

theorem hermitianSupport_mul_pseudoInverse {t : ℕ} (H : LocalMatrix t)
    (hH : H.IsHermitian) : hermitianSupport H hH * hermitianPseudoInverse H hH =
      hermitianPseudoInverse H hH := by
  unfold hermitianSupport hermitianPseudoInverse
  rw [← conjugate_mul (spectralUnitary_isUnitary H hH), Matrix.diagonal_mul_diagonal]
  simp only [supportValue_mul_inv]

/-- The only premise is the native equation of this actual H and its
Hermitian identity. The spectral data and tensor calculation are derived. -/
theorem native_hermitianPseudoInverse {G : GateLibrary} {t : ℕ}
    {H : LocalMatrix t} (hH : H.IsHermitian) (hsol : NativeTensorEquations G t H) :
    NativeTensorEquations G t (hermitianPseudoInverse H hH) := by
  intro g
  apply commutes_homogeneous_spectral_inv _ (spectralUnitary_isUnitary H hH)
  rw [← hermitian_spectral_reconstruct H hH]
  exact hsol g

theorem native_hermitianSupport {G : GateLibrary} {t : ℕ}
    {H : LocalMatrix t} (hH : H.IsHermitian) (hsol : NativeTensorEquations G t H) :
    NativeTensorEquations G t (hermitianSupport H hH) := by
  rw [← hermitian_mul_pseudoInverse H hH]
  exact native_mul hsol (native_hermitianPseudoInverse hH hsol)

/-! ## The actual Gram kernel and the two projections -/

theorem gram_isHermitian {t : ℕ} (A : LocalMatrix t) :
    (A.conjTranspose * A).IsHermitian := by
  change (A.conjTranspose * A).conjTranspose = A.conjTranspose * A
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The zero norm-square argument for this A, not a generic supplied
positivity or kernel oracle. `hermitianPair_self_ne_zero` is a finite sum
of coordinate norm squares in `SingularUnarySolutions`. -/
theorem gram_mulVec_eq_zero_iff {t : ℕ} (A : LocalMatrix t) (x : Bits t → ℂ) :
    (A.conjTranspose * A).mulVec x = 0 ↔ A.mulVec x = 0 := by
  constructor
  · intro hzero
    by_contra hnonzero
    apply hermitianPair_self_ne_zero hnonzero
    calc
      hermitianPair (A.mulVec x) (A.mulVec x) =
          hermitianPair x (A.conjTranspose.mulVec (A.mulVec x)) :=
        (hermitianPair_adjoint A x (A.mulVec x)).symm
      _ = hermitianPair x ((A.conjTranspose * A).mulVec x) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by simp [hzero, hermitianPair]
  · intro hzero
    rw [← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]

def gramPseudoInverse {t : ℕ} (A : LocalMatrix t) : LocalMatrix t :=
  hermitianPseudoInverse (A.conjTranspose * A) (gram_isHermitian A)

def sourceProjection {t : ℕ} (A : LocalMatrix t) : LocalMatrix t :=
  hermitianSupport (A.conjTranspose * A) (gram_isHermitian A)

def rangeProjection {t : ℕ} (A : LocalMatrix t) : LocalMatrix t :=
  A * gramPseudoInverse A * A.conjTranspose

theorem sourceProjection_eq_gram_mul {t : ℕ} (A : LocalMatrix t) :
    sourceProjection A = (A.conjTranspose * A) * gramPseudoInverse A :=
  (hermitian_mul_pseudoInverse _ _).symm

theorem sourceProjection_eq_mul_gram {t : ℕ} (A : LocalMatrix t) :
    sourceProjection A = gramPseudoInverse A * (A.conjTranspose * A) :=
  (pseudoInverse_mul_hermitian _ _).symm

theorem sourceProjection_conjTranspose {t : ℕ} (A : LocalMatrix t) :
    (sourceProjection A).conjTranspose = sourceProjection A :=
  hermitianSupport_conjTranspose _ _

theorem sourceProjection_idempotent {t : ℕ} (A : LocalMatrix t) :
    sourceProjection A * sourceProjection A = sourceProjection A :=
  hermitianSupport_idempotent _ _

/-- The Gram support acts as identity on the right of A. The proof tests
the actual columns of its complement in the actual Gram kernel. -/
theorem mul_sourceProjection {t : ℕ} (A : LocalMatrix t) :
    A * sourceProjection A = A := by
  have hgram : (A.conjTranspose * A) * (1 - sourceProjection A) = 0 := by
    rw [mul_sub, mul_one, show (A.conjTranspose * A) * sourceProjection A =
      A.conjTranspose * A from hermitian_mul_support _ _, sub_self]
  have hkill : A * (1 - sourceProjection A) = 0 := by
    ext i j
    let x : Bits t → ℂ := fun k => (1 - sourceProjection A) k j
    have hx : (A.conjTranspose * A).mulVec x = 0 := by
      funext k
      exact congrArg (fun M : LocalMatrix t => M k j) hgram
    have haz := (gram_mulVec_eq_zero_iff A x).mp hx
    exact congrFun haz i
  rw [mul_sub, mul_one] at hkill
  exact (sub_eq_zero.mp hkill).symm

theorem sourceProjection_mul_adjoint {t : ℕ} (A : LocalMatrix t) :
    sourceProjection A * A.conjTranspose = A.conjTranspose := by
  have he := congrArg Matrix.conjTranspose (mul_sourceProjection A)
  simpa only [Matrix.conjTranspose_mul, sourceProjection_conjTranspose] using he

theorem rangeProjection_conjTranspose {t : ℕ} (A : LocalMatrix t) :
    (rangeProjection A).conjTranspose = rangeProjection A := by
  simp only [rangeProjection, gramPseudoInverse, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hermitianPseudoInverse_conjTranspose, mul_assoc]

theorem rangeProjection_mul {t : ℕ} (A : LocalMatrix t) :
    rangeProjection A * A = A := by
  calc
    _ = A * (gramPseudoInverse A * (A.conjTranspose * A)) := by
      simp only [rangeProjection, mul_assoc]
    _ = A * sourceProjection A := by rw [← sourceProjection_eq_mul_gram]
    _ = A := mul_sourceProjection A

theorem rangeProjection_idempotent {t : ℕ} (A : LocalMatrix t) :
    rangeProjection A * rangeProjection A = rangeProjection A := by
  calc
    _ = (rangeProjection A * A) * gramPseudoInverse A * A.conjTranspose := by
      simp only [rangeProjection, mul_assoc]
    _ = rangeProjection A := by rw [rangeProjection_mul]; rfl

/-! ## Literal ranges, orthogonality, uniqueness, and actual matrix ranks -/

theorem sourceProjection_range {t : ℕ} (A : LocalMatrix t) :
    Set.range (sourceProjection A).mulVec = Set.range A.conjTranspose.mulVec := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(A * gramPseudoInverse A).mulVec y, ?_⟩
    rw [Matrix.mulVec_mulVec, ← mul_assoc, ← sourceProjection_eq_gram_mul]
  · rintro ⟨y, rfl⟩
    refine ⟨A.conjTranspose.mulVec y, ?_⟩
    rw [Matrix.mulVec_mulVec, sourceProjection_mul_adjoint]

theorem rangeProjection_range {t : ℕ} (A : LocalMatrix t) :
    Set.range (rangeProjection A).mulVec = Set.range A.mulVec := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(gramPseudoInverse A * A.conjTranspose).mulVec y, ?_⟩
    rw [Matrix.mulVec_mulVec, ← mul_assoc]
    rfl
  · rintro ⟨y, rfl⟩
    refine ⟨A.mulVec y, ?_⟩
    rw [Matrix.mulVec_mulVec, rangeProjection_mul]

/-- Concrete characterization of an orthogonal projection onto a specified
set of vectors. In applications that set is a literal matrix range. -/
def IsOrthogonalProjectionOnto {t : ℕ} (P : LocalMatrix t)
    (S : Set (Bits t → ℂ)) : Prop :=
  P.conjTranspose = P ∧ P * P = P ∧ Set.range P.mulVec = S

theorem projection_fixes_range {t : ℕ} {P : LocalMatrix t} (hP : P * P = P)
    {x : Bits t → ℂ} (hx : x ∈ Set.range P.mulVec) : P.mulVec x = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [Matrix.mulVec_mulVec, hP]

/-- Orthogonality is the actual finite complex inner-product equation. -/
theorem projection_error_orthogonal {t : ℕ} {P : LocalMatrix t}
    {S : Set (Bits t → ℂ)} (hP : IsOrthogonalProjectionOnto P S)
    (x : Bits t → ℂ) {y : Bits t → ℂ} (hy : y ∈ S) :
    hermitianPair y (x - P.mulVec x) = 0 := by
  have hyP : y ∈ Set.range P.mulVec := by rwa [hP.2.2]
  obtain ⟨z, rfl⟩ := hyP
  have herror : P.mulVec (x - P.mulVec x) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP.2.1, sub_self]
  calc
    hermitianPair (P.mulVec z) (x - P.mulVec x) =
        hermitianPair z (P.conjTranspose.mulVec (x - P.mulVec x)) :=
      (hermitianPair_adjoint P z _).symm
    _ = 0 := by rw [hP.1, herror]; simp [hermitianPair]

/-- Hence the construction is the actual unique orthogonal projection,
not just one matrix sharing a rank or a supplied invariant subspace. -/
theorem orthogonalProjection_unique {t : ℕ} {P Q : LocalMatrix t}
    {S : Set (Bits t → ℂ)} (hP : IsOrthogonalProjectionOnto P S)
    (hQ : IsOrthogonalProjectionOnto Q S) : P = Q := by
  have hPQ : P * Q = Q := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec]
    apply projection_fixes_range hP.2.1
    rw [hP.2.2, ← hQ.2.2]
    exact ⟨x, rfl⟩
  have hQP : Q * P = P := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec]
    apply projection_fixes_range hQ.2.1
    rw [hQ.2.2, ← hP.2.2]
    exact ⟨x, rfl⟩
  have hstar := congrArg Matrix.conjTranspose hPQ
  have hQP' : Q * P = Q := by
    simpa only [Matrix.conjTranspose_mul, hP.1, hQ.1] using hstar
  exact hQP.symm.trans hQP'

theorem sourceProjection_orthogonal {t : ℕ} (A : LocalMatrix t) :
    IsOrthogonalProjectionOnto (sourceProjection A) (Set.range A.conjTranspose.mulVec) :=
  ⟨sourceProjection_conjTranspose A, sourceProjection_idempotent A, sourceProjection_range A⟩

theorem rangeProjection_orthogonal {t : ℕ} (A : LocalMatrix t) :
    IsOrthogonalProjectionOnto (rangeProjection A) (Set.range A.mulVec) :=
  ⟨rangeProjection_conjTranspose A, rangeProjection_idempotent A, rangeProjection_range A⟩

/-- The `A D Aᴴ` formula is also the spectral support of the other Gram
matrix `A * Aᴴ`, by the uniqueness just proved. -/
theorem rangeProjection_eq_sourceProjection_adjoint {t : ℕ} (A : LocalMatrix t) :
    rangeProjection A = sourceProjection A.conjTranspose := by
  apply orthogonalProjection_unique (rangeProjection_orthogonal A)
  simpa only [Matrix.conjTranspose_conjTranspose] using
    sourceProjection_orthogonal A.conjTranspose

/-- Equal rank follows from the actual factorizations and retraction
identities, not an external assertion that the Gram rank is correct. -/
theorem sourceProjection_rank {t : ℕ} (A : LocalMatrix t) :
    Matrix.rank (sourceProjection A) = Matrix.rank A := by
  apply le_antisymm
  · rw [sourceProjection_eq_gram_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · calc
      Matrix.rank A = Matrix.rank (A * sourceProjection A) := by rw [mul_sourceProjection]
      _ ≤ Matrix.rank (sourceProjection A) := Matrix.rank_mul_le_right _ _

theorem rangeProjection_rank {t : ℕ} (A : LocalMatrix t) :
    Matrix.rank (rangeProjection A) = Matrix.rank A := by
  apply le_antisymm
  · unfold rangeProjection
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
  · calc
      Matrix.rank A = Matrix.rank (rangeProjection A * A) := by rw [rangeProjection_mul]
      _ ≤ Matrix.rank (rangeProjection A) := Matrix.rank_mul_le_left _ _

/-! ## Native solutions, with no residual or nonsingularity assumptions -/

theorem native_sourceProjection {G : GateLibrary} {t : ℕ} {A : LocalMatrix t}
    (hA : NativeTensorEquations G t A) :
    NativeTensorEquations G t (sourceProjection A) :=
  native_hermitianSupport (gram_isHermitian A) (native_gram hA)

theorem native_rangeProjection {G : GateLibrary} {t : ℕ} {A : LocalMatrix t}
    (hA : NativeTensorEquations G t A) :
    NativeTensorEquations G t (rangeProjection A) :=
  native_mul (native_mul hA
    (native_hermitianPseudoInverse (gram_isHermitian A) (native_gram hA)))
    (native_adjoint hA)

/-- For every replica count, the orthogonal projections onto the ranges of `A`
and `Aᴴ` satisfy the same native equations as `A` and both have rank
`Matrix.rank A`. -/
theorem native_solution_support_projections {G : GateLibrary} {t : ℕ}
    {A : LocalMatrix t} (hA : NativeTensorEquations G t A) :
    IsOrthogonalProjectionOnto (rangeProjection A) (Set.range A.mulVec) ∧
    IsOrthogonalProjectionOnto (sourceProjection A) (Set.range A.conjTranspose.mulVec) ∧
    NativeTensorEquations G t (rangeProjection A) ∧
    NativeTensorEquations G t (sourceProjection A) ∧
    Matrix.rank (rangeProjection A) = Matrix.rank A ∧
    Matrix.rank (sourceProjection A) = Matrix.rank A :=
  ⟨rangeProjection_orthogonal A, sourceProjection_orthogonal A,
    native_rangeProjection hA, native_sourceProjection hA,
    rangeProjection_rank A, sourceProjection_rank A⟩

end

end AdditiveDichotomyRebuild.TensorSolutionSupportProjections
