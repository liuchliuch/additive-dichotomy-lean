import AdditiveDichotomyRebuild.NativeUnaryBulkExclusion
import AdditiveDichotomyRebuild.MutualCommutantMultiplicity
import AdditiveDichotomyRebuild.FiniteCharacterMultiplicity

/-! Actual restriction and extension by zero on the Hilbert bulk. -/
namespace AdditiveDichotomyRebuild.RestrictedBulkCommutant
open scoped Matrix BigOperators
open ActualUnaryBulkExclusion BulkTensorGeometry BulkMatrixDensity BulkDensitySpectrum
open FiniteMomentCommutant MutualCommutantMultiplicity
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Extend a genuine bulk endomorphism by zero on the orthogonal complement. -/
def extend (B : Submodule ℂ H) : Module.End ℂ B →ₗ[ℂ] Module.End ℂ H where
  toFun T := B.subtype.comp (T.comp B.orthogonalProjectionOnto.toLinearMap)
  map_add' T S := by ext x; rfl
  map_smul' c T := by ext x; rfl

/-- Compress an ambient endomorphism, with both maps given explicitly. -/
def compress (B : Submodule ℂ H) : Module.End ℂ H →ₗ[ℂ] Module.End ℂ B where
  toFun T := B.orthogonalProjectionOnto.toLinearMap.comp (T.comp B.subtype)
  map_add' T S := by ext x; simp
  map_smul' c T := by ext x; simp

@[simp] theorem extend_apply (B : Submodule ℂ H) (T : Module.End ℂ B) (x : H) :
    extend B T x = (T (B.orthogonalProjectionOnto x) : H) := rfl

@[simp] theorem compress_apply (B : Submodule ℂ H) (T : Module.End ℂ H) (x : B) :
    compress B T x = B.orthogonalProjectionOnto (T x) := rfl

@[simp] theorem compress_extend (B : Submodule ℂ H) (T : Module.End ℂ B) :
    compress B (extend B T) = T := by
  ext x
  simp

theorem extend_injective (B : Submodule ℂ H) : Function.Injective (extend B) := by
  intro T S h
  simpa using congrArg (compress B) h

/-- Two-sided support, not just range containment. -/
def supported (B : Submodule ℂ H) : Submodule ℂ (Module.End ℂ H) where
  carrier := {T | B.starProjection.toLinearMap.comp T = T ∧
    T.comp B.starProjection.toLinearMap = T}
  zero_mem' := by simp
  add_mem' := by
    rintro T S ⟨hT, hT'⟩ ⟨hS, hS'⟩
    change _ = _ ∧ _ = _
    simp [LinearMap.comp_add, LinearMap.add_comp, hT, hT', hS, hS']
  smul_mem' := by
    rintro c T ⟨hT, hT'⟩
    change _ = _ ∧ _ = _
    simp [LinearMap.comp_smul, LinearMap.smul_comp, hT, hT']

theorem extend_mem_supported (B : Submodule ℂ H) (T : Module.End ℂ B) :
    extend B T ∈ supported B := by
  constructor
  · ext x
    exact B.starProjection_mem_subspace_eq_self (T (B.orthogonalProjectionOnto x))
  · ext x
    change (T (B.orthogonalProjectionOnto (B.starProjection x)) : H) = _
    rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rfl

theorem extend_compress (B : Submodule ℂ H) (T : Module.End ℂ H)
    (hT : T ∈ supported B) : extend B (compress B T) = T := by
  ext x
  have hleft := congrArg (fun f : Module.End ℂ H => f x) hT.1
  have hright := congrArg (fun f : Module.End ℂ H => f x) hT.2
  change B.starProjection (T (B.starProjection x)) = T x
  rw [show T (B.starProjection x) = T x from hright]
  exact hleft

/-- A genuine linear equivalence between End(B) and supported ambient maps. -/
def supportedEquiv (B : Submodule ℂ H) :
    Module.End ℂ B ≃ₗ[ℂ] supported B where
  toFun T := ⟨extend B T, extend_mem_supported B T⟩
  invFun T := compress B T.val
  left_inv := compress_extend B
  right_inv T := Subtype.ext (extend_compress B T.val T.property)
  map_add' _ _ := Subtype.ext (map_add (extend B) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (extend B) _ _)

variable {Γ : Type*} [Group Γ]

/-- Restriction to an actually invariant subspace. -/
def restrictedAction (σ : Representation ℂ Γ H) (B : Submodule ℂ H)
    (hB : ∀ g x, x ∈ B → σ g x ∈ B) : Representation ℂ Γ B :=
  ({ toSubmodule := B, apply_mem_toSubmodule := hB } : Subrepresentation σ).toRepresentation

@[simp] theorem restrictedAction_apply (σ : Representation ℂ Γ H) (B : Submodule ℂ H)
    (hB : ∀ g x, x ∈ B → σ g x ∈ B) (g : Γ) (x : B) :
    (restrictedAction σ B hB g x : H) = σ g x := rfl

@[simp] theorem compress_action (σ : Representation ℂ Γ H) (B : Submodule ℂ H)
    (hB : ∀ g x, x ∈ B → σ g x ∈ B) (g : Γ) :
    compress B (σ g) = restrictedAction σ B hB g := by
  ext x
  exact B.starProjection_eq_self_iff.mpr (hB g x x.property)

theorem extend_commutes_iff (ρ : Representation ℂ Γ H) (B : Subrepresentation ρ)
    (hP : ∀ g, B.toSubmodule.starProjection.toLinearMap.comp (ρ g) =
      (ρ g).comp B.toSubmodule.starProjection.toLinearMap)
    (T : Module.End ℂ B.toSubmodule) :
    extend B.toSubmodule T ∈ commutant ρ ↔ T ∈ commutant B.toRepresentation := by
  rw [mem_commutant_iff, mem_commutant_iff]
  constructor
  · intro h g
    ext x
    have he := congrArg (fun f : Module.End ℂ H => f x) (h g)
    have hfix : B.toSubmodule.orthogonalProjectionOnto (ρ g x) = B.toRepresentation g x := by
      apply Subtype.ext
      exact B.toSubmodule.starProjection_eq_self_iff.mpr (B.apply_mem_toSubmodule g x.property)
    change (T (B.toRepresentation g x) : H) = ρ g (T x)
    simpa only [LinearMap.comp_apply, extend_apply, hfix,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using he
  · intro h g
    ext x
    have hp := congrArg (fun f : Module.End ℂ H => f x) (hP g)
    have hp' : B.toSubmodule.orthogonalProjectionOnto (ρ g x) =
        B.toRepresentation g (B.toSubmodule.orthogonalProjectionOnto x) := by
      apply Subtype.ext
      exact hp
    change (T (B.toSubmodule.orthogonalProjectionOnto (ρ g x)) : H) =
      ρ g (T (B.toSubmodule.orthogonalProjectionOnto x))
    rw [hp']
    exact congrArg (fun f : Module.End ℂ B.toSubmodule =>
      (f (B.toSubmodule.orthogonalProjectionOnto x) : H)) (h g)

/-- Commuting unitary actions preserve the canonical exceptional complement.
This is derived from full invariance of the exceptional space. -/
theorem commuting_preserves_canonicalBulk {L : Type*} [Group L]
    (ρ : Representation ℂ Γ H) (hρ : CanonicalExceptionalSpace.IsUnitary ρ)
    (σ : Representation ℂ L H) (hσ : CanonicalExceptionalSpace.IsUnitary σ)
    (hc : ActionsCommute ρ σ) (D : ℕ) :
    ∀ l x, x ∈ (CanonicalExceptionalSpace.orthogonal ρ hρ
      (CanonicalExceptionalSpace.exceptional ρ D)).toSubmodule →
      σ l x ∈ (CanonicalExceptionalSpace.orthogonal ρ hρ
        (CanonicalExceptionalSpace.exceptional ρ D)).toSubmodule := by
  intro l x hx
  change x ∈ (CanonicalExceptionalSpace.exceptional ρ D).toSubmoduleᗮ at hx
  change σ l x ∈ (CanonicalExceptionalSpace.exceptional ρ D).toSubmoduleᗮ
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have hi : σ l (σ l⁻¹ y) = y := by simp
  rw [← hi, hσ l]
  apply hx
  apply CanonicalExceptionalSpace.commutant_preserves_exceptional ρ hρ D
    ⟨σ l⁻¹, (mem_commutant_iff ρ _).mpr (fun g => (hc g l⁻¹).symm)⟩ y hy

end Hilbert

section Matrix
variable {r Γ : Type*} [Fintype r] [DecidableEq r] [Group Γ]

@[simp] theorem toEuclideanLin_mul (A C : Matrix r r ℂ) :
    Matrix.toEuclideanLin (A * C) =
      (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin C) := by
  exact congrArg ContinuousLinearMap.toLinearMap (flattening_mul A C)

@[simp] theorem toEuclideanLin_one :
    Matrix.toEuclideanLin (1 : Matrix r r ℂ) = LinearMap.id := by
  ext x i
  simp [Matrix.toEuclideanLin]

/-- The actual Euclidean-coordinate representation of the given matrices. -/
def euclideanRepresentation (U : Γ →* Matrix r r ℂ) :
    Representation ℂ Γ (EuclideanSpace ℂ r) where
  toFun g := Matrix.toEuclideanLin (U g)
  map_one' := by
    change Matrix.toEuclideanLin (U 1) = LinearMap.id
    rw [map_one, toEuclideanLin_one]
  map_mul' g h := by
    change Matrix.toEuclideanLin (U (g * h)) = _
    rw [map_mul]
    exact toEuclideanLin_mul (U g) (U h)

@[simp] theorem euclideanRepresentation_apply (U : Γ →* Matrix r r ℂ) (g : Γ) :
    euclideanRepresentation U g = Matrix.toEuclideanLin (U g) := rfl

/-- Extend by zero and take the literal physical matrix. -/
def extendMatrix (B : Submodule ℂ (EuclideanSpace ℂ r)) :
    Module.End ℂ B →ₗ[ℂ] Matrix r r ℂ :=
  Matrix.toEuclideanLin.symm.toLinearMap.comp (extend B)

/-- Restrict the literal physical matrix after Hilbert compression. -/
def compressMatrix (B : Submodule ℂ (EuclideanSpace ℂ r)) :
    Matrix r r ℂ →ₗ[ℂ] Module.End ℂ B :=
  (compress B).comp Matrix.toEuclideanLin.toLinearMap

@[simp] theorem toEuclideanLin_extendMatrix (B : Submodule ℂ (EuclideanSpace ℂ r))
    (T : Module.End ℂ B) : Matrix.toEuclideanLin (extendMatrix B T) = extend B T :=
  LinearEquiv.apply_symm_apply _ _

@[simp] theorem compressMatrix_extendMatrix (B : Submodule ℂ (EuclideanSpace ℂ r))
    (T : Module.End ℂ B) : compressMatrix B (extendMatrix B T) = T := by
  change compress B (Matrix.toEuclideanLin (extendMatrix B T)) = T
  simp

@[simp] theorem toEuclideanLin_projection (B : Submodule ℂ (EuclideanSpace ℂ r)) :
    Matrix.toEuclideanLin (orthogonalProjectionMatrix B) = B.starProjection.toLinearMap :=
  LinearEquiv.apply_symm_apply _ _

theorem matrix_supported_iff (B : Submodule ℂ (EuclideanSpace ℂ r)) (A : Matrix r r ℂ) :
    (orthogonalProjectionMatrix B * A = A ∧ A * orthogonalProjectionMatrix B = A) ↔
      Matrix.toEuclideanLin A ∈ supported B := by
  change _ ↔ _ = _ ∧ _ = _
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · simpa only [toEuclideanLin_mul, toEuclideanLin_projection] using
        congrArg Matrix.toEuclideanLin hl
    · simpa only [toEuclideanLin_mul, toEuclideanLin_projection] using
        congrArg Matrix.toEuclideanLin hr
  · rintro ⟨hl, hr⟩
    constructor <;> apply Matrix.toEuclideanLin.injective
    · simpa only [toEuclideanLin_mul, toEuclideanLin_projection] using hl
    · simpa only [toEuclideanLin_mul, toEuclideanLin_projection] using hr

theorem matrix_commutes_iff (U : Γ →* Matrix r r ℂ) (A : Matrix r r ℂ) :
    (∀ g, U g * A = A * U g) ↔ Matrix.toEuclideanLin A ∈ commutant (euclideanRepresentation U) := by
  rw [mem_commutant_iff]
  constructor
  · intro h g
    simpa only [toEuclideanLin_mul, euclideanRepresentation_apply] using
      congrArg Matrix.toEuclideanLin (h g).symm
  · intro h g
    apply Matrix.toEuclideanLin.injective
    simpa only [toEuclideanLin_mul, euclideanRepresentation_apply] using (h g).symm

theorem subrepresentation_projection_commutes (U : Γ →* Matrix r r ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1) (B : Subrepresentation (euclideanRepresentation U)) :
    ∀ g, B.toSubmodule.starProjection.toLinearMap.comp (euclideanRepresentation U g) =
      (euclideanRepresentation U g).comp B.toSubmodule.starProjection.toLinearMap := by
  have h := invariant_projection_commutes U hU (orthogonalProjectionMatrix B.toSubmodule)
    (orthogonalProjectionMatrix_selfAdjoint B.toSubmodule)
    (orthogonalProjectionMatrix_idempotent B.toSubmodule) (by
      rw [range_orthogonalProjectionMatrix]
      exact B.apply_mem_toSubmodule)
  intro g
  simpa only [toEuclideanLin_mul, toEuclideanLin_projection, euclideanRepresentation_apply]
    using congrArg Matrix.toEuclideanLin (h g).symm

theorem compressMatrix_compression (B : Submodule ℂ (EuclideanSpace ℂ r))
    (A : Matrix r r ℂ) :
    compressMatrix B (orthogonalProjectionMatrix B * A * orthogonalProjectionMatrix B) =
      compressMatrix B A := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change B.starProjection (Matrix.toEuclideanLin
    (orthogonalProjectionMatrix B * A * orthogonalProjectionMatrix B) x) = _
  simp only [toEuclideanLin_mul, toEuclideanLin_projection, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, Submodule.starProjection_mem_subspace_eq_self]
  change B.starProjection (B.starProjection (Matrix.toEuclideanLin A x)) = _
  exact B.starProjection_eq_self_iff.mpr (B.starProjection_apply_mem _)

end Matrix

/-- Rescaling each listed ray by a nonzero number does not change its span. -/
theorem span_nonzero_smul_range {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : ι → V) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0) :
    Submodule.span ℂ (Set.range fun i => c i • f i) = Submodule.span ℂ (Set.range f) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have h := Submodule.smul_mem (Submodule.span ℂ (Set.range fun i => c i • f i))
      (c i)⁻¹ (Submodule.subset_span ⟨i, rfl⟩)
    rw [smul_smul, inv_mul_cancel₀ (hc i), one_smul] at h
    exact h

section Qubit
open GateSemantics
variable {Γ : Type*} [Group Γ] {n : ℕ}

theorem compressed_commutant_iff (U : Γ →* QubitMatrix n)
    (B : Submodule ℂ (EuclideanSpace ℂ (GateSemantics.Bits n))) (A : QubitMatrix n) :
    A ∈ compressedMatrixCommutant U (orthogonalProjectionMatrix B) ↔
      Matrix.toEuclideanLin A ∈ commutant (euclideanRepresentation U) ∧
      Matrix.toEuclideanLin A ∈ supported B := by
  rw [mem_compressedMatrixCommutant]
  exact and_congr (matrix_commutes_iff U A) (matrix_supported_iff B A)

/-- Extension by zero identifies the actual restricted commutant with the
actual supported physical-matrix commutant. -/
def bulkCommutantEquiv (U : Γ →* QubitMatrix n) (hU : ∀ g, (U g)ᴴ * U g = 1)
    (B : Subrepresentation (euclideanRepresentation U)) :
    commutant B.toRepresentation ≃ₗ[ℂ]
      compressedMatrixCommutant U (orthogonalProjectionMatrix B.toSubmodule) where
  toFun T := ⟨extendMatrix B.toSubmodule T.val, by
    rw [compressed_commutant_iff, toEuclideanLin_extendMatrix]
    exact ⟨(extend_commutes_iff _ B (subrepresentation_projection_commutes U hU B) T.val).mpr
      T.property, extend_mem_supported _ _⟩⟩
  invFun A := ⟨compressMatrix B.toSubmodule A.val, by
    have ha := (compressed_commutant_iff U B.toSubmodule A.val).mp A.property
    apply (extend_commutes_iff _ B (subrepresentation_projection_commutes U hU B) _).mp
    change extend B.toSubmodule (compress B.toSubmodule (Matrix.toEuclideanLin A.val)) ∈ _
    rw [extend_compress _ _ ha.2]
    exact ha.1⟩
  left_inv T := Subtype.ext (compressMatrix_extendMatrix _ _)
  right_inv A := by
    apply Subtype.ext
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_extendMatrix]
    exact extend_compress _ _ ((compressed_commutant_iff U B.toSubmodule A.val).mp A.property).2
  map_add' T S := Subtype.ext (map_add (extendMatrix B.toSubmodule) T.val S.val)
  map_smul' c T := Subtype.ext (map_smul (extendMatrix B.toSubmodule) c T.val)

/-- The displayed equivalence also computes the image submodule literally. -/
theorem map_compressed_commutant (U : Γ →* QubitMatrix n) (hU : ∀ g, (U g)ᴴ * U g = 1)
    (B : Subrepresentation (euclideanRepresentation U)) :
    (compressedMatrixCommutant U (orthogonalProjectionMatrix B.toSubmodule)).map
      (compressMatrix B.toSubmodule) = commutant B.toRepresentation := by
  ext T
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ((bulkCommutantEquiv U hU B).symm ⟨A, hA⟩).property
  · intro hT
    exact ⟨extendMatrix B.toSubmodule T,
      ((bulkCommutantEquiv U hU B) ⟨T, hT⟩).property, compressMatrix_extendMatrix _ _⟩

/-- Actual supported-matrix equality implies the actual restricted action-span
identity. Ray normalization is a checked scalar identity, not a span premise. -/
theorem commutant_eq_actionSpan_of_compressed {L : Type*} [Group L]
    (U : Γ →* QubitMatrix n) (hU : ∀ g, (U g)ᴴ * U g = 1)
    (B : Subrepresentation (euclideanRepresentation U))
    (σ : Representation ℂ L (EuclideanSpace ℂ (GateSemantics.Bits n)))
    (hσB : ∀ l x, x ∈ B.toSubmodule → σ l x ∈ B.toSubmodule)
    (A : L → QubitMatrix n) (c : L → ℂ) (hc : ∀ l, c l ≠ 0)
    (hA : ∀ l, Matrix.toEuclideanLin (A l) = c l • σ l)
    (heq : compressedMatrixCommutant U (orthogonalProjectionMatrix B.toSubmodule) =
      Submodule.span ℂ (Set.range fun l =>
        orthogonalProjectionMatrix B.toSubmodule * A l * orthogonalProjectionMatrix B.toSubmodule)) :
    commutant B.toRepresentation = actionSpan (restrictedAction σ B.toSubmodule hσB) := by
  rw [← map_compressed_commutant U hU B, heq, Submodule.map_span, ← Set.range_comp]
  have hr : (compressMatrix B.toSubmodule ∘ (fun l =>
      orthogonalProjectionMatrix B.toSubmodule * A l * orthogonalProjectionMatrix B.toSubmodule)) =
      fun l => c l • restrictedAction σ B.toSubmodule hσB l := by
    funext l
    rw [Function.comp_apply, compressMatrix_compression]
    change compress B.toSubmodule (Matrix.toEuclideanLin (A l)) = _
    rw [hA l, map_smul, compress_action]
  rw [hr, span_nonzero_smul_range _ c hc]
  rfl

end Qubit

section FiniteLift
open GateSemantics FiniteCharacterAsymptotics

/-- Literal tensor powers of the finite lift, before choosing Hilbert coordinates. -/
def tensorMatrixHom (L : Subgroup FiniteCharacterAsymptotics.U2) (n : ℕ) :
    L →* QubitMatrix n where
  toFun a := tensorPower (FiniteCharacterAsymptotics.matrix a.val) n
  map_one' := by simp
  map_mul' a b := by
    change tensorPower (FiniteCharacterAsymptotics.matrix (a.val * b.val)) n = _
    rw [FiniteCharacterAsymptotics.matrix_mul, FiniteCharacterMultiplicity.tensorPower_mul]

/-- The same tensor action as physicalRepresentation, in Euclidean coordinates. -/
def euclideanTensorRepresentation (L : Subgroup FiniteCharacterAsymptotics.U2) (n : ℕ) :
    Representation ℂ L (EuclideanSpace ℂ (GateSemantics.Bits n)) :=
  euclideanRepresentation (tensorMatrixHom L n)

/-- The literal Hilbert--Schmidt normalization of a unitary unary matrix. -/
def normalizedUnaryRay (a : FiniteCharacterAsymptotics.U2) :
    EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 (fun p => (1 / (Real.sqrt 2 : ℂ)) * FiniteCharacterAsymptotics.matrix a p.1 p.2)

theorem unaryNormalization_ne_zero : (1 / (Real.sqrt 2 : ℂ)) ≠ 0 := by
  exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))

/-- Every selected unary matrix is genuinely a unit Hilbert--Schmidt ray. -/
theorem normalizedUnaryRay_norm (a : FiniteCharacterAsymptotics.U2) :
    ‖normalizedUnaryRay a‖ = 1 := by
  have hc : ‖(1 / (Real.sqrt 2 : ℂ))‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨h0, h1⟩ := FiniteCharacterAsymptotics.unitary_column_norms
    (FiniteCharacterAsymptotics.matrix_isUnitary a)
  have hn : ‖normalizedUnaryRay a‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [normalizedUnaryRay, WithLp.ofLp_toLp, Fintype.sum_prod_type,
      Fin.sum_univ_two, norm_mul, mul_pow, hc]
    nlinarith
  nlinarith [norm_nonneg (normalizedUnaryRay a)]

/-- Normalization before tensoring contributes exactly the nonzero nth power. -/
theorem normalizedUnaryRay_matrixPower (a : FiniteCharacterAsymptotics.U2) (n : ℕ) :
    matrixPower n (legMatrix (Equiv.refl _) (normalizedUnaryRay a)) =
      (1 / (Real.sqrt 2 : ℂ)) ^ n • tensorPower (FiniteCharacterAsymptotics.matrix a) n := by
  ext y x
  simp [matrixPower, legMatrix, normalizedUnaryRay, tensorPower, Finset.prod_mul_distrib]

/-- Specialized source bridge: the actual compressed span of normalized finite
lift rays gives EndΓ(B) = span(L|B), including all scalar factors. -/
theorem commutant_eq_actionSpan_of_normalized_rays
    {Γ : Type*} [Group Γ] (L : Subgroup FiniteCharacterAsymptotics.U2) [Fintype L]
    (n : ℕ) (U : Γ →* QubitMatrix n) (hU : ∀ g, (U g)ᴴ * U g = 1)
    (B : Subrepresentation (euclideanRepresentation U))
    (hLB : ∀ l x, x ∈ B.toSubmodule → euclideanTensorRepresentation L n l x ∈ B.toSubmodule)
    (heq : compressedMatrixCommutant U (orthogonalProjectionMatrix B.toSubmodule) =
      compressedMatrixRaySpan n (orthogonalProjectionMatrix B.toSubmodule)
        (fun a : L => normalizedUnaryRay a.val)) :
    commutant B.toRepresentation =
      actionSpan (restrictedAction (euclideanTensorRepresentation L n) B.toSubmodule hLB) := by
  apply commutant_eq_actionSpan_of_compressed U hU B (euclideanTensorRepresentation L n) hLB
    (fun a : L => matrixPower n (legMatrix (Equiv.refl _) (normalizedUnaryRay a.val)))
    (fun _ => (1 / (Real.sqrt 2 : ℂ)) ^ n)
    (fun _ => pow_ne_zero _ unaryNormalization_ne_zero)
  · intro a
    rw [normalizedUnaryRay_matrixPower, map_smul]
    rfl
  · exact heq

end FiniteLift
end
end AdditiveDichotomyRebuild.RestrictedBulkCommutant
