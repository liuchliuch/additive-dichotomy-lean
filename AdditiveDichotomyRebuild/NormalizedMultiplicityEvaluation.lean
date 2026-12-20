import AdditiveDichotomyRebuild.ActualMultiplicitySubspace
import AdditiveDichotomyRebuild.MultiplicitySliceCompression

/-!
# The normalized evaluation slice of the actual Hom multiplicity

The multiplicity space below is the literal matrix-intertwiner subspace of
Euclidean space, with the inherited Hilbert–Schmidt inner product. Schur's
lemma, not a tensor decomposition or a scalar-Gram hypothesis, gives the
normalization by the positive square root of the simple type's dimension.
-/
namespace AdditiveDichotomyRebuild.NormalizedMultiplicityEvaluation

noncomputable section
open Representation Matrix
open scoped BigOperators ComplexConjugate
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {L G n v : Type*} [Group L] [Group G]
  [Fintype n] [Fintype v] [DecidableEq n] [DecidableEq v]

local instance euclideanInner (ι : Type*) [Fintype ι] :
    InnerProductSpace ℂ (EuclideanSpace ℂ ι) := PiLp.innerProductSpace (fun _ : ι => ℂ)

/-- Entrywise identification, retaining the Euclidean (Hilbert–Schmidt) metric. -/
def entries : EuclideanSpace ℂ (n × v) ≃ₗ[ℂ] Matrix n v ℂ where
  toFun x i j := x (i,j)
  invFun A := WithLp.toLp 2 (fun p => A p.1 p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Genuine L-intertwiners, realized with their inherited Hilbert–Schmidt metric. -/
def homSpace (σ : L →* Matrix.unitaryGroup n ℂ) (τ : L →* Matrix.unitaryGroup v ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (n × v)) where
  carrier := {x | ∀ a, entries x * (τ a).val = (σ a).val * entries x}
  zero_mem' := by simp
  add_mem' hx hy := by intro a; simp only [map_add, Matrix.add_mul, Matrix.mul_add, hx a, hy a]
  smul_mem' c x hx := by intro a; simp [map_smul, hx a]

abbrev Hom (σ : L →* Matrix.unitaryGroup n ℂ) (τ : L →* Matrix.unitaryGroup v ℂ) :=
  homSpace σ τ

/-- The actual rectangular matrix of a multiplicity vector. -/
abbrev homMatrix {σ : L →* Matrix.unitaryGroup n ℂ} {τ : L →* Matrix.unitaryGroup v ℂ}
    (f : Hom σ τ) : Matrix n v ℂ := entries f.val

@[simp] theorem homMatrix_add {σ : L →* Matrix.unitaryGroup n ℂ}
    {τ : L →* Matrix.unitaryGroup v ℂ} (f g : Hom σ τ) :
    homMatrix (f + g) = homMatrix f + homMatrix g := rfl

@[simp] theorem homMatrix_smul {σ : L →* Matrix.unitaryGroup n ℂ}
    {τ : L →* Matrix.unitaryGroup v ℂ} (c : ℂ) (f : Hom σ τ) :
    homMatrix (c • f) = c • homMatrix f := rfl

/-- The coordinate model is linearly equivalent to the actual representation Hom. -/
def homEquiv (σ : L →* Matrix.unitaryGroup n ℂ) (τ : L →* Matrix.unitaryGroup v ℂ) :
    Hom σ τ ≃ₗ[ℂ] IntertwiningMap
      (MultiplicityBellForms.representation τ) (MultiplicityBellForms.representation σ) where
  toFun f :=
    { toLinearMap := Matrix.toLin' (homMatrix f)
      isIntertwining' a := by
        change (Matrix.toLin' (homMatrix f)).comp (Matrix.toLin' (τ a).val) =
          (Matrix.toLin' (σ a).val).comp (Matrix.toLin' (homMatrix f))
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, f.property a] }
  invFun f := ⟨entries.symm (LinearMap.toMatrix' f.toLinearMap), by
    intro a
    apply Matrix.toLin'.injective
    have h := f.isIntertwining' a
    change f.toLinearMap.comp (Matrix.toLin' (τ a).val) =
      (Matrix.toLin' (σ a).val).comp f.toLinearMap at h
    simpa only [LinearEquiv.apply_symm_apply, Matrix.toLin'_mul,
      Matrix.toLin'_toMatrix'] using h⟩
  left_inv f := by apply Subtype.ext; apply entries.injective; simp [homMatrix]
  right_inv f := by apply IntertwiningMap.toLinearMap_injective; simp [homMatrix]
  map_add' _ _ := by apply IntertwiningMap.toLinearMap_injective; simp
  map_smul' _ _ := by apply IntertwiningMap.toLinearMap_injective; simp

@[simp] theorem homEquiv_apply (σ : L →* Matrix.unitaryGroup n ℂ)
    (τ : L →* Matrix.unitaryGroup v ℂ) (f : Hom σ τ) (x : v → ℂ) :
    homEquiv σ τ f x = (homMatrix f).mulVec x := rfl

/-- The inherited inner product is exactly tr(f†g), without a normalization factor. -/
theorem inner_eq_trace {σ : L →* Matrix.unitaryGroup n ℂ}
    {τ : L →* Matrix.unitaryGroup v ℂ} (f g : Hom σ τ) :
    inner ℂ f g = Matrix.trace ((homMatrix f).conjTranspose * homMatrix g) := by
  change inner ℂ f.val g.val = _
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, homMatrix, entries,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- Unitary L-actions make the adjoint of a genuine intertwiner an intertwiner. -/
theorem adjoint_intertwines {σ : L →* Matrix.unitaryGroup n ℂ}
    {τ : L →* Matrix.unitaryGroup v ℂ} (f : Hom σ τ) (a : L) :
    (homMatrix f).conjTranspose * (σ a).val = (τ a).val * (homMatrix f).conjTranspose := by
  have h := congrArg Matrix.conjTranspose (f.property a⁻¹)
  simpa [map_inv, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose] using h.symm

/-- Schur determines the Gram operator, including its exact Hilbert–Schmidt scalar. -/
theorem gram_eq_inner {σ : L →* Matrix.unitaryGroup n ℂ}
    {τ : L →* Matrix.unitaryGroup v ℂ} [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)] (f g : Hom σ τ) :
    (homMatrix f).conjTranspose * homMatrix g =
      (inner ℂ f g / (Fintype.card v : ℂ)) • (1 : Matrix v v ℂ) := by
  obtain ⟨c, hc⟩ := MultiplicityBellForms.commuting_eq_scalar τ
    ((homMatrix f).conjTranspose * homMatrix g) (fun a => by
      rw [Matrix.mul_assoc, g.property a, ← Matrix.mul_assoc,
        adjoint_intertwines f a, Matrix.mul_assoc])
  have ht := congrArg Matrix.trace hc
  rw [← inner_eq_trace, Matrix.trace_smul] at ht
  have hd : (Fintype.card v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he : c = inner ℂ f g / (Fintype.card v : ℂ) := by
    apply (eq_div_iff hd).mpr
    simpa [Matrix.trace_one, smul_eq_mul] using ht.symm
  simpa only [he] using hc

/-- Evaluation as an actual linear map to the original physical Hilbert space. -/
def evaluation (σ : L →* Matrix.unitaryGroup n ℂ) (τ : L →* Matrix.unitaryGroup v ℂ)
    (e : EuclideanSpace ℂ v) : Hom σ τ →ₗ[ℂ] EuclideanSpace ℂ n where
  toFun f := Matrix.toEuclideanLin (homMatrix f) e
  map_add' f g := by simp
  map_smul' c f := by simp

/-- Schur's Gram identity gives every evaluation matrix element. -/
theorem inner_evaluation {σ : L →* Matrix.unitaryGroup n ℂ}
    {τ : L →* Matrix.unitaryGroup v ℂ} [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (f g : Hom σ τ) (e w : EuclideanSpace ℂ v) :
    inner ℂ (evaluation σ τ e f) (evaluation σ τ w g) =
      (inner ℂ f g / (Fintype.card v : ℂ)) * inner ℂ e w := by
  change inner ℂ (Matrix.toEuclideanLin (homMatrix f) e)
    (Matrix.toEuclideanLin (homMatrix g) w) = _
  rw [← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, gram_eq_inner]
  simp [inner_smul_right]

/-- The source's positive, dimension-determined normalization. -/
def normalization (v : Type*) [Fintype v] : ℂ := (Real.sqrt (Fintype.card v) : ℂ)

@[simp] theorem star_normalization : star (normalization v) = normalization v := by
  simp [normalization]

theorem normalization_sq : normalization v * normalization v = (Fintype.card v : ℂ) := by
  unfold normalization
  exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Fintype.card v))

/-- The canonical normalized evaluation f ↦ √dim(V) f(e). -/
def normalizedEvaluation (σ : L →* Matrix.unitaryGroup n ℂ)
    (τ : L →* Matrix.unitaryGroup v ℂ) (e : EuclideanSpace ℂ v) :
    Hom σ τ →ₗ[ℂ] EuclideanSpace ℂ n := normalization v • evaluation σ τ e

/-- The normalization is proved isometric for every unit vector e. -/
def evaluationIsometry (σ : L →* Matrix.unitaryGroup n ℂ)
    (τ : L →* Matrix.unitaryGroup v ℂ) [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (e : EuclideanSpace ℂ v) (he : inner ℂ e e = 1) :
    Hom σ τ →ₗᵢ[ℂ] EuclideanSpace ℂ n :=
  (normalizedEvaluation σ τ e).isometryOfInner (by
    intro f g
    simp only [normalizedEvaluation, LinearMap.smul_apply, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_normalization, ← mul_assoc, normalization_sq,
      inner_evaluation, he, mul_one]
    have hd : (Fintype.card v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp)


/-- Evaluation respects the actual L-action, with no choice of isotypic tensor coordinates. -/
theorem evaluation_L {σ : L →* Matrix.unitaryGroup n ℂ}
    {τ : L →* Matrix.unitaryGroup v ℂ} (f : Hom σ τ)
    (e : EuclideanSpace ℂ v) (a : L) :
    Matrix.toEuclideanLin (σ a).val (normalizedEvaluation σ τ e f) =
      normalizedEvaluation σ τ (Matrix.toEuclideanLin (τ a).val e) f := by
  simp only [normalizedEvaluation, LinearMap.smul_apply, map_smul, evaluation]
  congr 1
  change (Matrix.toEuclideanLin (σ a).val).comp
    (Matrix.toEuclideanLin (homMatrix f)) e =
      (Matrix.toEuclideanLin (homMatrix f)).comp (Matrix.toEuclideanLin (τ a).val) e
  rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, f.property a]

/-- The exact unary compression coefficient is the actual matrix element of τ. -/
theorem evaluation_adjoint_unary (σ : L →* Matrix.unitaryGroup n ℂ)
    (τ : L →* Matrix.unitaryGroup v ℂ) [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (e : EuclideanSpace ℂ v) (a : L) :
    (normalizedEvaluation σ τ e).adjoint.comp
      ((Matrix.toEuclideanLin (σ a).val).comp (normalizedEvaluation σ τ e)) =
      (inner ℂ e (Matrix.toEuclideanLin (τ a).val e)) • LinearMap.id := by
  apply LinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.adjoint_inner_right, inner_smul_right]
  rw [evaluation_L]
  simp only [normalizedEvaluation, LinearMap.smul_apply, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_normalization, ← mul_assoc, normalization_sq,
    inner_evaluation]
  have hd : (Fintype.card v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

section CommutingAction
variable (ρ : G →* Matrix.unitaryGroup n ℂ)
  (σ : L →* Matrix.unitaryGroup n ℂ) (τ : L →* Matrix.unitaryGroup v ℂ)
  (hc : ∀ g a, (ρ g).val * (σ a).val = (σ a).val * (ρ g).val)

/-- Γ acts on the genuine Hom space by postcomposition. -/
def postcompose (g : G) : Hom σ τ →ₗ[ℂ] Hom σ τ where
  toFun f := ⟨entries.symm ((ρ g).val * homMatrix f), by
    intro a
    simp only [LinearEquiv.apply_symm_apply]
    rw [Matrix.mul_assoc, f.property a, ← Matrix.mul_assoc, hc g a, Matrix.mul_assoc]⟩
  map_add' f k := by apply Subtype.ext; simp [Matrix.mul_add]
  map_smul' c f := by apply Subtype.ext; simp

@[simp] theorem homMatrix_postcompose (g : G) (f : Hom σ τ) :
    homMatrix (postcompose ρ σ τ hc g f) = (ρ g).val * homMatrix f :=
  entries.apply_symm_apply _

/-- Postcomposition is a representation on the actual Hilbert–Schmidt Hom space. -/
def homRepresentation : Representation ℂ G (Hom σ τ) where
  toFun := postcompose ρ σ τ hc
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply entries.injective
    change homMatrix (postcompose ρ σ τ hc 1 f) = homMatrix f
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply entries.injective
    change homMatrix (postcompose ρ σ τ hc (g * h) f) =
      homMatrix (postcompose ρ σ τ hc g (postcompose ρ σ τ hc h f))
    simp [Matrix.mul_assoc]

/-- Γ preserves the inherited Hilbert–Schmidt metric; no finiteness of Γ is used. -/
theorem postcompose_inner (g : G) (f k : Hom σ τ) :
    inner ℂ (postcompose ρ σ τ hc g f) (postcompose ρ σ τ hc g k) = inner ℂ f k := by
  rw [inner_eq_trace, inner_eq_trace, homMatrix_postcompose, homMatrix_postcompose,
    Matrix.conjTranspose_mul]
  have hu : (ρ g).val.conjTranspose * (ρ g).val = 1 := (ρ g).property.1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ρ g).val.conjTranspose, hu, Matrix.one_mul]

/-- The canonical normalized evaluation intertwines Γ exactly. -/
theorem normalizedEvaluation_intertwines (e : EuclideanSpace ℂ v) (g : G) :
    (Matrix.toEuclideanLin (ρ g).val).comp (normalizedEvaluation σ τ e) =
      (normalizedEvaluation σ τ e).comp (postcompose ρ σ τ hc g) := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, normalizedEvaluation, LinearMap.smul_apply,
    map_smul, evaluation]
  congr 1
  exact (LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 (ρ g).val (homMatrix f)) e).symm


/-- Commuting representation matrices induce commuting linear actions. -/
theorem actionsCommute
    (hc : ∀ g a, (ρ g).val * (σ a).val = (σ a).val * (ρ g).val) : MutualCommutantMultiplicity.ActionsCommute
    (MultiplicityBellForms.representation ρ) (MultiplicityBellForms.representation σ) := by
  intro g a
  change (Matrix.toLin' (ρ g).val).comp (Matrix.toLin' (σ a).val) =
    (Matrix.toLin' (σ a).val).comp (Matrix.toLin' (ρ g).val)
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hc g a]

/-- The Hilbert–Schmidt coordinate model is equivariantly the genuine Hom multiplicity. -/
def actualMultiplicityEquiv : Representation.Equiv (homRepresentation ρ σ τ hc)
    (MutualCommutantMultiplicity.multiplicityRepresentation
      (MultiplicityBellForms.representation ρ) (MultiplicityBellForms.representation σ)
      (actionsCommute ρ σ hc) (MultiplicityBellForms.representation τ)) where
  toLinearEquiv := homEquiv σ τ
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply IntertwiningMap.toLinearMap_injective
    apply LinearMap.ext
    intro x
    change Matrix.toLin' (homMatrix (postcompose ρ σ τ hc g f)) x =
      Matrix.toLin' (ρ g).val (Matrix.toLin' (homMatrix f) x)
    rw [homMatrix_postcompose, Matrix.toLin'_mul]
    rfl

/-- The invertible Γ-action on Hom, with inverse given by the inverse group element. -/
def homActionEquiv (g : G) : Hom σ τ ≃ₗ[ℂ] Hom σ τ where
  toLinearMap := postcompose ρ σ τ hc g
  invFun := postcompose ρ σ τ hc g⁻¹
  left_inv f := by
    change homRepresentation ρ σ τ hc g⁻¹ (homRepresentation ρ σ τ hc g f) = f
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv f := by
    change homRepresentation ρ σ τ hc g (homRepresentation ρ σ τ hc g⁻¹ f) = f
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

/-- The actual Γ-action is a unitary action for the inherited Hom metric. -/
def homActionIsometry (g : G) : Hom σ τ ≃ₗᵢ[ℂ] Hom σ τ :=
  (homActionEquiv ρ σ τ hc g).isometryOfInner (postcompose_inner ρ σ τ hc g)

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- An orthonormal coordinate realization of the genuine multiplicity action. -/
def coordinateRepresentation (b : OrthonormalBasis m ℂ (Hom σ τ)) :
    G →* Matrix.unitaryGroup m ℂ where
  toFun g := ⟨LinearMap.toMatrix b.toBasis b.toBasis (postcompose ρ σ τ hc g),
    (homActionIsometry ρ σ τ hc g).toMatrix_mem_unitaryGroup b b⟩
  map_one' := by
    apply Subtype.ext
    change LinearMap.toMatrix b.toBasis b.toBasis (homRepresentation ρ σ τ hc 1) = 1
    rw [map_one]
    exact LinearMap.toMatrix_id _
  map_mul' g h := by
    apply Subtype.ext
    change LinearMap.toMatrix b.toBasis b.toBasis (homRepresentation ρ σ τ hc (g*h)) = _
    rw [map_mul, LinearMap.toMatrix_mul]
    rfl

/-- Coordinates preserve the actual Γ-module, not merely its dimension. -/
def coordinateHomEquiv (b : OrthonormalBasis m ℂ (Hom σ τ)) :
    Representation.Equiv (MultiplicityBellForms.representation
      (coordinateRepresentation ρ σ τ hc b)) (homRepresentation ρ σ τ hc) where
  toLinearEquiv := b.toBasis.equivFun.symm
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply b.toBasis.equivFun.injective
    change b.toBasis.equivFun (b.toBasis.equivFun.symm
      ((LinearMap.toMatrix b.toBasis b.toBasis (postcompose ρ σ τ hc g)).mulVec x)) =
      b.toBasis.equivFun (postcompose ρ σ τ hc g (b.toBasis.equivFun.symm x))
    rw [LinearEquiv.apply_symm_apply]
    simpa only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
      (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis
        (postcompose ρ σ τ hc g) (b.toBasis.equivFun.symm x))

/-- The unitary coordinate representation is representation-isomorphic to the actual Hom. -/
def coordinateActualMultiplicityEquiv (b : OrthonormalBasis m ℂ (Hom σ τ)) :
    Representation.Equiv (MultiplicityBellForms.representation
      (coordinateRepresentation ρ σ τ hc b))
      (MutualCommutantMultiplicity.multiplicityRepresentation
        (MultiplicityBellForms.representation ρ) (MultiplicityBellForms.representation σ)
        (actionsCommute ρ σ hc) (MultiplicityBellForms.representation τ)) :=
  (coordinateHomEquiv ρ σ τ hc b).trans (actualMultiplicityEquiv ρ σ τ hc)

/-- Irreducibility transfers from the genuine multiplicity representation to its unitary coordinates. -/
theorem coordinateRepresentation_irreducible
    [IsIrreducible (MutualCommutantMultiplicity.multiplicityRepresentation
      (MultiplicityBellForms.representation ρ) (MultiplicityBellForms.representation σ)
      (actionsCommute ρ σ hc) (MultiplicityBellForms.representation τ))]
    (b : OrthonormalBasis m ℂ (Hom σ τ)) :
    IsIrreducible (MultiplicityBellForms.representation (coordinateRepresentation ρ σ τ hc b)) := by
  let R := MultiplicityBellForms.representation (coordinateRepresentation ρ σ τ hc b)
  let S := MutualCommutantMultiplicity.multiplicityRepresentation
    (MultiplicityBellForms.representation ρ) (MultiplicityBellForms.representation σ)
    (actionsCommute ρ σ hc) (MultiplicityBellForms.representation τ)
  let E : Representation.Equiv R S := coordinateActualMultiplicityEquiv ρ σ τ hc b
  apply (irreducible_iff_isSimpleModule_asModule _).mpr
  let F : R.asModule →ₗ[MonoidAlgebra ℂ G] S.asModule :=
    IntertwiningMap.equivLinearMapAsModule R S E.toIntertwiningMap
  apply IsSimpleModule.congr (N := S.asModule)
  exact
    { toFun := E.toLinearEquiv
      invFun := E.toLinearEquiv.symm
      left_inv := E.toLinearEquiv.left_inv
      right_inv := E.toLinearEquiv.right_inv
      map_add' := E.toLinearEquiv.map_add
      map_smul' := F.map_smul }

/-- The literal rectangular matrix of normalized evaluation. -/
def sliceMatrix (b : OrthonormalBasis m ℂ (Hom σ τ)) (e : EuclideanSpace ℂ v) :
    Matrix n m ℂ :=
  LinearMap.toMatrix b.toBasis (EuclideanSpace.basisFun n ℂ).toBasis
    (normalizedEvaluation σ τ e)

/-- The required rectangular-isometry equation is a theorem of Schur normalization. -/
theorem sliceMatrix_isometry [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (b : OrthonormalBasis m ℂ (Hom σ τ))
    (e : EuclideanSpace ℂ v) (he : inner ℂ e e = 1) :
    (sliceMatrix σ τ b e).conjTranspose * sliceMatrix σ τ b e = 1 := by
  have h := congrArg (LinearMap.toMatrix b.toBasis b.toBasis)
    (evaluationIsometry σ τ e he).adjoint_comp_self'
  rw [LinearMap.toMatrix_id] at h
  rw [LinearMap.toMatrix_comp b.toBasis (EuclideanSpace.basisFun n ℂ).toBasis b.toBasis,
    LinearMap.toMatrix_adjoint b (EuclideanSpace.basisFun n ℂ)] at h
  simpa [sliceMatrix, evaluationIsometry] using h

/-- The exact Γ intertwining equation needed by the downstream compression theorem. -/
theorem sliceMatrix_intertwines (b : OrthonormalBasis m ℂ (Hom σ τ))
    (e : EuclideanSpace ℂ v) (g : G) :
    (ρ g).val * sliceMatrix σ τ b e =
      sliceMatrix σ τ b e * (coordinateRepresentation ρ σ τ hc b g).val := by
  have h := congrArg
    (LinearMap.toMatrix b.toBasis (EuclideanSpace.basisFun n ℂ).toBasis)
    (normalizedEvaluation_intertwines ρ σ τ hc e g)
  rw [LinearMap.toMatrix_comp b.toBasis (EuclideanSpace.basisFun n ℂ).toBasis
      (EuclideanSpace.basisFun n ℂ).toBasis,
    LinearMap.toMatrix_comp b.toBasis b.toBasis
      (EuclideanSpace.basisFun n ℂ).toBasis] at h
  simpa [sliceMatrix, coordinateRepresentation,
    Matrix.toEuclideanLin_eq_toLin_orthonormal] using h

/-- Unary compression is the exact matrix coefficient, not an assumed scalar. -/
theorem sliceMatrix_compress_unary [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (b : OrthonormalBasis m ℂ (Hom σ τ))
    (e : EuclideanSpace ℂ v) (a : L) :
    MultiplicitySliceCompression.compress (sliceMatrix σ τ b e) (σ a).val =
      inner ℂ e (Matrix.toEuclideanLin (τ a).val e) • (1 : Matrix m m ℂ) := by
  have h := congrArg (LinearMap.toMatrix b.toBasis b.toBasis)
    (evaluation_adjoint_unary σ τ e a)
  rw [map_smul, LinearMap.toMatrix_id] at h
  rw [LinearMap.toMatrix_comp b.toBasis (EuclideanSpace.basisFun n ℂ).toBasis b.toBasis,
    LinearMap.toMatrix_comp b.toBasis (EuclideanSpace.basisFun n ℂ).toBasis
      (EuclideanSpace.basisFun n ℂ).toBasis,
    LinearMap.toMatrix_adjoint b (EuclideanSpace.basisFun n ℂ)] at h
  simpa [MultiplicitySliceCompression.compress, sliceMatrix,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.mul_assoc] using h

/-- All three upstream slice hypotheses are derived from the actual unitary actions. -/
theorem normalized_slice_data [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (b : OrthonormalBasis m ℂ (Hom σ τ))
    (e : EuclideanSpace ℂ v) (he : inner ℂ e e = 1) :
    (sliceMatrix σ τ b e).conjTranspose * sliceMatrix σ τ b e = 1 ∧
      (∀ g, (ρ g).val * sliceMatrix σ τ b e =
        sliceMatrix σ τ b e * (coordinateRepresentation ρ σ τ hc b g).val) ∧
      (∀ a, MultiplicitySliceCompression.compress (sliceMatrix σ τ b e) (σ a).val =
        inner ℂ e (Matrix.toEuclideanLin (τ a).val e) • (1 : Matrix m m ℂ)) :=
  ⟨sliceMatrix_isometry σ τ b e he, sliceMatrix_intertwines ρ σ τ hc b e,
    sliceMatrix_compress_unary σ τ b e⟩

/-- Bell compression uses the identical character, even if it is nontrivial. -/
theorem sliceMatrix_compressedBell_mem (b : OrthonormalBasis m ℂ (Hom σ τ))
    (e : EuclideanSpace ℂ v) (ξ : G →* ℂˣ)
    (z : DesignCommutantGenerators.PairVector n)
    (hz : ∀ g, (DesignCommutantGenerators.tensorSquareMatrix (ρ g).val).mulVec z =
      (ξ g : ℂ) • z) :
    MultiplicitySliceCompression.compressedBell (sliceMatrix σ τ b e) z ∈
      MultiplicityBellForms.tensorSpace (coordinateRepresentation ρ σ τ hc b) ξ :=
  MultiplicitySliceCompression.compressedBell_mem ρ (coordinateRepresentation ρ σ τ hc b)
    ξ (sliceMatrix σ τ b e) (sliceMatrix_intertwines ρ σ τ hc b e) z hz

/-- Direct application to the actual Hom multiplicity. Only the literal ambient
second-span and Bell-character premises remain: no slice-isometry, scalar-Gram,
or unary-compression conclusion is supplied as an assumption. -/
theorem actual_multiplicity_commutant_dichotomy {β : Type*} [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    [IsIrreducible (MutualCommutantMultiplicity.multiplicityRepresentation
      (MultiplicityBellForms.representation ρ) (MultiplicityBellForms.representation σ)
      (actionsCommute ρ σ hc) (MultiplicityBellForms.representation τ))]
    (b : OrthonormalBasis m ℂ (Hom σ τ))
    (e : EuclideanSpace ℂ v) (he : inner ℂ e e = 1)
    (ξ : G →* ℂˣ) (z : β → DesignCommutantGenerators.PairVector n)
    (hspan : DesignCommutantGenerators.pairCommutant (fun g => (ρ g).val) ≤
      Submodule.span ℂ (Set.range (MultiplicitySliceCompression.sourceGenerator
        (fun a => (σ a).val) z)))
    (hbell : ∀ i g, (DesignCommutantGenerators.tensorSquareMatrix (ρ g).val).mulVec (z i) =
      (ξ g : ℂ) • z i) :
    DesignCommutantGenerators.pairCommutant
      (fun g => (coordinateRepresentation ρ σ τ hc b g).val) =
        DesignCommutantGenerators.unitarySpan ∨
      ∃ i, let T := MultiplicitySliceCompression.compressedBell (sliceMatrix σ τ b e) (z i)
        T ≠ 0 ∧ T ∈ MultiplicityBellForms.tensorSpace (coordinateRepresentation ρ σ τ hc b) ξ ∧
        IsUnit T ∧ (T.transpose = T ∨ T.transpose = -T) ∧
        DesignCommutantGenerators.pairCommutant
          (fun g => (coordinateRepresentation ρ σ τ hc b g).val) =
            DesignCommutantGenerators.formSpan (DesignCommutantGenerators.vec T) := by
  have := coordinateRepresentation_irreducible ρ σ τ hc b
  rcases MultiplicitySliceCompression.pairCommutant_eq_unitary_or_form ρ
    (coordinateRepresentation ρ σ τ hc b) ξ (sliceMatrix σ τ b e)
    (sliceMatrix_isometry σ τ b e he) (sliceMatrix_intertwines ρ σ τ hc b e)
    (fun a => (σ a).val) z
    (fun a => ⟨_, sliceMatrix_compress_unary σ τ b e a⟩) hspan hbell with h | h
  · exact Or.inl h
  · obtain ⟨i, hn, hm, hu, hs, _, hcomm⟩ := h
    exact Or.inr ⟨i, hn, hm, hu, hs, hcomm⟩

/-- A chosen orthonormal basis exists for the actual finite Hom space. -/
def canonicalBasis : OrthonormalBasis (Fin (Module.finrank ℂ (Hom σ τ))) ℂ (Hom σ τ) :=
  stdOrthonormalBasis ℂ (Hom σ τ)

end CommutingAction

end
end AdditiveDichotomyRebuild.NormalizedMultiplicityEvaluation
