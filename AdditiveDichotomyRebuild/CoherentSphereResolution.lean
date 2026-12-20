import Mathlib
import AdditiveDichotomyRebuild.CoherentExcitationDecay

/-!
# Normalized coherent sphere measure

Mathlib's Haar-cone construction gives normalized surface measure from
Lebesgue measure. Unitary invariance follows from preservation of volume.
-/
namespace AdditiveDichotomyRebuild.CoherentSphereResolution

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped Pointwise BigOperators ENNReal
noncomputable section

section RealSphere
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev UnitSphere := sphere (0 : E) 1

/-- Actual Haar-cone surface measure, divided by its actual total mass. -/
def sphereProbability : Measure (UnitSphere E) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

instance sphereProbability_isProbability [Nontrivial E] :
    IsProbabilityMeasure (sphereProbability E) := by
  let : NeZero ((volume : Measure E).toSphere) :=
    ⟨Measure.toSphere_ne_zero volume⟩
  unfold sphereProbability
  infer_instance

/-- The sphere action of an actual orthogonal linear map. -/
def sphereHomeomorph (U : E ≃ₗᵢ[ℝ] E) : UnitSphere E ≃ₜ UnitSphere E :=
  U.toHomeomorph.subtype (fun x => by simp only [mem_sphere_zero_iff_norm,
    LinearIsometryEquiv.coe_toHomeomorph, U.norm_map])

@[simp] theorem sphereHomeomorph_coe (U : E ≃ₗᵢ[ℝ] E) (z : UnitSphere E) :
    ((sphereHomeomorph E U z : UnitSphere E) : E) = U z := rfl

/-- Cone construction commutes with orthogonal changes of variables. -/
theorem cone_preimage (U : E ≃ₗᵢ[ℝ] E) (s : Set (UnitSphere E)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereHomeomorph E U ⁻¹' s)) =
      U ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨r, hr, U z, ⟨sphereHomeomorph E U z, hz, rfl⟩, (U.map_smul r z).symm⟩
  · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, hx⟩
    refine ⟨r, hr, U.symm z, ⟨sphereHomeomorph E U.symm z, ?_, rfl⟩, ?_⟩
    · change sphereHomeomorph E U (sphereHomeomorph E U.symm z) ∈ s
      have he : sphereHomeomorph E U (sphereHomeomorph E U.symm z) = z :=
        Subtype.ext (U.apply_symm_apply z)
      rw [he]
      exact hz
    · apply U.injective
      simpa only [map_smul, U.apply_symm_apply] using hx

/-- Surface measure is invariant under every real linear isometry equivalence. -/
theorem sphereSurface_measurePreserving (U : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereHomeomorph E U) (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
  refine ⟨(sphereHomeomorph E U).measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (sphereHomeomorph E U).measurable hs,
    Measure.toSphere_apply' _ ((sphereHomeomorph E U).measurable hs),
    Measure.toSphere_apply' _ hs, cone_preimage]
  congr 1
  exact U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding _

/-- Normalization preserves the proved invariance. -/
theorem sphereProbability_measurePreserving (U : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereHomeomorph E U) (sphereProbability E) (sphereProbability E) := by
  refine ⟨(sphereHomeomorph E U).measurable, ?_⟩
  rw [sphereProbability, Measure.map_smul _ (sphereHomeomorph E U).measurable.aemeasurable,
    (sphereSurface_measurePreserving E U).map_eq]

end RealSphere

section ComplexSphere
variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev ComplexSphere (α : Type*) [Fintype α] := UnitSphere (EuclideanSpace ℂ α)

/-- The exact measure denoted sigma in the manuscript, on unit representatives. -/
def sigma (α : Type*) [Fintype α] : Measure (ComplexSphere α) :=
  sphereProbability (EuclideanSpace ℂ α)

instance sigma_isProbability [Nonempty α] : IsProbabilityMeasure (sigma α) := by
  unfold sigma
  infer_instance

/-- Restriction of scalars does not change the actual unitary map or its norm. -/
def unitaryAsReal (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℝ] EuclideanSpace ℂ α where
  toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
  norm_map' := U.norm_map

@[simp] theorem unitaryAsReal_apply
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (z : EuclideanSpace ℂ α) :
    unitaryAsReal U z = U z := rfl

/-- The required unitary invariance of the constructed normalized measure. -/
theorem sigma_unitarilyInvariant
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    MeasurePreserving (sphereHomeomorph _ (unitaryAsReal U)) (sigma α) (sigma α) :=
  sphereProbability_measurePreserving _ _


section SecondMoments
variable [Nonempty α]

lemma continuous_coordinate (i : α) : Continuous (fun z : ComplexSphere α => z.val i) :=
  (PiLp.continuous_apply 2 (fun _ : α => ℂ) i).comp continuous_subtype_val

lemma integrable_coordinate_monomial (i j : α) :
    Integrable (fun z : ComplexSphere α => star (z.val i) * z.val j) (sigma α) :=
  ((continuous_coordinate i).star.mul (continuous_coordinate j)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma integrable_coordinate_norm_sq (i : α) :
    Integrable (fun z : ComplexSphere α => ‖z.val i‖ ^ 2) (sigma α) :=
  ((continuous_coordinate i).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- A genuine diagonal unitary, flipping precisely one coordinate. -/
def coordinateNeg (i : α) : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun j => if j = i then LinearIsometryEquiv.neg ℂ else LinearIsometryEquiv.refl ℂ ℂ)

@[simp] lemma coordinateNeg_apply (i j : α) (z : EuclideanSpace ℂ α) :
    coordinateNeg i z j = if j = i then -z j else z j := by
  simp [coordinateNeg, LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs <;> rfl

/-- The off-diagonal degree-one sphere monomial integral is zero.
This follows from the actual sign-change unitary, not a moment oracle. -/
theorem integral_coordinate_cross (i j : α) (hij : i ≠ j) :
    (∫ z : ComplexSphere α, star (z.val i) * z.val j ∂sigma α) = 0 := by
  have h := (sigma_unitarilyInvariant (coordinateNeg i)).integral_comp
    (sphereHomeomorph _ (unitaryAsReal (coordinateNeg i))).measurableEmbedding
    (fun z : ComplexSphere α => star (z.val i) * z.val j)
  have hji : j ≠ i := Ne.symm hij
  simp [sphereHomeomorph_coe, unitaryAsReal_apply, coordinateNeg_apply, hji, integral_neg] at h
  change -(∫ z : ComplexSphere α, star (z.val i) * z.val j ∂sigma α) =
    (∫ z : ComplexSphere α, star (z.val i) * z.val j ∂sigma α) at h
  linear_combination (norm := ring_nf) - h / 2

/-- Permutation invariance makes all diagonal moments equal. -/
theorem integral_coordinate_norm_sq_eq (i j : α) :
    (∫ z : ComplexSphere α, ‖z.val i‖ ^ 2 ∂sigma α) =
      ∫ z : ComplexSphere α, ‖z.val j‖ ^ 2 ∂sigma α := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap i j)
  have h := (sigma_unitarilyInvariant U).integral_comp
    (sphereHomeomorph _ (unitaryAsReal U)).measurableEmbedding
    (fun z : ComplexSphere α => ‖z.val i‖ ^ 2)
  simpa [U, sphereHomeomorph_coe, unitaryAsReal_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'] using h.symm

/-- Actual diagonal degree-one sphere monomial moment, with the complex
coordinate dimension (not the real dimension) in the denominator. -/
theorem integral_coordinate_norm_sq (i : α) :
    (∫ z : ComplexSphere α, ‖z.val i‖ ^ 2 ∂sigma α) = (Fintype.card α : ℝ)⁻¹ := by
  have hsum (z : ComplexSphere α) : (∑ j : α, ‖z.val j‖ ^ 2) = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp z.property, one_pow]
  have htotal : (∑ j : α, ∫ z : ComplexSphere α, ‖z.val j‖ ^ 2 ∂sigma α) = 1 := by
    rw [← integral_finsetSum _ (fun j _ => integrable_coordinate_norm_sq j)]
    simp_rw [hsum]
    simp
  have heq : (Fintype.card α : ℝ) *
      (∫ z : ComplexSphere α, ‖z.val i‖ ^ 2 ∂sigma α) = 1 := by
    calc
      _ = ∑ j : α, ∫ z : ComplexSphere α, ‖z.val i‖ ^ 2 ∂sigma α := by simp
      _ = _ := by
        convert htotal using 1
        apply Finset.sum_congr rfl
        intro j _
        exact integral_coordinate_norm_sq_eq i j
  exact (mul_eq_one_iff_eq_inv₀ (by exact_mod_cast Fintype.card_ne_zero)).mp (by
    simpa [mul_comm] using heq)


lemma complex_star_mul_self (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rfl

/-- Complete degree-one sphere-monomial identity. -/
theorem integral_coordinate_monomial (i j : α) :
    (∫ z : ComplexSphere α, star (z.val i) * z.val j ∂sigma α) =
      if i = j then (Fintype.card α : ℂ)⁻¹ else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    simp_rw [complex_star_mul_self]
    rw [integral_complex_ofReal, integral_coordinate_norm_sq]
    simp
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hij h))]
    exact integral_coordinate_cross i j hij

/-- The actual matrix entries of the coherent resolution at degree one. -/
theorem coherent_resolution_degree_one_entries (i j : α) :
    (Fintype.card α : ℂ) *
      (∫ z : ComplexSphere α, z.val i * star (z.val j) ∂sigma α) =
        if i = j then 1 else 0 := by
  have heq : (fun z : ComplexSphere α => z.val i * star (z.val j)) =
      (fun z : ComplexSphere α => star (z.val j) * z.val i) := by
    funext z
    exact mul_comm _ _
  rw [heq]
  rw [integral_coordinate_monomial]
  by_cases h : i = j
  · subst j
    simp [Fintype.card_ne_zero]
  · simp [h, Ne.symm h]



/-- Integrating a literal linear polynomial uses the proved sphere moments. -/
theorem integral_linear_square (a : α → ℂ) :
    (∫ z : ComplexSphere α, star (∑ i, a i * z.val i) *
      (∑ j, a j * z.val j) ∂sigma α) =
        (Fintype.card α : ℂ)⁻¹ * ∑ i, star (a i) * a i := by
  have hfun : (fun z : ComplexSphere α => star (∑ i, a i * z.val i) *
      (∑ j, a j * z.val j)) = (fun z => ∑ i, ∑ j,
        (star (a i) * a j) * (star (z.val i) * z.val j)) := by
    funext z
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hint (i j : α) : Integrable (fun z : ComplexSphere α =>
      (star (a i) * a j) * (star (z.val i) * z.val j)) (sigma α) :=
    (integrable_coordinate_monomial i j).const_mul _
  rw [hfun, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hint _ j), integral_const_mul,
    integral_coordinate_monomial]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Scalar quadratic-form version of degree-one coherent resolution. -/
theorem integral_linear_norm_sq (a : α → ℂ) :
    (∫ z : ComplexSphere α, ‖∑ i, a i * z.val i‖ ^ 2 ∂sigma α) =
      (Fintype.card α : ℝ)⁻¹ * ∑ i, ‖a i‖ ^ 2 := by
  have h := integral_linear_square a
  simp_rw [complex_star_mul_self] at h
  rw [integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow] using h

/-- The frame identity for arbitrary actual one-particle vectors. -/
theorem coherent_resolution_one_particle (x : EuclideanSpace ℂ α) :
    (Fintype.card α : ℝ) *
      (∫ z : ComplexSphere α, ‖inner ℂ z.val x‖ ^ 2 ∂sigma α) = ‖x‖ ^ 2 := by
  have h := integral_linear_norm_sq (fun i => star (x i))
  have hi (z : ComplexSphere α) :
      ‖inner ℂ z.val x‖ = ‖∑ i, star (x i) * z.val i‖ := by
    rw [norm_inner_symm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  simp_rw [norm_star] at h
  rw [← EuclideanSpace.norm_sq_eq] at h
  simp_rw [hi]
  rw [h, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

end SecondMoments

section CoherentTensors
open CoherentExcitationDecay

/-- The existing ordered-coordinate coherent tensor is actually symmetric. -/
theorem coherentTensor_symmetric (n : ℕ) (z : EuclideanSpace ℂ α)
    (τ : Equiv.Perm (Fin n)) (w : Fin n → α) :
    coherentTensor n z (w ∘ τ) = coherentTensor n z w := by
  exact Equiv.prod_comp τ (fun i => z (w i))

variable [Nonempty α]

/-- Coherent tensors on the genuine unit sphere vary continuously. -/
theorem continuous_coherentTensor (n : ℕ) :
    Continuous (fun z : ComplexSphere α => coherentTensor n z.val) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n → α => ℂ)).comp
  apply continuous_pi
  intro w
  exact continuous_finsetProd _ (fun i _ => continuous_coordinate (w i))

/-- The trace normalization holds in every degree for the actual vectors. -/
theorem integral_coherentTensor_norm_sq (n : ℕ) :
    (∫ z : ComplexSphere α, ‖coherentTensor n z.val‖ ^ 2 ∂sigma α) = 1 := by
  have h (z : ComplexSphere α) : ‖coherentTensor n z.val‖ ^ 2 = 1 := by
    rw [coherentTensor_unit n z.val (mem_sphere_zero_iff_norm.mp z.property), one_pow]
  simp_rw [h]
  simp

/-- Literal binomial dimension from the manuscript, not an assumed resolution constant. -/
def symmetricDimension (n : ℕ) : ℕ :=
  Nat.choose (n + Fintype.card α - 1) (Fintype.card α - 1)

theorem symmetricDimension_eq (n : ℕ) :
    symmetricDimension (α := α) n =
      (n + (Fintype.card α - 1)).choose (Fintype.card α - 1) := by
  unfold symmetricDimension
  have hp := Fintype.card_pos (α := α)
  congr 1
  omega

/-- The manuscript's coherent density on the actual normalized sphere. -/
def coherentDensity (n : ℕ) (x : TensorHilbert n α) (z : ComplexSphere α) : ℝ :=
  (symmetricDimension (α := α) n : ℝ) * ‖inner ℂ (coherentTensor n z.val) x‖ ^ 2

lemma coherentDensity_nonneg (n : ℕ) (x : TensorHilbert n α) (z : ComplexSphere α) :
    0 ≤ coherentDensity n x z := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

lemma continuous_coherentDensity (n : ℕ) (x : TensorHilbert n α) :
    Continuous (coherentDensity n x) :=
  continuous_const.mul (((continuous_coherentTensor n).inner continuous_const).norm.pow 2)

lemma integrable_coherentDensity (n : ℕ) (x : TensorHilbert n α) :
    Integrable (coherentDensity n x) (sigma α) :=
  (continuous_coherentDensity n x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The measure with density `coherentDensity n x` relative to the uniform
sphere measure. For normalization on symmetric unit
tensors, see `CoherentFullResolution.coherentMeasure_isProbability`. -/
def coherentMeasure (n : ℕ) (x : TensorHilbert n α) : Measure (ComplexSphere α) :=
  (sigma α).withDensity (fun z => ENNReal.ofReal (coherentDensity n x z))

instance coherentMeasure_isFinite (n : ℕ) (x : TensorHilbert n α) :
    IsFiniteMeasure (coherentMeasure n x) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coherentDensity n x)
    (ae_of_all _ (coherentDensity_nonneg n x))]
  exact ENNReal.ofReal_ne_top

/-- Exact total mass of the constructed measure, with no normalization oracle. -/
theorem coherentMeasure_univ (n : ℕ) (x : TensorHilbert n α) :
    coherentMeasure n x univ = ENNReal.ofReal (∫ z, coherentDensity n x z ∂sigma α) := by
  rw [coherentMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_coherentDensity n x)
      (ae_of_all _ (coherentDensity_nonneg n x))]


/-- The actual coherent mass of a measurable cap equals the dimension-
weighted overlap integral. This is the direct bridge to cap-decay bounds. -/
theorem coherentMeasure_real_apply (n : ℕ) (x : TensorHilbert n α)
    (S : Set (ComplexSphere α)) (hS : MeasurableSet S) :
    (coherentMeasure n x).real S =
      (symmetricDimension (α := α) n : ℝ) *
        ∫ z in S, ‖inner ℂ (coherentTensor n z.val) x‖ ^ 2 ∂sigma α := by
  rw [coherentMeasure, withDensity_real_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_coherentDensity n x).integrableOn
      (ae_of_all _ (coherentDensity_nonneg n x)),
    ENNReal.toReal_ofReal (integral_nonneg (coherentDensity_nonneg n x))]
  exact integral_const_mul _ _

end CoherentTensors

end ComplexSphere
end
end AdditiveDichotomyRebuild.CoherentSphereResolution
