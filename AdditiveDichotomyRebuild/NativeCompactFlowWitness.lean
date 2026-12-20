import AdditiveDichotomyRebuild.NativeLogWordWitness
import Mathlib.Topology.MetricSpace.Sequences

/-! Actual vanishing native logarithms, compact traceless directions, and
integer-power limits in the scalar-saturated native closure. -/
namespace AdditiveDichotomyRebuild.NativeCompactFlowWitness
open GateSemantics ProjectiveTower PositiveWordSubstitution NativeLogWordWitness
open NativeLocalMatrixLog Filter Set Topology
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance (n : ℕ) : NormedAlgebra ℚ (QubitMatrix n) := .restrictScalars ℚ ℂ _

/-- Remove precisely the scalar trace part in the actual matrix algebra. -/
def tracelessPart {n : ℕ} (A : QubitMatrix n) : QubitMatrix n :=
  A - (Matrix.trace A / (Fintype.card (Bits n) : ℂ)) • 1

@[simp] theorem tracelessPart_zero (n : ℕ) : tracelessPart (0 : QubitMatrix n) = 0 := by
  simp [tracelessPart]

theorem trace_tracelessPart {n : ℕ} (A : QubitMatrix n) :
    Matrix.trace (tracelessPart A) = 0 := by
  simp [tracelessPart, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]

theorem tracelessPart_ne_zero {n : ℕ} {A : QubitMatrix n}
    (hA : ¬ ∃ c : ℂ, A = c • (1 : QubitMatrix n)) : tracelessPart A ≠ 0 := by
  intro h
  exact hA ⟨_, sub_eq_zero.mp h⟩

theorem tracelessPart_skew {n : ℕ} {A : QubitMatrix n}
    (hA : A.conjTranspose = -A) :
    (tracelessPart A).conjTranspose = -tracelessPart A := by
  have ht : star (Matrix.trace A) = -Matrix.trace A := by
    rw [← Matrix.trace_conjTranspose, hA, Matrix.trace_neg]
  simp only [tracelessPart, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hA, star_div₀, ht, star_natCast, neg_div, neg_smul]
  abel

theorem continuous_tracelessPart (n : ℕ) :
    Continuous (tracelessPart (n := n)) := by
  unfold tracelessPart
  exact continuous_id.sub ((continuous_id.matrix_trace.div_const _).smul continuous_const)

/-- Genuine original signed words whose noncentral principal logarithms tend
to zero. The input has only projective infinitude, not a sequence oracle. -/
theorem exists_vanishing_native_logs (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n)) :
    ∃ w : ℕ → SignedWord G n,
      (∀ j, NormedSpace.exp (matrixLog (evaluateSigned (w j))) = evaluateSigned (w j)) ∧
      (∀ j, (matrixLog (evaluateSigned (w j))).conjTranspose =
        -matrixLog (evaluateSigned (w j))) ∧
      (∀ j, ¬∃ c : ℂ, matrixLog (evaluateSigned (w j)) = c • (1 : QubitMatrix n)) ∧
      Tendsto (fun j => matrixLog (evaluateSigned (w j))) atTop (𝓝 0) ∧
      Tendsto (fun j => evaluateSigned (w j)) atTop (𝓝 1) := by
  have hchoice (j : ℕ) := signed_native_log_near_zero G n hinf
    (1 / ((j : ℝ) + 1)) (by positivity)
  choose w hw he hs hb hn using hchoice
  have hr : Tendsto (fun j : ℕ => (3/2 : ℝ) * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hl : Tendsto (fun j => matrixLog (evaluateSigned (w j))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => by simpa only [operatorNorm_eq] using hb j) hr
  refine ⟨w, he, hs, hn, hl, ?_⟩
  have hx := hl.exp
  simpa only [he, NormedSpace.exp_zero] using hx

/-- Compactness is applied to the unit sphere of actual skew, traceless matrices. -/
def directionSet (n : ℕ) : Set (QubitMatrix n) :=
  {X | X.conjTranspose = -X ∧ Matrix.trace X = 0 ∧ ‖X‖ = 1}

theorem directionSet_compact (n : ℕ) : IsCompact (directionSet n) := by
  have hs : IsClosed (directionSet n) := by
    change IsClosed ({X : QubitMatrix n | X.conjTranspose = -X} ∩
      ({X : QubitMatrix n | Matrix.trace X = 0} ∩ {X : QubitMatrix n | ‖X‖ = 1}))
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq continuous_id.matrix_trace continuous_const).inter
        (isClosed_eq continuous_norm continuous_const))
  apply (isCompact_closedBall (0 : QubitMatrix n) 1).of_isClosed_subset hs
  intro X hX
  simpa only [Metric.mem_closedBall, dist_zero_right, hX.2.2] using (le_refl (1 : ℝ))

/-- Normalize by the real operator norm, preserving skew-adjointness. -/
def normalizedDirection {n : ℕ} (A : QubitMatrix n) : QubitMatrix n := ‖A‖⁻¹ • A

theorem normalizedDirection_mem {n : ℕ} {A : QubitMatrix n}
    (hskew : A.conjTranspose = -A) (htrace : Matrix.trace A = 0) (hne : A ≠ 0) :
    normalizedDirection A ∈ directionSet n := by
  refine ⟨?_, ?_, norm_smul_inv_norm (𝕜 := ℝ) hne⟩
  · simp only [normalizedDirection, Matrix.conjTranspose_smul, star_trivial, hskew, smul_neg]
  · simp [normalizedDirection, Matrix.trace_smul, htrace]

/-- A unit-norm nonzero traceless skew direction is extracted internally from
actual native logarithms. The subsequence and its convergence are conclusions. -/
theorem exists_native_log_direction (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n)) :
    ∃ (w : ℕ → SignedWord G n) (φ : ℕ → ℕ) (X : QubitMatrix n),
      StrictMono φ ∧ X ∈ directionSet n ∧
      (∀ j, NormedSpace.exp (matrixLog (evaluateSigned (w j))) = evaluateSigned (w j)) ∧
      (∀ j, (matrixLog (evaluateSigned (w j))).conjTranspose =
        -matrixLog (evaluateSigned (w j))) ∧
      (∀ j, tracelessPart (matrixLog (evaluateSigned (w j))) ≠ 0) ∧
      Tendsto (fun j => tracelessPart (matrixLog (evaluateSigned (w j)))) atTop (𝓝 0) ∧
      Tendsto (fun j => normalizedDirection
        (tracelessPart (matrixLog (evaluateSigned (w (φ j)))))) atTop (𝓝 X) := by
  obtain ⟨w, he, hs, hn, hl, _⟩ := exists_vanishing_native_logs G n hinf
  have hne j := tracelessPart_ne_zero (hn j)
  have hd j := normalizedDirection_mem (tracelessPart_skew (hs j))
    (trace_tracelessPart _) (hne j)
  obtain ⟨X, hX, φ, hφ, ht⟩ := (directionSet_compact n).tendsto_subseq hd
  refine ⟨w, φ, X, hφ, hX, he, hs, hne, ?_, ht⟩
  simpa only [tracelessPart_zero, Function.comp_def] using ((continuous_tracelessPart n).tendsto 0).comp hl

/-- The actual exponential as a unit, with its explicit exponential inverse. -/
def expUnit {n : ℕ} (A : QubitMatrix n) : AmbientGroup n where
  val := NormedSpace.exp A
  inv := NormedSpace.exp (-A)
  val_inv := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl A).neg_right]
    simp
  inv_val := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl A).neg_left]
    simp

@[simp] theorem expUnit_val {n : ℕ} (A : QubitMatrix n) :
    (expUnit A : QubitMatrix n) = NormedSpace.exp A := rfl

@[simp] theorem expUnit_neg {n : ℕ} (A : QubitMatrix n) :
    expUnit (-A) = (expUnit A)⁻¹ := by
  apply Units.ext
  rfl

theorem expUnit_nsmul {n : ℕ} (k : ℕ) (A : QubitMatrix n) :
    expUnit (k • A) = expUnit A ^ k := by
  apply Units.ext
  exact NormedSpace.exp_nsmul k A

theorem expUnit_zsmul {n : ℕ} (k : ℤ) (A : QubitMatrix n) :
    expUnit (k • A) = expUnit A ^ k := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [natCast_zsmul, expUnit_nsmul, zpow_natCast]
  · rw [neg_smul, natCast_zsmul, expUnit_neg, expUnit_nsmul, zpow_neg, zpow_natCast]

theorem continuous_expUnit (n : ℕ) : Continuous (expUnit (n := n)) := by
  apply Units.continuous_iff.mpr
  exact ⟨NormedSpace.exp_continuous, NormedSpace.exp_continuous.comp continuous_neg⟩

/-- Floor multiples of a positive vanishing scale converge to the prescribed
real time, including negative times. -/
theorem tendsto_floor_multiple {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (ht : Tendsto r atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun j => (⌊t / r j⌋ : ℝ) * r j) atTop (𝓝 t) := by
  have hlo : Tendsto (fun j => t - r j) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro j
    have h := Int.sub_floor_div_mul_lt t (hr j)
    linarith
  · intro j
    have h := Int.sub_floor_div_mul_nonneg t (hr j)
    linarith

/-- The genuine closed-subgroup flow argument. Integer powers of the given
exponentials converge to each point of the limiting one-parameter flow. -/
theorem flow_mem_of_vanishing_logs {n : ℕ} (H : Subgroup (AmbientGroup n))
    (hH : IsClosed (H : Set (AmbientGroup n))) (L : ℕ → QubitMatrix n)
    (hne : ∀ j, L j ≠ 0) (hzero : Tendsto L atTop (𝓝 0))
    (hmem : ∀ j, expUnit (L j) ∈ H) (X : QubitMatrix n)
    (hdir : Tendsto (fun j => normalizedDirection (L j)) atTop (𝓝 X)) :
    ∀ t : ℝ, expUnit (t • X) ∈ H := by
  intro t
  have hr : Tendsto (fun j => ‖L j‖) atTop (𝓝 0) := by simpa using hzero.norm
  have hc := tendsto_floor_multiple (fun j => norm_pos_iff.mpr (hne j)) hr t
  have harg : Tendsto (fun j => (⌊t / ‖L j‖⌋ : ℤ) • L j) atTop (𝓝 (t • X)) := by
    have h := hc.smul hdir
    convert h using 1
    funext j
    simp only [normalizedDirection, smul_smul, mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hne j)), mul_one, Int.cast_smul_eq_zsmul]
  apply hH.mem_of_tendsto ((continuous_expUnit n).continuousAt.tendsto.comp harg)
  apply Eventually.of_forall
  intro j
  change expUnit ((⌊t / ‖L j‖⌋ : ℤ) • L j) ∈ H
  rw [expUnit_zsmul]
  exact H.zpow_mem (hmem j) _

/-- Exact native subgroup membership for the existing signed word syntax. -/
theorem signedWord_exists_native_unit {G : GateLibrary} {n : ℕ}
    (w : SignedWord G n) :
    ∃ u : AmbientGroup n, u ∈ nativeWidthGroup G n ∧
      (u : QubitMatrix n) = evaluateSigned w := by
  induction w with
  | nil => exact ⟨1, (nativeWidthGroup G n).one_mem, rfl⟩
  | cons a w ih =>
      obtain ⟨u, hu, he⟩ := ih
      cases ha : a.inverse with
      | false =>
          refine ⟨u * nativeGateUnit a.application,
            (nativeWidthGroup G n).mul_mem hu (nativeGateUnit_mem_nativeWidthGroup _), ?_⟩
          simp only [Units.val_mul, nativeGateUnit_val, he, evaluateSigned,
            SignedApplication.matrix, ha, Bool.false_eq_true, ↓reduceIte]
      | true =>
          refine ⟨u * (nativeGateUnit a.application)⁻¹,
            (nativeWidthGroup G n).mul_mem hu
              ((nativeWidthGroup G n).inv_mem (nativeGateUnit_mem_nativeWidthGroup _)), ?_⟩
          simp only [Units.val_mul, he, evaluateSigned, SignedApplication.matrix, ha,
            ↓reduceIte, matrixUnit_inv_eq_conjTranspose (nativeGateUnit a.application)
              a.application.isUnitary, nativeGateUnit_val]

/-- Saturation is by the ambient nonzero complex scalars, never by the center
of the generated group. All nonscalar generators are original native gates. -/
def scalarSaturatedNativeGroup (G : GateLibrary) (n : ℕ) : Subgroup (AmbientGroup n) :=
  scalarSubgroup n ⊔ nativeWidthGroup G n

def scalarSaturatedNativeClosure (G : GateLibrary) (n : ℕ) : Subgroup (AmbientGroup n) :=
  (scalarSaturatedNativeGroup G n).topologicalClosure

theorem expUnit_scalar_mem {n : ℕ} (z : ℂ) :
    expUnit (z • (1 : QubitMatrix n)) ∈ scalarSubgroup n := by
  apply (mem_scalarSubgroup_iff _).mpr
  refine ⟨(NormedSpace.isUnit_exp z).unit, ?_⟩
  have h := NormedSpace.map_exp (algebraMap ℂ (QubitMatrix n))
    (continuous_algebraMap ℂ (QubitMatrix n)) z
  simpa only [expUnit_val, IsUnit.unit_spec, Algebra.algebraMap_eq_smul_one] using h.symm

theorem expUnit_tracelessPart {n : ℕ} (A : QubitMatrix n) :
    expUnit (tracelessPart A) =
      expUnit ((-Matrix.trace A / (Fintype.card (Bits n) : ℂ)) • (1 : QubitMatrix n)) *
      expUnit A := by
  apply Units.ext
  change NormedSpace.exp (tracelessPart A) = _
  have he : tracelessPart A =
      ((-Matrix.trace A / (Fintype.card (Bits n) : ℂ)) • (1 : QubitMatrix n)) + A := by
    simp only [tracelessPart, neg_div, neg_smul]
    abel
  rw [he, NormedSpace.exp_add_of_commute ((Commute.one_left A).smul_left _)]
  rfl

/-- Centered logarithms exponentiate to a scalar times the original word,
so their time-one exponentials really belong to the scalar-saturated group. -/
theorem centered_native_log_mem {G : GateLibrary} {n : ℕ} (w : SignedWord G n)
    (he : NormedSpace.exp (matrixLog (evaluateSigned w)) = evaluateSigned w) :
    expUnit (tracelessPart (matrixLog (evaluateSigned w))) ∈ scalarSaturatedNativeGroup G n := by
  rw [expUnit_tracelessPart]
  apply (scalarSaturatedNativeGroup G n).mul_mem
  · exact (show scalarSubgroup n ≤ scalarSaturatedNativeGroup G n from le_sup_left)
      (expUnit_scalar_mem _)
  · obtain ⟨u, hu, hval⟩ := signedWord_exists_native_unit w
    have hunit : expUnit (matrixLog (evaluateSigned w)) = u := Units.ext (he.trans hval.symm)
    rw [hunit]
    exact (show nativeWidthGroup G n ≤ scalarSaturatedNativeGroup G n from le_sup_right) hu

/-- Projective infinitude produces a nonzero, unit-norm, traceless skew matrix
whose entire real exponential flow lies in the actual closed scalar-saturated
native subgroup. All limits and the direction are obtained internally. -/
theorem exists_native_compact_flow (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n)) :
    ∃ X : QubitMatrix n, X.conjTranspose = -X ∧ Matrix.trace X = 0 ∧ ‖X‖ = 1 ∧
      ∀ t : ℝ, expUnit (t • X) ∈ scalarSaturatedNativeClosure G n := by
  obtain ⟨w, φ, X, hφ, hX, he, _, hne, hzero, hdir⟩ :=
    exists_native_log_direction G n hinf
  refine ⟨X, hX.1, hX.2.1, hX.2.2, ?_⟩
  apply flow_mem_of_vanishing_logs (scalarSaturatedNativeClosure G n)
    (scalarSaturatedNativeGroup G n).isClosed_topologicalClosure
    (fun j => tracelessPart (matrixLog (evaluateSigned (w (φ j)))))
    (fun j => hne (φ j))
  · exact hzero.comp hφ.tendsto_atTop
  · intro j
    exact (scalarSaturatedNativeGroup G n).le_topologicalClosure
      (centered_native_log_mem (w (φ j)) (he (φ j)))
  · exact hdir

/-- The same actual scalar-saturated native closure in matrix coordinates,
exposed as a closed submonoid for the matrix-flow Lie-algebra interface. -/
def scalarSaturatedNativeMatrixMonoid (G : GateLibrary) (n : ℕ) : Submonoid (QubitMatrix n) :=
  ((scalarSaturatedNativeGroup G n).toSubmonoid.map (Units.coeHom (QubitMatrix n))).topologicalClosure

theorem scalarSaturatedNativeMatrixMonoid_closed (G : GateLibrary) (n : ℕ) :
    IsClosed (scalarSaturatedNativeMatrixMonoid G n : Set (QubitMatrix n)) :=
  Submonoid.isClosed_topologicalClosure _

theorem matrix_mem_of_closed_group_mem {G : GateLibrary} {n : ℕ} {u : AmbientGroup n}
    (hu : u ∈ scalarSaturatedNativeClosure G n) :
    (u : QubitMatrix n) ∈ scalarSaturatedNativeMatrixMonoid G n := by
  have hsub : (scalarSaturatedNativeClosure G n : Set (AmbientGroup n)) ⊆
      (fun u : AmbientGroup n => (u : QubitMatrix n)) ⁻¹'
        (scalarSaturatedNativeMatrixMonoid G n : Set (QubitMatrix n)) := by
    change closure (scalarSaturatedNativeGroup G n : Set (AmbientGroup n)) ⊆ _
    apply closure_minimal
    · intro u hu
      change (u : QubitMatrix n) ∈ scalarSaturatedNativeMatrixMonoid G n
      apply ((scalarSaturatedNativeGroup G n).toSubmonoid.map
        (Units.coeHom (QubitMatrix n))).le_topologicalClosure
      exact ⟨u, hu, rfl⟩
    · exact (scalarSaturatedNativeMatrixMonoid_closed G n).preimage Units.continuous_val
  exact hsub hu

/-- Matrix-coordinate version suitable for the actual closed matrix-flow Lie
subalgebra: the generator has norm one, trace zero, and its whole flow belongs. -/
theorem exists_native_matrix_flow (G : GateLibrary) (n : ℕ)
    (hinf : ¬ Finite (projectiveWidthGroup G n)) :
    ∃ X : QubitMatrix n, X.conjTranspose = -X ∧ Matrix.trace X = 0 ∧ ‖X‖ = 1 ∧
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈ scalarSaturatedNativeMatrixMonoid G n := by
  obtain ⟨X, hs, ht, hn, hf⟩ := exists_native_compact_flow G n hinf
  exact ⟨X, hs, ht, hn, fun t => matrix_mem_of_closed_group_mem (hf t)⟩

end
end AdditiveDichotomyRebuild.NativeCompactFlowWitness
