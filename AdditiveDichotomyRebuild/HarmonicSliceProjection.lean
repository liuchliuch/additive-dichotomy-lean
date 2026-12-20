import AdditiveDichotomyRebuild.HarmonicSliceScalars
import AdditiveDichotomyRebuild.AveragedInvariantMetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace

/-!
# Projection onto the harmonic slice

For `tensor:conservation-number` the kernel of the downward incidence
map gives the required estimate directly. The projection uses the
standard Euclidean inner product. The proof computes its diagonal and
bounds its defect without requiring the exact rank of the incidence map.
-/

namespace AdditiveDichotomyRebuild.HarmonicSliceProjection

open scoped BigOperators ComplexInnerProductSpace

noncomputable section

abbrev Hilbert (X : Type*) := EuclideanSpace ℂ X

/-! ## General finite-coordinate projection identities -/

section CoordinateProjection

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A genuine unit computational vector for the Euclidean norm. -/
def basisVector (x : X) : Hilbert X := EuclideanSpace.single x 1

@[simp] theorem norm_basisVector (x : X) : ‖basisVector x‖ = 1 := by
  simpa [basisVector, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun X ℂ).norm_eq_one x

@[simp] theorem inner_basisVector (x : X) (v : Hilbert X) :
    inner ℂ (basisVector x) v = v.ofLp x := by
  simp [basisVector, EuclideanSpace.inner_single_left]

/-- Coordinate relabeling as a standard-unitary operator, without an
assumption about a non-rational field embedding. -/
def coordinatePermutation (e : Equiv.Perm X) : Hilbert X ≃ₗᵢ[ℂ] Hilbert X :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e

@[simp] theorem coordinatePermutation_basisVector (e : Equiv.Perm X) (x : X) :
    coordinatePermutation e (basisVector x) = basisVector (e x) := by
  exact EuclideanSpace.piLpCongrLeft_single e x 1

@[simp] theorem coordinatePermutation_apply (e : Equiv.Perm X) (v : Hilbert X)
    (x : X) : (coordinatePermutation e v).ofLp x = v.ofLp (e.symm x) := rfl

/-- The canonical orthogonal projection really is an algebraic projection. -/
theorem starProjection_isProj (H : Submodule ℂ (Hilbert X)) :
    LinearMap.IsProj H H.starProjection.toLinearMap where
  map_mem := H.starProjection_apply_mem
  map_id _ hx := Submodule.starProjection_eq_self_iff.mpr hx

/-- Trace counts the dimension of the actual range of the constructed map. -/
theorem trace_starProjection (H : Submodule ℂ (Hilbert X)) :
    LinearMap.trace ℂ (Hilbert X) H.starProjection.toLinearMap =
      (Module.finrank ℂ H : ℂ) :=
  (starProjection_isProj H).trace

/-- The diagonal is the squared norm of the projected computational vector. -/
theorem starProjection_diagonal (H : Submodule ℂ (Hilbert X)) (x : X) :
    (H.starProjection (basisVector x)).ofLp x =
      (‖H.starProjection (basisVector x)‖ ^ 2 : ℝ) := by
  have hfix : H.starProjection (H.starProjection (basisVector x)) =
      H.starProjection (basisVector x) :=
    Submodule.starProjection_eq_self_iff.mpr (H.starProjection_apply_mem _)
  calc
    (H.starProjection (basisVector x)).ofLp x =
        inner ℂ (basisVector x) (H.starProjection (basisVector x)) :=
      (inner_basisVector _ _).symm
    _ = inner ℂ (H.starProjection (basisVector x))
        (H.starProjection (basisVector x)) := by
      rw [H.inner_starProjection_left_eq_right, hfix]
    _ = (‖H.starProjection (basisVector x)‖ ^ 2 : ℝ) :=
      by simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _

/-- Summing the actual diagonal yields dimension, without prescribing it. -/
theorem sum_starProjection_normSq (H : Submodule ℂ (Hilbert X)) :
    (∑ x, ‖H.starProjection (basisVector x)‖ ^ 2) =
      (Module.finrank ℂ H : ℝ) := by
  have hcoord (x : X) :
      (LinearMap.toMatrix (EuclideanSpace.basisFun X ℂ).toBasis
        (EuclideanSpace.basisFun X ℂ).toBasis H.starProjection.toLinearMap) x x =
          ((‖H.starProjection (basisVector x)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
    exact starProjection_diagonal H x
  have htrace := trace_starProjection H
  rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun X ℂ).toBasis]
    at htrace
  change (∑ x, (LinearMap.toMatrix (EuclideanSpace.basisFun X ℂ).toBasis
    (EuclideanSpace.basisFun X ℂ).toBasis H.starProjection.toLinearMap) x x) =
      (Module.finrank ℂ H : ℂ) at htrace
  simp_rw [hcoord] at htrace
  exact_mod_cast htrace

/-- Orthogonal decomposition specialized to a unit computational vector. -/
theorem basisVector_defect_identity (H : Submodule ℂ (Hilbert X)) (x : X) :
    ‖basisVector x - H.starProjection (basisVector x)‖ ^ 2 =
      1 - ‖H.starProjection (basisVector x)‖ ^ 2 := by
  have hsplit := Submodule.starProjection_add_starProjection_orthogonal
    (K := H) (basisVector x)
  have hrem : basisVector x - H.starProjection (basisVector x) =
      Hᗮ.starProjection (basisVector x) := by
    apply sub_eq_iff_eq_add.mpr
    simpa only [add_comm] using hsplit.symm
  rw [hrem]
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection (basisVector x) H
  simp only [norm_basisVector, one_pow] at hpyth
  linarith

/-- An actual isometry preserving the actual submodule commutes with its
canonical orthogonal projection. -/
theorem starProjection_commutes (H : Submodule ℂ (Hilbert X))
    (U : Hilbert X ≃ₗᵢ[ℂ] Hilbert X)
    (hH : H.map U.toLinearEquiv.toLinearMap = H) (v : Hilbert X) :
    U (H.starProjection v) = H.starProjection (U v) := by
  have h := U.toLinearIsometry.map_starProjection H v
  change U (H.starProjection v) =
    (H.map U.toLinearEquiv.toLinearMap).starProjection (U v) at h
  simpa only [hH] using h

/-- No diagonal condition is an input here: transitivity and invariance
force equality of diagonal entries. -/
theorem starProjection_constant_diagonal
    (H : Submodule ℂ (Hilbert X))
    (htrans : ∀ x y : X, ∃ e : Equiv.Perm X,
      e x = y ∧ H.map (coordinatePermutation e).toLinearEquiv.toLinearMap = H)
    (x y : X) :
    (H.starProjection (basisVector x)).ofLp x =
      (H.starProjection (basisVector y)).ofLp y := by
  obtain ⟨e, he, hH⟩ := htrans x y
  have h := starProjection_commutes H (coordinatePermutation e) hH (basisVector x)
  rw [coordinatePermutation_basisVector, he] at h
  have hn : ‖H.starProjection (basisVector x)‖ =
      ‖H.starProjection (basisVector y)‖ := by
    simpa only [(coordinatePermutation e).norm_map] using congrArg norm h
  simp only [starProjection_diagonal, hn]

/-- The diagonal value is dimension divided by the number of coordinates. -/
theorem starProjection_normSq_eq_finrank_div
    (H : Submodule ℂ (Hilbert X))
    (htrans : ∀ x y : X, ∃ e : Equiv.Perm X,
      e x = y ∧ H.map (coordinatePermutation e).toLinearEquiv.toLinearMap = H)
    (x : X) :
    ‖H.starProjection (basisVector x)‖ ^ 2 =
      (Module.finrank ℂ H : ℝ) / Fintype.card X := by
  have hconst : ∀ y : X, ‖H.starProjection (basisVector y)‖ ^ 2 =
      ‖H.starProjection (basisVector x)‖ ^ 2 := by
    intro y
    have h := congrArg Complex.re (starProjection_constant_diagonal H htrans y x)
    simpa only [starProjection_diagonal, Complex.ofReal_re] using h
  have hs := sum_starProjection_normSq H
  simp_rw [hconst] at hs
  have hc : (Fintype.card X : ℝ) ≠ 0 := by
    letI : Nonempty X := ⟨x⟩
    exact_mod_cast Fintype.card_ne_zero
  apply (eq_div_iff hc).2
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hs

/-- Rank-nullity supplies the defect estimate. There is no surjectivity or
exact-rank hypothesis on the given map. -/
theorem kernel_projection_defect_le
    {Y : Type*} [Fintype Y]
    (D : Hilbert X →ₗ[ℂ] (Y → ℂ))
    (htrans : ∀ x y : X, ∃ e : Equiv.Perm X,
      e x = y ∧ D.ker.map (coordinatePermutation e).toLinearEquiv.toLinearMap = D.ker)
    (x : X) :
    ‖basisVector x - D.ker.starProjection (basisVector x)‖ ^ 2 ≤
      (Fintype.card Y : ℝ) / Fintype.card X := by
  rw [basisVector_defect_identity,
    starProjection_normSq_eq_finrank_div D.ker htrans x]
  have hrank := D.finrank_range_add_finrank_ker
  have hbound : Module.finrank ℂ D.range ≤ Fintype.card Y := by
    simpa using D.range.finrank_le
  have hc : 0 < (Fintype.card X : ℝ) := by
    letI : Nonempty X := ⟨x⟩
    exact_mod_cast Fintype.card_pos
  have heq : (Module.finrank ℂ D.range : ℝ) +
      (Module.finrank ℂ D.ker : ℝ) = Fintype.card X := by
    exact_mod_cast (by simpa using hrank :
      Module.finrank ℂ D.range + Module.finrank ℂ D.ker = Fintype.card X)
  have hle : (Module.finrank ℂ D.range : ℝ) ≤ Fintype.card Y := by
    exact_mod_cast hbound
  apply (le_div_iff₀ hc).2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hc.ne']
  linarith

end CoordinateProjection

/-! ## Compression in a positive invariant metric -/

section PositiveMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Real quadratic form associated with the actual metric operator. -/
def metricQuadratic (B : E →L[ℂ] E) (v : E) : ℝ :=
  (inner ℂ v (B v)).re

private theorem metricQuadratic_scalar (B : E →L[ℂ] E) (c : ℂ) (v : E)
    (hv : B v = c • v) :
    metricQuadratic B v = c.re * ‖v‖ ^ 2 := by
  simp [metricQuadratic, hv, inner_smul_right, inner_self_eq_norm_sq_to_K,
    Complex.mul_re, pow_two]

/-- Orthogonal projection is also a contraction for a positive symmetric
metric which acts as one scalar on the projected space.  In particular the
cross terms are proved to vanish, not treated as an additional premise. -/
theorem metricQuadratic_starProjection_le
    (H : Submodule ℂ E) (B : E →L[ℂ] E)
    (hB : B.toLinearMap.IsSymmetric)
    (hpos : ∀ v : E, 0 ≤ metricQuadratic B v)
    (c : ℂ) (hscalar : ∀ v ∈ H, B v = c • v) (v : E) :
    metricQuadratic B (H.starProjection v) ≤ metricQuadratic B v := by
  let p := H.starProjection v
  let r := v - p
  have hp : p ∈ H := H.starProjection_apply_mem v
  have hrp : inner ℂ r p = 0 :=
    Submodule.starProjection_inner_eq_zero v p hp
  have hpr : inner ℂ p r = 0 := inner_eq_zero_symm.mp hrp
  have hcross₁ : inner ℂ r (B p) = 0 := by
    rw [hscalar p hp, inner_smul_right, hrp, mul_zero]
  have hcross₂ : inner ℂ p (B r) = 0 := by
    have hb : inner ℂ (B p) r = inner ℂ p (B r) := hB p r
    rw [← hb, hscalar p hp, inner_smul_left, hpr, mul_zero]
  have hsplit : metricQuadratic B v = metricQuadratic B p + metricQuadratic B r := by
    have hv : p + r = v := by dsimp [r]; abel
    calc
      metricQuadratic B v = metricQuadratic B (p + r) := by rw [hv]
      _ = metricQuadratic B p + metricQuadratic B r := by
        simp [metricQuadratic, map_add, inner_add_left, inner_add_right,
          hcross₁, hcross₂]
  have hrem := hpos r
  change metricQuadratic B p ≤ metricQuadratic B v
  linarith

/-- A positive invariant metric and its scalar restriction imply the
standard-Euclidean compression bound. No standard unitarity of `A` is
assumed. The scalar's strict positivity is derived whenever `H ≠ 0`. -/
theorem compression_norm_le_one_of_scalar_metric
    (H : Submodule ℂ E) (A B : E →L[ℂ] E)
    (hB : B.toLinearMap.IsSymmetric)
    (hpos : ∀ v : E, v ≠ 0 → 0 < metricQuadratic B v)
    (hisometry : ∀ v : E, metricQuadratic B (A v) = metricQuadratic B v)
    (hscalar : ∃ c : ℂ, ∀ v ∈ H, B v = c • v) :
    ‖H.starProjection.comp (A.comp H.starProjection)‖ ≤ 1 := by
  obtain ⟨c, hc⟩ := hscalar
  by_cases hnonzero : ∃ v ∈ H, v ≠ (0 : E)
  · obtain ⟨u, hu, hu0⟩ := hnonzero
    have hcpos : 0 < c.re := by
      have h := hpos u hu0
      rw [metricQuadratic_scalar B c u (hc u hu)] at h
      by_contra hc0
      have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc0) (sq_nonneg ‖u‖)
      linarith
    have hnonneg : ∀ v : E, 0 ≤ metricQuadratic B v := by
      intro v
      by_cases hv : v = 0
      · simp [hv, metricQuadratic]
      · exact (hpos v hv).le
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖H.starProjection (A (H.starProjection v))‖ ≤ 1 * ‖v‖
    have hq := metricQuadratic_starProjection_le H B hB hnonneg c hc
      (A (H.starProjection v))
    rw [hisometry,
      metricQuadratic_scalar B c _ (hc _ (H.starProjection_apply_mem _)),
      metricQuadratic_scalar B c _ (hc _ (H.starProjection_apply_mem _))] at hq
    have hsq := le_of_mul_le_mul_left hq hcpos
    have hp := H.norm_starProjection_apply_le v
    have hn := norm_nonneg (H.starProjection (A (H.starProjection v)))
    have hnv := norm_nonneg (H.starProjection v)
    nlinarith
  · have hzero : H.starProjection = 0 := by
      ext v
      by_contra hv
      exact hnonzero ⟨H.starProjection v, H.starProjection_apply_mem v, hv⟩
    simp [hzero]

end PositiveMetric

section ActualGramMetric

open AveragedInvariantMetric
open FiniteMomentCommutant (matrixValue)

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X]

/-- The finite Gram sum, acting on the genuine standard Hilbert space. -/
def gramOperator (ρ : G →* (Matrix X X ℂ)ˣ) : Hilbert X →L[ℂ] Hilbert X :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := X) (gramMatrix ρ)

/-- The coordinate pairing is precisely the Euclidean inner product. -/
theorem coordinatePairing_eq_inner (x y : Hilbert X) :
    coordinatePairing x.ofLp y.ofLp = inner ℂ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [coordinatePairing, dotProduct, mul_comm]

/-- This identity connects the constructed metric, not a hypothetical
positive form, to the finite-group averaging calculation. -/
theorem inner_gramOperator (ρ : G →* (Matrix X X ℂ)ˣ) (x y : Hilbert X) :
    inner ℂ x (gramOperator ρ y) = averagedPairing ρ x.ofLp y.ofLp := by
  rw [← coordinatePairing_eq_inner]
  simp only [gramOperator, Matrix.ofLp_toEuclideanCLM]
  exact coordinatePairing_gramMatrix ρ _ _

theorem gramOperator_symmetric (ρ : G →* (Matrix X X ℂ)ˣ) :
    (gramOperator ρ).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℂ (gramOperator ρ x) y = inner ℂ x (gramOperator ρ y)
  rw [← coordinatePairing_eq_inner, ← coordinatePairing_eq_inner]
  simp only [gramOperator, Matrix.ofLp_toEuclideanCLM]
  rw [← coordinatePairing_adjoint, gramMatrix_hermitian]

theorem metricQuadratic_gramOperator (ρ : G →* (Matrix X X ℂ)ˣ)
    (v : Hilbert X) :
    metricQuadratic (gramOperator ρ) v = averagedNormSq ρ v.ofLp := by
  simp only [metricQuadratic, inner_gramOperator, averagedPairing_self,
    Complex.ofReal_re]

theorem gramOperator_positive (ρ : G →* (Matrix X X ℂ)ˣ)
    (v : Hilbert X) (hv : v ≠ 0) :
    0 < metricQuadratic (gramOperator ρ) v := by
  rw [metricQuadratic_gramOperator]
  apply averagedNormSq_pos ρ
  intro h
  exact hv (WithLp.ofLp_injective 2 h)

theorem matrixValue_gram_isometry (ρ : G →* (Matrix X X ℂ)ˣ) (g : G)
    (v : Hilbert X) :
    metricQuadratic (gramOperator ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := X) (matrixValue ρ g) v) =
      metricQuadratic (gramOperator ρ) v := by
  rw [metricQuadratic_gramOperator, metricQuadratic_gramOperator,
    Matrix.ofLp_toEuclideanCLM]
  exact averagedNormSq_invariant ρ g v.ofLp

end ActualGramMetric

/-! ## The literal subset incidence kernel and its projection -/

open HarmonicSliceScalars

/-- The downward map with the Euclidean source and unchanged literal
coordinate target. In degree zero this is the zero map. -/
def downwardHilbert (n s : ℕ) :
    Hilbert (Slice n s) →ₗ[ℂ] SliceVector n (s - 1) :=
  (downward n s).comp (EuclideanSpace.equiv (Slice n s) ℂ).toLinearMap

/-- The actual harmonic subspace, transported to the standard Hilbert space. -/
def harmonicSpace (n s : ℕ) : Submodule ℂ (Hilbert (Slice n s)) :=
  (downwardHilbert n s).ker

@[simp] theorem mem_harmonicSpace (n s : ℕ) (v : Hilbert (Slice n s)) :
    v ∈ harmonicSpace n s ↔ v.ofLp ∈ harmonic n s := Iff.rfl

/-- The standard Euclidean orthogonal projection onto the actual kernel. -/
def projection (n s : ℕ) : Hilbert (Slice n s) →L[ℂ] Hilbert (Slice n s) :=
  (harmonicSpace n s).starProjection

@[simp] theorem projection_mem (n s : ℕ) (v : Hilbert (Slice n s)) :
    projection n s v ∈ harmonicSpace n s :=
  (harmonicSpace n s).starProjection_apply_mem v

@[simp] theorem projection_idempotent (n s : ℕ) (v : Hilbert (Slice n s)) :
    projection n s (projection n s v) = projection n s v :=
  Submodule.starProjection_eq_self_iff.mpr (projection_mem n s v)

theorem projection_norm_apply_le (n s : ℕ) (v : Hilbert (Slice n s)) :
    ‖projection n s v‖ ≤ ‖v‖ :=
  (harmonicSpace n s).norm_starProjection_apply_le v

theorem projection_norm_le_one (n s : ℕ) : ‖projection n s‖ ≤ 1 :=
  (harmonicSpace n s).starProjection_norm_le

theorem projection_symmetric (n s : ℕ) :
    (projection n s).toLinearMap.IsSymmetric :=
  (harmonicSpace n s).starProjection_isSymmetric

@[simp] theorem harmonicSpace_zero (n : ℕ) : harmonicSpace n 0 = ⊤ := by
  ext v
  simp only [mem_harmonicSpace, HarmonicSliceScalars.harmonic_zero, Submodule.mem_top]

@[simp] theorem projection_zero (n : ℕ) :
    projection n 0 = ContinuousLinearMap.id ℂ (Hilbert (Slice n 0)) := by
  simp only [projection, harmonicSpace_zero, Submodule.starProjection_top]

/-- The physical-wire permutation on the actual Hilbert slice. -/
def wirePermutation {n s : ℕ} (σ : Equiv.Perm (Fin n)) :
    Hilbert (Slice n s) ≃ₗᵢ[ℂ] Hilbert (Slice n s) :=
  coordinatePermutation (slicePerm σ)

theorem wirePermutation_mem_harmonicSpace_iff {n s : ℕ}
    (σ : Equiv.Perm (Fin n)) (v : Hilbert (Slice n s)) :
    wirePermutation σ v ∈ harmonicSpace n s ↔ v ∈ harmonicSpace n s := by
  change (fun A => v.ofLp ((slicePerm σ).symm A)) ∈ harmonic n s ↔
    v.ofLp ∈ harmonic n s
  exact harmonic_permute_iff σ v.ofLp

/-- Equality, rather than only one-sided preservation, uses the inverse
physical permutation; no invariant subspace assumption is supplied. -/
theorem wirePermutation_map_harmonicSpace {n s : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (harmonicSpace n s).map (wirePermutation σ).toLinearEquiv.toLinearMap =
      harmonicSpace n s := by
  apply le_antisymm
  · rintro v ⟨u, hu, rfl⟩
    exact (wirePermutation_mem_harmonicSpace_iff σ u).mpr hu
  · intro v hv
    refine ⟨(wirePermutation σ).symm v, ?_, by simp⟩
    exact (wirePermutation_mem_harmonicSpace_iff σ _).mp (by simpa using hv)

theorem projection_wirePermutation {n s : ℕ}
    (σ : Equiv.Perm (Fin n)) (v : Hilbert (Slice n s)) :
    wirePermutation σ (projection n s v) = projection n s (wirePermutation σ v) :=
  starProjection_commutes (harmonicSpace n s) (wirePermutation σ)
    (wirePermutation_map_harmonicSpace σ) v

/-- Transitivity is instantiated by the actual wire permutation constructed
in the pair-orbit theorem. -/
theorem harmonicSpace_transitive (n s : ℕ) (A B : Slice n s) :
    ∃ e : Equiv.Perm (Slice n s), e A = B ∧
      (harmonicSpace n s).map (coordinatePermutation e).toLinearEquiv.toLinearMap =
        harmonicSpace n s := by
  obtain ⟨σ, hA, _⟩ := pair_orbit_transitive A A B B (by simp [A.2, B.2])
  exact ⟨slicePerm σ, hA, wirePermutation_map_harmonicSpace σ⟩

theorem projection_constant_diagonal (n s : ℕ) (A B : Slice n s) :
    (projection n s (basisVector A)).ofLp A =
      (projection n s (basisVector B)).ofLp B :=
  starProjection_constant_diagonal (harmonicSpace n s) (harmonicSpace_transitive n s) A B

/-- The actual constant is the actual kernel dimension, not an assumed
irreducible dimension or a prescribed deficit. -/
theorem projection_diagonal_eq_finrank_div (n s : ℕ) (A : Slice n s) :
    ‖projection n s (basisVector A)‖ ^ 2 =
      (Module.finrank ℂ (harmonicSpace n s) : ℝ) / n.choose s := by
  simpa only [projection, card_slice] using
    starProjection_normSq_eq_finrank_div (harmonicSpace n s)
      (harmonicSpace_transitive n s) A

/-- The basic codimension bound. It intentionally asserts no equality
between the downward rank and the number of lower-slice coordinates. -/
theorem projection_defect_le_binomial_ratio (n s : ℕ) (A : Slice n s) :
    ‖basisVector A - projection n s (basisVector A)‖ ^ 2 ≤
      (n.choose (s - 1) : ℝ) / n.choose s := by
  simpa only [projection, harmonicSpace, card_slice] using
    kernel_projection_defect_le (downwardHilbert n s)
      (harmonicSpace_transitive n s) A

/-- Adjacent binomial coefficients have the ratio appearing in the source. -/
theorem binomial_ratio (n s : ℕ) (hs : 0 < s) (hsn : s ≤ n) :
    (n.choose (s - 1) : ℝ) / n.choose s = (s : ℝ) / (n - s + 1 : ℕ) := by
  have hpred : s - 1 + 1 = s := by omega
  have hdiff : n - (s - 1) = n - s + 1 := by omega
  have hnat := Nat.choose_succ_right_eq n (s - 1)
  rw [hpred, hdiff] at hnat
  have hc : (n.choose s : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hsn
  have hd : ((n - s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  apply (div_eq_div_iff hc hd).2
  have hm : (n.choose s : ℝ) * s =
      (n.choose (s - 1) : ℝ) * (n - s + 1 : ℕ) := by exact_mod_cast hnat
  nlinarith

/-- The projection estimate needed in `tensor:conservation-number`.
It holds already for `s ≤ n`; in particular it holds when `2s ≤ n`.
Degree zero is handled by the zero downward map and the identity projection. -/
theorem projection_defect_le (n s : ℕ) (hsn : s ≤ n) (A : Slice n s) :
    ‖basisVector A - projection n s (basisVector A)‖ ^ 2 ≤
      (s : ℝ) / (n - s + 1 : ℕ) := by
  by_cases hs : s = 0
  · subst s
    simp
  · rw [← binomial_ratio n s (Nat.pos_of_ne_zero hs) hsn]
    exact projection_defect_le_binomial_ratio n s A

theorem projection_defect_le_of_twice_le (n s : ℕ) (hns : 2 * s ≤ n)
    (A : Slice n s) :
    ‖basisVector A - projection n s (basisVector A)‖ ^ 2 ≤
      (s : ℝ) / (n - s + 1 : ℕ) :=
  projection_defect_le n s (by omega) A

/-! ## Actual finite-group matrices, with no post-embedding unitarity assumption -/

open AveragedInvariantMetric
open FiniteMomentCommutant (matrixValue)

/-- Rational permutation matrices are standard-unitary on the subset basis.
Both inverse identities are proved by finite coordinate sums. -/
theorem permutationMatrix_isUnitary {n s : ℕ} (σ : Equiv.Perm (Fin n)) :
    GateSemantics.IsUnitary (permutationMatrix (s := s) σ) := by
  classical
  let e : Equiv.Perm (Slice n s) := slicePerm σ
  have heq (A K : Slice n s) : (A = e K) ↔ K = e.symm A := by
    constructor
    · intro h
      simpa using (congrArg e.symm h).symm
    · intro h
      simpa [h]
  constructor
  · ext A B
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permutationMatrix]
    change (∑ K, star (if K = e A then (1 : ℂ) else 0) *
      (if K = e B then (1 : ℂ) else 0)) = _
    simp [apply_ite, mul_ite, ite_mul, e.injective.eq_iff, Matrix.one_apply, eq_comm]
  · ext A B
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permutationMatrix]
    change (∑ K, (if A = e K then (1 : ℂ) else 0) *
      star (if B = e K then (1 : ℂ) else 0)) = _
    simp_rw [heq]
    simp [apply_ite, mul_ite, ite_mul, e.symm.injective.eq_iff, Matrix.one_apply, eq_comm]

/-- The matrix and isometric versions are the same literal coordinate
permutation, so commutation is also available for the actual matrix action. -/
theorem permutationMatrix_hilbert_action {n s : ℕ}
    (σ : Equiv.Perm (Fin n)) (v : Hilbert (Slice n s)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Slice n s) (permutationMatrix σ) v = wirePermutation σ v := by
  classical
  apply WithLp.ofLp_injective 2
  funext A
  rw [Matrix.ofLp_toEuclideanCLM]
  change (∑ K, (if A = slicePerm σ K then (1 : ℂ) else 0) * v.ofLp K) =
    v.ofLp ((slicePerm σ).symm A)
  have heq (K : Slice n s) : (A = slicePerm σ K) ↔ K = (slicePerm σ).symm A := by
    constructor
    · intro h
      exact ((slicePerm σ).eq_symm_apply).mpr h.symm
    · intro h
      exact (((slicePerm σ).eq_symm_apply).mp h).symm
  simp_rw [heq]
  rw [Finset.sum_eq_single ((slicePerm σ).symm A)]
  · rw [if_pos rfl, one_mul]
  · intro K _ hK
    rw [if_neg hK, zero_mul]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

theorem projection_permutationMatrix_commutes {n s : ℕ}
    (σ : Equiv.Perm (Fin n)) (v : Hilbert (Slice n s)) :
    projection n s (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Slice n s) (permutationMatrix σ) v) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Slice n s) (permutationMatrix σ) (projection n s v) := by
  rw [permutationMatrix_hilbert_action, permutationMatrix_hilbert_action]
  exact (projection_wirePermutation σ v).symm

section FiniteGroupCompression

variable {G : Type*} [Group G] [Fintype G] {n s : ℕ}

/-- This is the sole group-specific input: the finite matrix group contains
the actual rational physical permutations. It does not assert any bound,
metric, scalar action, or standard unitarity of the other group elements. -/
def ContainsWirePermutations (ρ : G →* (SliceMatrix n s)ˣ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∃ g : G, matrixValue ρ g = permutationMatrix σ

/-- The averaged Gram matrix commutes with physical permutations because
those particular matrices remain standard-unitary. -/
theorem gramMatrix_commutes_wirePermutations
    (ρ : G →* (SliceMatrix n s)ˣ) (hρ : ContainsWirePermutations ρ) :
    CommutesWithWirePermutations (gramMatrix ρ) := by
  intro σ
  obtain ⟨g, hg⟩ := hρ σ
  have hu : GateSemantics.IsUnitary (matrixValue ρ g) := by
    rw [hg]
    exact permutationMatrix_isUnitary σ
  simpa only [hg] using gramMatrix_commutes_of_unitary ρ g hu

/-- Scalar restriction of the actual Gram sum is derived from the incidence
commutant calculation. No positive scalar is an input hypothesis. -/
theorem gramOperator_scalar_on_harmonic
    (ρ : G →* (SliceMatrix n s)ˣ) (hρ : ContainsWirePermutations ρ) :
    ∃ c : ℂ, ∀ v ∈ harmonicSpace n s, gramOperator ρ v = c • v := by
  obtain ⟨c, hc⟩ := scalar_on_harmonic (gramMatrix_commutes_wirePermutations ρ hρ)
  refine ⟨c, ?_⟩
  intro v hv
  apply WithLp.ofLp_injective 2
  simpa only [gramOperator, Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul] using
    hc v.ofLp ((mem_harmonicSpace n s v).mp hv)

/-- The scalar of the actual Gram operator is real and strictly positive.
The zero harmonic subspace is included by choosing the harmless scalar one. -/
theorem gramOperator_positive_scalar_on_harmonic
    (ρ : G →* (SliceMatrix n s)ˣ) (hρ : ContainsWirePermutations ρ) :
    ∃ b : ℝ, 0 < b ∧ ∀ v ∈ harmonicSpace n s,
      gramOperator ρ v = (b : ℂ) • v := by
  obtain ⟨c, hc⟩ := gramOperator_scalar_on_harmonic ρ hρ
  by_cases hex : ∃ v ∈ harmonicSpace n s, v ≠ 0
  · obtain ⟨u, hu, hu0⟩ := hex
    have hnorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hpair : c * ((‖u‖ ^ 2 : ℝ) : ℂ) = (averagedNormSq ρ u.ofLp : ℂ) := by
      have h := inner_gramOperator ρ u u
      rw [hc u hu, averagedPairing_self] at h
      simpa [inner_self_eq_norm_sq_to_K] using h
    have him : c.im * ‖u‖ ^ 2 = 0 := by
      have h := congrArg Complex.im hpair
      simpa only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        mul_zero, zero_add] using h
    have himzero : c.im = 0 := (mul_eq_zero.mp him).resolve_right hnorm.ne'
    have hreal : c = (c.re : ℂ) := by
      apply Complex.ext <;> simp [himzero]
    have hcpos : 0 < c.re := by
      have h := gramOperator_positive ρ u hu0
      rw [metricQuadratic_scalar (gramOperator ρ) c u (hc u hu)] at h
      by_contra hc0
      have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc0) hnorm.le
      linarith
    refine ⟨c.re, hcpos, ?_⟩
    intro v hv
    calc
      gramOperator ρ v = c • v := hc v hv
      _ = (c.re : ℂ) • v := congrArg (fun z : ℂ => z • v) hreal
  · refine ⟨1, zero_lt_one, ?_⟩
    intro v hv
    have hv0 : v = 0 := by
      by_contra h
      exact hex ⟨v, hv, h⟩
    simp [hv0]

/-- The genuine compressed operator has Euclidean operator norm at most one,
even when the finite group was obtained through a non-unitary field
embedding. Only finiteness and containment of physical permutations enter. -/
theorem harmonic_compression_norm_le_one
    (ρ : G →* (SliceMatrix n s)ˣ) (hρ : ContainsWirePermutations ρ) (g : G) :
    ‖(projection n s).comp
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Slice n s) (matrixValue ρ g)).comp (projection n s))‖ ≤ 1 := by
  exact compression_norm_le_one_of_scalar_metric (harmonicSpace n s)
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Slice n s) (matrixValue ρ g)) (gramOperator ρ)
    (gramOperator_symmetric ρ) (gramOperator_positive ρ)
    (matrixValue_gram_isometry ρ g) (by
      obtain ⟨b, _, hb⟩ := gramOperator_positive_scalar_on_harmonic ρ hρ
      exact ⟨(b : ℂ), hb⟩)

end FiniteGroupCompression

end

end AdditiveDichotomyRebuild.HarmonicSliceProjection
