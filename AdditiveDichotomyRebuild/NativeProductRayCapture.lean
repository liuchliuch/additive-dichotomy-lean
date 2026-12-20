import AdditiveDichotomyRebuild.NativeUnaryBootstrapAssembly

/-!
# Product eigenrays in the canonical exceptional space

A common native product eigenray gives a literal one-dimensional invariant
subspace at every physical width, even when its gate eigenvalues are nontrivial.
The canonical small-isotypic exceptional space therefore contains it.
-/
namespace AdditiveDichotomyRebuild.NativeProductRayCapture

open GateSemantics ProjectiveTower ReplicaTensorEquations
open SingularUnarySolutions HomogeneousRayReflection InvertibleUnarySolutions
open TensorSquareReduction TensorFrameReflection TensorMonomialReflection NativeBulkCoordinateTransport CanonicalNativeBulk
open ExceptionalThresholdStability CanonicalExceptionalSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The rank-one projector associated to a native product ray satisfies the
actual unary equations. -/
theorem eigenray_native_outer {G : GateLibrary} {v : UnaryState}
    (hv : CommonHomogeneousEigenray G v) :
    NativeTensorEquations G 1 (encodeUnaryMatrix (outer v v)) := by
  have hs : SameNativeEigenphases G v v := by
    refine ⟨hv.1, hv.1, ?_⟩
    intro g
    obtain ⟨z, hz, hvz⟩ := hv.2 g
    exact ⟨z, hz, hvz, hvz⟩
  simpa only [one_smul] using
    (nativeTensorEquations_scaled_outer_iff G one_ne_zero hv.1 hv.1).mpr hs

/-- Native gate eigenrays remain eigenrays of every ordered placement,
permutation, and group element. The eigenvalue is allowed to depend on that
element. -/
theorem eigenray_width {G : GateLibrary} {v : UnaryState}
    (hv : CommonHomogeneousEigenray G v) (n : ℕ) (u : widthGroup G n) :
    ∃ z : ℂ, star z * z = 1 ∧
      (u.val : QubitMatrix n).mulVec (homogeneousState v n) = z • homogeneousState v n := by
  have h := (commutesWithReplicatedWidthGroup_iff G n 1 _).mp
    (nativeTensorEquations_commutes_all_widths (eigenray_native_outer hv) n) u.val u.property
  rw [replicated_one_bridge, homogeneous_one_bridge,
    ← reindex_mul, ← reindex_mul] at h
  have hc := reindex_injective (siteOneEquiv n) (siteOneEquiv n) h
  rw [tensorPower_outer] at hc
  obtain ⟨z, hz, hvz, _⟩ :=
    (unitary_commutes_outer_iff (widthGroup_isUnitary u.property)
      (homogeneousState_ne_zero hv.1 n) (homogeneousState_ne_zero hv.1 n)).mp hc
  exact ⟨z, hz, hvz⟩

/-- The literal physical Euclidean product vector. -/
def productVector (v : UnaryState) (n : ℕ) : EuclideanSpace ℂ (Bits n) :=
  WithLp.toLp 2 (homogeneousState v n)

theorem productVector_ne_zero {v : UnaryState} (hv : v ≠ 0) (n : ℕ) :
    productVector v n ≠ 0 := by
  intro h
  apply homogeneousState_ne_zero hv n
  exact congrArg (WithLp.ofLp) h

theorem eigenray_physical {G : GateLibrary} {v : UnaryState}
    (hv : CommonHomogeneousEigenray G v) (n : ℕ) (u : widthGroup G n) :
    ∃ z : ℂ, star z * z = 1 ∧
      physicalRepresentation G n u (productVector v n) = z • productVector v n := by
  obtain ⟨z, hz, hvz⟩ := eigenray_width hv n u
  refine ⟨z, hz, ?_⟩
  apply WithLp.ofLp_injective 2
  exact hvz

/-- The common product eigenray as an actual subrepresentation. -/
def productLine {G : GateLibrary} {v : UnaryState}
    (hv : CommonHomogeneousEigenray G v) (n : ℕ) :
    Subrepresentation (physicalRepresentation G n) where
  toSubmodule := Submodule.span ℂ {productVector v n}
  apply_mem_toSubmodule u x hx := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨z, _, hz⟩ := eigenray_physical hv n u
    rw [map_smul, hz, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨c * z, rfl⟩

theorem productLine_finrank {G : GateLibrary} {v : UnaryState}
    (hv : CommonHomogeneousEigenray G v) (n : ℕ) :
    Module.finrank ℂ (productLine hv n).toSubmodule = 1 :=
  finrank_span_singleton (productVector_ne_zero hv.1 n)

/-- All native product eigenrays lie in the intrinsic exceptional sector
at every width and every nonnegative exponential cutoff. -/
theorem native_product_eigenray_captured {G : GateLibrary} {v : UnaryState}
    (hv : CommonHomogeneousEigenray G v) (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ) :
    productVector v n ∈
      (exceptionalAt (physicalRepresentation G) κ n).toSubmodule := by
  have hdim : Module.finrank ℂ (productLine hv n).toSubmodule ≤ threshold κ n := by
    rw [productLine_finrank, le_threshold_iff]
    simpa only [Nat.cast_one] using Real.one_le_exp (mul_nonneg hκ (Nat.cast_nonneg n))
  exact small_subrepresentation_le (physicalRepresentation G n)
    (physicalRepresentation_isUnitary G n) (threshold κ n) (productLine hv n) hdim
    (Submodule.subset_span (Set.mem_singleton (productVector v n)))

end
end AdditiveDichotomyRebuild.NativeProductRayCapture
