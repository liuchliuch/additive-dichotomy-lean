import AdditiveDichotomyRebuild.ResidualNativeMultiplicityAssembly
import AdditiveDichotomyRebuild.NativeBellCrosspointFactors
import AdditiveDichotomyRebuild.NativeHRepresentativeCover

/-!
# The actual H and Bell source family spans the residual bulk commutant

The finite regular-ray family from native zero geometry is identified with
literal H-pair products, their replica swaps, and mixed outer products of
actual native Bell forms. Only a spanning superset is needed; incompatible
pairs of H characters are not claimed to solve the native equations.

Together with the supported-span transport this removes the physical
second-bulk source-span premise from the multiplicity adapter. Actual
bulk growth and its invariant isometric coordinates remain independent
inputs. For an actual irreducible slice, first-family scalar compression
is derived from the prepared exact characters and Schur's lemma.
-/
namespace AdditiveDichotomyRebuild.ResidualNativeSourceSpan

open GateSemantics ProjectiveTower ReplicaTensorEquations
open InvertibleTensorLinearization InvertibleUnarySolutions SingularUnarySolutions
open TensorFrameReflection TwoReplicaUnitaryRigidity TwoReplicaUniversalUnitary
open NativeProductCharacterBridge NativeHRepresentativeCover UnarySymmetryGroups
open NativeBellCrosspointFactors NativeBellCharacterBridge NativeBellMultiplicityAdapter
open NativeTwoReplicaBulkExclusion ResidualNativeBulkAssembly
open ResidualNativeMultiplicityAssembly NativePolynomialJacobianBridge
open SingularTensorCover FiniteSingularTensorCover
open MultiplicitySliceCompression DesignCommutantGenerators
open BulkPhysicalOverlap BulkMatrixDensity BulkDensitySpectrum
open BulkTensorGeometry hiding Bits
open ActualUnaryBulkExclusion RankOneSchmidtNeighborhood Filter
open scoped Matrix Kronecker Topology Matrix.Norms.Elementwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The actual tensor-power action of a chosen representative of H. -/
def hPower (G : GateLibrary) (n : ℕ) (q : H G) : QubitMatrix n :=
  GateSemantics.tensorPower (UnarySymmetryGroups.matrix (representative G q)) n

theorem nativeTwoMatrixEquiv_product (n : ℕ) (A B : GateSemantics.UnaryMatrix) :
    nativeTwoMatrixEquiv n
      (homogeneous (encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor A B)) n) =
      GateSemantics.tensorPower A n ⊗ₖ GateSemantics.tensorPower B n :=
  wholeReplicaMatrix_product n A B

theorem swapOperator_eq_flipMatrix {α : Type*} [DecidableEq α] :
    swapOperator α = (flipMatrix : Matrix (α × α) (α × α) ℂ) := by
  ext y x
  have he : y = x.swap ↔ y.swap = x := by
    constructor
    · intro h
      rw [h, Prod.swap_swap]
    · intro h
      rw [← h, Prod.swap_swap]
  simp only [swapOperator, flipMatrix, he]

theorem nativeTwoMatrixEquiv_swap (n : ℕ) :
    nativeTwoMatrixEquiv n (homogeneous (encodePairMatrix localSwap) n) =
      (flipMatrix : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ) := by
  change SingularTensorProjectors.replicaHomogeneous localSwap n = _
  rw [replicaHomogeneous_localSwap, swapOperator_eq_flipMatrix]

theorem nativeTwoMatrixEquiv_swapped_product (n : ℕ) (A B : GateSemantics.UnaryMatrix) :
    nativeTwoMatrixEquiv n
      (homogeneous (encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor A B * localSwap)) n) =
      (GateSemantics.tensorPower A n ⊗ₖ GateSemantics.tensorPower B n) * flipMatrix := by
  rw [encodePairMatrix_mul, homogeneous_mul, nativeTwoMatrixEquiv_mul,
    nativeTwoMatrixEquiv_product, nativeTwoMatrixEquiv_swap]

/-- Every invertible regular power belongs to the literal H-pair source
span, with its scalar power and optional replica swap retained. -/
theorem invertible_native_power_mem_source_span (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (n : ℕ)
    {A : LocalMatrix 2} (hA : IsUnit A) (hN : NativeTensorEquations G 2 A) :
    nativeTwoMatrixEquiv n (homogeneous A n) ∈
      Submodule.span ℂ (Set.range (sourceGenerator (hPower G n)
        (fun B : NativeBellForm G => bellVector B n))) := by
  obtain ⟨⟨q, r, b⟩, c, hc, he⟩ := residual_invertible_H_representative hf hp hm hA hN
  rw [he, homogeneous_smul, map_smul]
  apply Submodule.smul_mem
  cases b
  · change nativeTwoMatrixEquiv n (homogeneous
      (encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor
        (UnarySymmetryGroups.matrix (representative G q))
        (UnarySymmetryGroups.matrix (representative G r)))) n) ∈ _
    rw [nativeTwoMatrixEquiv_product]
    exact Submodule.subset_span ⟨Sum.inl (Sum.inl (q, r)), rfl⟩
  · change nativeTwoMatrixEquiv n (homogeneous
      (encodePairMatrix (TwoReplicaUnitaryRigidity.pairTensor
        (UnarySymmetryGroups.matrix (representative G q))
        (UnarySymmetryGroups.matrix (representative G r)) * localSwap)) n) ∈ _
    rw [nativeTwoMatrixEquiv_swapped_product]
    exact Submodule.subset_span ⟨Sum.inl (Sum.inr (q, r)), rfl⟩

/-- Every singular regular power is a mixed outer product of actual
native Bell vectors, rather than merely two arbitrary unitary forms. -/
theorem bell_native_power_mem_source_span (G : GateLibrary) (n : ℕ)
    {A : LocalMatrix 2} (hA : BellToBell (decodePairMatrix A))
    (hN : NativeTensorEquations G 2 A) :
    nativeTwoMatrixEquiv n (homogeneous A n) ∈
      Submodule.span ℂ (Set.range (sourceGenerator (hPower G n)
        (fun B : NativeBellForm G => bellVector B n))) := by
  obtain ⟨B, C, c, hc, he⟩ := native_bellToBell_factors hA hN
  rw [he, homogeneous_smul, map_smul]
  apply Submodule.smul_mem
  change bellPairMatrixEquiv n (homogeneous (localBellCrosspoint B C) n) ∈ _
  rw [localBellCrosspoint_power]
  exact Submodule.subset_span ⟨Sum.inr (B, C), rfl⟩

theorem regular_native_power_mem_source_span (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (n : ℕ) (i : RegularRay G) :
    physicalNativePower n (normalizedRegularVector i) ∈
      Submodule.span ℂ (Set.range (sourceGenerator (hPower G n)
        (fun B : NativeBellForm G => bellVector B n))) := by
  let A := (matrixEuclideanEquiv 2).symm (normalizedRegularVector i)
  have hA : A ≠ 0 := normalizedRegularMatrix_ne_zero i
  have hR : matrixRay A ∈ regularNativeRays G := by
    rw [normalizedRegularMatrix_ray]
    exact i.property
  obtain ⟨hN, hu | hb⟩ := (mem_regularNativeRays_iff hA).mp hR
  · exact invertible_native_power_mem_source_span G hf hp hm n hu hN
  · exact bell_native_power_mem_source_span G n hb hN

/-- Coordinate compression carries the proved native source family to
exactly the first-family actions and restricted Bell vectors used by the
multiplicity-slice theorem. -/
theorem compressed_regular_power_mem_source_span
    {v : Type*} [Fintype v] [DecidableEq v]
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (n : ℕ) (K : Matrix (Bits n) v ℂ) (i : RegularRay G) :
    compress (pairInclusion K) (physicalNativePower n (normalizedRegularVector i)) ∈
      Submodule.span ℂ (Set.range (sourceGenerator (fun q => compress K (hPower G n q))
        (bulkBellVector (G := G) K))) := by
  have h := Submodule.mem_map_of_mem (f := compress (pairInclusion K))
    (regular_native_power_mem_source_span G hf hp hm n i)
  rw [Submodule.map_span, ← Set.range_comp] at h
  change compress (pairInclusion K) (physicalNativePower n (normalizedRegularVector i)) ∈
    Submodule.span ℂ (Set.range fun k =>
      sourceGenerator (fun q => compress K (hPower G n q))
        (fun C : NativeBellForm G => (pairInclusion K).conjTranspose.mulVec (bellVector C n)) k)
  simpa only [Function.comp_def, compress_sourceGenerator] using h

/-- The physical second-bulk span is now derived from the original
residual zero geometry, with actual H representatives and native Bell
indices. The invariant bulk is still the given bulk, not the entire
physical Hilbert space. -/
theorem residual_native_bulk_source_span
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (B : ∀ n, Submodule ℂ (EuclideanSpace ℂ (Bits n)))
    (hBinv : ∀ n, Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) (B n))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (Bits n))),
      S ≤ B n → S ≠ ⊥ →
      Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop, ∀ (v : Type) [Fintype v] [DecidableEq v]
      (ρ : widthGroup G n →* Matrix.unitaryGroup v ℂ)
      (K : Matrix (Bits n) v ℂ),
      K.conjTranspose * K = 1 →
      (∀ u, (widthUnitaryRepresentation G n u).val * K = K * (ρ u).val) →
      K * K.conjTranspose = orthogonalProjectionMatrix (B n) →
      pairCommutant (fun u => (ρ u).val) ≤
        Submodule.span ℂ (Set.range (sourceGenerator (fun q => compress K (hPower G n q))
          (bulkBellVector (G := G) K))) := by
  filter_upwards [residual_native_bulk_coordinate_span G hf hp hm B hBinv κ hκ hbulk]
    with n hn
  intro v _ _ ρ K hiso hK hP
  apply (hn v ρ K hiso hK hP).trans
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact compressed_regular_power_mem_source_span G hf hp hm n K i

/-- Exact native unary characters make every chosen H representative
commute with the entire actual width group, including physical permutations. -/
theorem hPower_width_commutes (G : GateLibrary)
    (hexact : TensorSquareReduction.HasExactUnaryCharacters G)
    (n : ℕ) (q : H G) (u : widthGroup G n) :
    hPower G n q * (u.val : QubitMatrix n) =
      (u.val : QubitMatrix n) * hPower G n q := by
  have hex := hexact (toFrame (representative G q)) (representative_mem G q)
  have hN := (exactUnarySymmetry_iff_native G (toFrame (representative G q))).mp hex
  have h := (commutesWithReplicatedWidthGroup_iff G n 1 _).mp
    (nativeTensorEquations_commutes_all_widths hN n) u.val u.property
  rw [replicated_one_bridge, homogeneous_one_bridge,
    ← reindex_mul, ← reindex_mul] at h
  exact (reindex_injective (siteOneEquiv n) (siteOneEquiv n) h).symm

/-- Compression by a genuine intertwiner preserves ordinary commutation.
No preservation of the chosen copy by A, or isometry assumption, is needed. -/
theorem compress_commutes_of_intertwines
    {F r s : Type*} [Group F] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    (ρ : F →* Matrix.unitaryGroup r ℂ) (σ : F →* Matrix.unitaryGroup s ℂ)
    (K : Matrix r s ℂ) (hK : ∀ g, (ρ g).val * K = K * (σ g).val)
    (A : Matrix r r ℂ) (hA : ∀ g, A * (ρ g).val = (ρ g).val * A) :
    ∀ g, compress K A * (σ g).val = (σ g).val * compress K A := by
  intro g
  have hadj := adjoint_intertwines ρ σ K hK g
  change (K.conjTranspose * A * K) * (σ g).val =
    (σ g).val * (K.conjTranspose * A * K)
  calc
    (K.conjTranspose * A * K) * (σ g).val =
        K.conjTranspose * A * (K * (σ g).val) := Matrix.mul_assoc _ _ _
    _ = K.conjTranspose * A * ((ρ g).val * K) := by rw [← hK g]
    _ = K.conjTranspose * (A * (ρ g).val) * K := by simp only [Matrix.mul_assoc]
    _ = K.conjTranspose * ((ρ g).val * A) * K := by rw [hA g]
    _ = (K.conjTranspose * (ρ g).val) * A * K := by simp only [Matrix.mul_assoc]
    _ = ((σ g).val * K.conjTranspose) * A * K := by rw [hadj]
    _ = (σ g).val * (K.conjTranspose * A * K) := by simp only [Matrix.mul_assoc]

/-- The first-family scalar compression follows from exact native
characters and Schur's lemma on the actual irreducible slice. -/
theorem hPower_slice_eq_scalar
    {v m : Type*} [Fintype v] [DecidableEq v] [Fintype m] [DecidableEq m]
    (G : GateLibrary) (hexact : TensorSquareReduction.HasExactUnaryCharacters G)
    (n : ℕ) (ρ : widthGroup G n →* Matrix.unitaryGroup v ℂ)
    (σ : widthGroup G n →* Matrix.unitaryGroup m ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation σ)]
    (K : Matrix (Bits n) v ℂ)
    (hK : ∀ u, (widthUnitaryRepresentation G n u).val * K = K * (ρ u).val)
    (J : Matrix v m ℂ) (hJ : ∀ u, (ρ u).val * J = J * (σ u).val)
    (q : H G) :
    ∃ c : ℂ, compress J (compress K (hPower G n q)) = c • (1 : Matrix m m ℂ) := by
  apply MultiplicityBellForms.commuting_eq_scalar σ
  apply compress_commutes_of_intertwines ρ σ J hJ
  exact compress_commutes_of_intertwines (widthUnitaryRepresentation G n) ρ K hK
    (hPower G n q) (hPower_width_commutes G hexact n q)

/-- The actual irreducible multiplicity slice has the unitary or a single
nondegenerate symmetric/skew form commutant. Native zero geometry, the
entire second-bulk source span, and scalar compression of every actual
H action are derived above. The one common Bell character is derived
by the prepared native-character theorem. -/
theorem residual_native_multiplicity_dichotomy
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : TensorSquareReduction.HasExactUnaryCharacters G)
    (B : ∀ n, Submodule ℂ (EuclideanSpace ℂ (Bits n)))
    (hBinv : ∀ n, Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) (B n))
    (κ : ℝ) (hκ : 0 < κ)
    (hbulk : ∀ n (S : Submodule ℂ (EuclideanSpace ℂ (Bits n))),
      S ≤ B n → S ≠ ⊥ →
      Invariant (fun g => (flattening (nativeWidthRepresentation G n g)).toLinearMap) S →
      Real.exp (κ * n) ≤ (Module.finrank ℂ S : ℝ)) :
    ∀ᶠ n in atTop, ∀ (v m : Type) [Fintype v] [DecidableEq v] [Fintype m] [DecidableEq m]
      (ρ : widthGroup G n →* Matrix.unitaryGroup v ℂ)
      (σ : widthGroup G n →* Matrix.unitaryGroup m ℂ)
      [Representation.IsIrreducible (MultiplicityBellForms.representation σ)]
      (K : Matrix (Bits n) v ℂ),
      K.conjTranspose * K = 1 →
      (∀ u, (widthUnitaryRepresentation G n u).val * K = K * (ρ u).val) →
      K * K.conjTranspose = orthogonalProjectionMatrix (B n) →
      ∀ (J : Matrix v m ℂ), J.conjTranspose * J = 1 →
      (∀ u, (ρ u).val * J = J * (σ u).val) →
      ∃ ξ : widthGroup G n →* ℂˣ,
        pairCommutant (fun u => (σ u).val) = unitarySpan ∨
          ∃ C : NativeBellForm G, compressedBell J (bulkBellVector K C) ≠ 0 ∧
            compressedBell J (bulkBellVector K C) ∈ MultiplicityBellForms.tensorSpace σ ξ ∧
            IsUnit (compressedBell J (bulkBellVector K C)) ∧
            ((compressedBell J (bulkBellVector K C)).transpose = compressedBell J (bulkBellVector K C) ∨
              (compressedBell J (bulkBellVector K C)).transpose = -compressedBell J (bulkBellVector K C)) ∧
            (Matrix.toLin' (contraction (vec (compressedBell J (bulkBellVector K C))))).range =
              Submodule.span ℂ {vec (compressedBell J (bulkBellVector K C))} ∧
            pairCommutant (fun u => (σ u).val) =
              formSpan (vec (compressedBell J (bulkBellVector K C))) := by
  filter_upwards [residual_native_bulk_source_span G hf hp hm B hBinv κ hκ hbulk]
    with n hn
  intro v m _ _ _ _ ρ σ _ K hisoK hK hP J hisoJ hJ
  exact native_pairCommutant_eq_unitary_or_form G hexact n ρ σ K hK J hisoJ hJ
    (fun q => compress K (hPower G n q))
    (hPower_slice_eq_scalar G hexact n ρ σ K hK J hJ) (hn v ρ K hisoK hK hP)

end
end AdditiveDichotomyRebuild.ResidualNativeSourceSpan
