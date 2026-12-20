import AdditiveDichotomyRebuild.TwoReplicaTensorEigenbasis
import AdditiveDichotomyRebuild.FullLocalNormalizerProduct

/-!
# Strict contraction forces P or M

The tensor eigenbasis gives the required eigenspace equality.
Native covariance then gives normalization of the image.
The one-dimensional normalizer theorem yields a common monomial frame,
and the higher-dimensional theorem gives product preservation.
The endpoint cases with top value zero or one are separate.
-/

namespace AdditiveDichotomyRebuild.TwoReplicaStrictBranch

open GateSemantics TwoReplicaUnitaryRigidity
open OneSitePauliAlgebra hiding UnaryMatrix
open TwoReplicaChannelCovariance TwoReplicaGramSpectrum TwoReplicaTensorEigenbasis
open PauliSamplingCoordinates LocalAdjointProductRigidity
open AxisLineNormalization GlobalCommonDiagonal OneAxisNormalizerMonomial
open scoped BigOperators Matrix

noncomputable section

/-- The actual local eigenspace, with Hermiticity and trace zero retained. -/
def gramLocalEigenspace (T : PairMatrix) (r : ℝ) : Submodule ℝ UnaryMatrix where
  carrier := {X | X ∈ tracelessHermitian ∧ channelGram T X = (r : ℂ) • X}
  zero_mem' := ⟨tracelessHermitian.zero_mem, by rw [map_zero, smul_zero]⟩
  add_mem' := by
    rintro X Y ⟨hX, heX⟩ ⟨hY, heY⟩
    exact ⟨tracelessHermitian.add_mem hX hY, by rw [map_add, heX, heY, smul_add]⟩
  smul_mem' := by
    rintro c X ⟨hX, heX⟩
    refine ⟨tracelessHermitian.smul_mem c hX, ?_⟩
    change (channelGram T).restrictScalars ℝ (c • X) = (r : ℂ) • (c • X)
    rw [map_smul, LinearMap.restrictScalars_apply, heX]
    exact smul_comm _ _ _

theorem gramLocalEigenspace_le (T : PairMatrix) (r : ℝ) :
    gramLocalEigenspace T r ≤ tracelessHermitian := fun _ h => h.1

theorem gramEigenbasis_mem_local (T : PairMatrix) (hT : IsUnitary T) (j : Fin 3) :
    (gramEigenbasis T hT j : UnaryMatrix) ∈
      gramLocalEigenspace T (gramEigenvalues T hT j) :=
  ⟨(gramEigenbasis T hT j).property, gramEigenbasis_actual_eigen T hT j⟩

theorem gramLocalEigenspace_finrank_pos (T : PairMatrix) (hT : IsUnitary T) (j : Fin 3) :
    0 < Module.finrank ℝ (gramLocalEigenspace T (gramEigenvalues T hT j)) := by
  apply (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mpr
  refine ⟨⟨gramEigenbasis T hT j, gramEigenbasis_mem_local T hT j⟩, ?_⟩
  intro h
  exact gramEigenbasis_actual_ne_zero T hT j (congrArg Subtype.val h)

/-- The tensor and physical-placement notations have identical entries. -/
theorem siteOperator_eq_tensor {n : ℕ} (i : Fin n) (X : UnaryMatrix) :
    siteOperator i X = tensor (fun k => if k = i then X else 1) := rfl

theorem tensor_single_smul {n : ℕ} (i : Fin n) (c : ℂ) (X : UnaryMatrix) :
    tensor (fun k : Fin n => if k = i then c • X else 1) = c • siteOperator i X := by
  classical
  have he : (fun k : Fin n => if k = i then c • X else 1) =
      fun k => (if k = i then c else 1) • (if k = i then X else 1) := by
    funext k
    by_cases h : k = i <;> simp [h]
  rw [he, tensor_family_smul, siteOperator_eq_tensor]
  congr 1
  simp

theorem siteOperator_gram_eigen {T : PairMatrix} (hT : IsUnitary T)
    {r : ℝ} {X : UnaryMatrix} (hX : X ∈ gramLocalEigenspace T r)
    {n : ℕ} (i : Fin n) :
    tensorPowerLinear (channelGram T) n (siteOperator i X) =
      (r : ℂ) • siteOperator i X := by
  classical
  rw [siteOperator_eq_tensor, tensorPowerLinear_tensor]
  have he : (fun k : Fin n => channelGram T (if k = i then X else 1)) =
      fun k => if k = i then (r : ℂ) • X else 1 := by
    funext k
    by_cases h : k = i <;> simp [h, hX.2, channelGram_one hT]
  rw [he, tensor_single_smul]
  rfl

def wideHermitianEigenspace (T : PairMatrix) (n : ℕ) (r : ℝ) :
    Submodule ℝ (QubitMatrix n) where
  carrier := {X | X.conjTranspose = X ∧
    tensorPowerLinear (channelGram T) n X = (r : ℂ) • X}
  zero_mem' := ⟨by simp, by rw [map_zero, smul_zero]⟩
  add_mem' := by
    rintro X Y ⟨hX, heX⟩ ⟨hY, heY⟩
    exact ⟨by simp [Matrix.conjTranspose_add, hX, hY],
      by rw [map_add, heX, heY, smul_add]⟩
  smul_mem' := by
    rintro c X ⟨hX, heX⟩
    refine ⟨by simp [Matrix.conjTranspose_smul, hX], ?_⟩
    change ((tensorPowerLinear (channelGram T) n).restrictScalars ℝ) (c • X) =
      (r : ℂ) • (c • X)
    rw [map_smul, LinearMap.restrictScalars_apply, heX]
    exact smul_comm _ _ _

theorem siteSpace_le_wideHermitianEigenspace {T : PairMatrix} (hT : IsUnitary T)
    (n : ℕ) (r : ℝ) :
    siteSpace (gramLocalEigenspace T r) n ≤ wideHermitianEigenspace T n r := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, X, hX, rfl⟩
  refine ⟨?_, siteOperator_gram_eigen hT hX i⟩
  have hH : X.conjTranspose = X := hX.1.1
  rw [siteOperator_eq_tensor, tensor_conjTranspose]
  congr 1
  funext k
  by_cases h : k = i <;> simp [h, hH]

theorem fullGramBasis_mem_local (T : PairMatrix) (hT : IsUnitary T)
    {r : ℝ} (a : Fin 4) (ha : a ≠ 0) (he : fullGramEigenvalues T hT a = r) :
    fullGramBasis T hT a ∈ gramLocalEigenspace T r := by
  have hp : fullGramBasis T hT a ∈ tracelessHermitian := by
    revert ha
    refine Fin.cases ?_ (fun j _ => ?_) a
    · intro h
      exact False.elim (h rfl)
    · simpa only [fullGramBasis_apply, fullGramFamily_succ] using
        (gramEigenbasis T hT j).property
  exact ⟨hp, by rw [← he]; exact fullGramBasis_eigen T hT a⟩

theorem one_active_tensor_eq_site (T : PairMatrix) (hT : IsUnitary T)
    {n : ℕ} (p : Label n) (i : Fin n) (hothers : ∀ k, k ≠ i → p k = 0) :
    gramTensorBasis T hT n p = siteOperator i (fullGramBasis T hT (p i)) := by
  rw [gramTensorBasis_apply, siteOperator_eq_tensor]
  congr 1
  funext k
  by_cases h : k = i
  · subst k
    simp
  · simp only [hothers k h, fullGramBasis_apply, fullGramFamily_zero, if_neg h]

private theorem real_smul_matrix_eq {n : ℕ} (c : ℝ) (X : QubitMatrix n) :
    c • X = (c : ℂ) • X := by
  ext i j
  rfl

/-- The source one-site eigenspace equality, for the actual operator and
actual real physical-site space, is proved here rather than assumed. -/
theorem strict_gram_eigenspace_eq_siteSpace (T : PairMatrix) (hT : IsUnitary T)
    (j : Fin 3) (hmax : ∀ k, gramEigenvalues T hT k ≤ gramEigenvalues T hT j)
    (hr0 : 0 < gramEigenvalues T hT j) (hr1 : gramEigenvalues T hT j < 1)
    (n : ℕ) :
    wideHermitianEigenspace T n (gramEigenvalues T hT j) =
      siteSpace (gramLocalEigenspace T (gramEigenvalues T hT j)) n := by
  apply le_antisymm
  · rintro X ⟨hH, hX⟩
    rw [← (gramTensorBasis T hT n).sum_repr X]
    apply Submodule.sum_mem
    intro p hp
    by_cases hactive : TensorSpectralSeparation.OneActiveAtTop
        (fullGramEigenvalues T hT) (gramEigenvalues T hT j) p
    · obtain ⟨i, hi, he, hothers⟩ := hactive
      rw [← gramTensorBasis_coordinate_real T hT n hH p,
        one_active_tensor_eq_site T hT p i hothers, ← real_smul_matrix_eq]
      apply Submodule.smul_mem
      exact site_mem_siteSpace _ i (fullGramBasis_mem_local T hT (p i) hi he)
    · rw [strict_gram_tensor_support T hT j hmax hr0 hr1 n hX p hactive, zero_smul]
      exact Submodule.zero_mem _
  · exact siteSpace_le_wideHermitianEigenspace hT n _

/-! ## Native covariance now supplies actual submodule normalization -/

def conjugationRealEquiv {n : ℕ} (U : QubitMatrix n) (hU : IsUnitary U) :
    QubitMatrix n ≃ₗ[ℝ] QubitMatrix n where
  toLinearMap := conjugationLinear U
  invFun := conjugationLinear U.conjTranspose
  left_inv := conjugation_inverse_left hU
  right_inv := conjugation_inverse_right hU

theorem native_wideHermitianEigenspace_map_le {G : GateLibrary} {T : PairMatrix}
    (hN : ReplicaTensorEquations.NativeTensorEquations G 2 (encodePairMatrix T))
    (g : Fin G.size) (r : ℝ) :
    (wideHermitianEigenspace T (G.arity g) r).map
      (conjugationLinear (G.matrix g)) ≤ wideHermitianEigenspace T (G.arity g) r := by
  rintro _ ⟨X, ⟨hH, hX⟩, rfl⟩
  refine ⟨?_, native_channelGram_eigenvector hN g hX⟩
  change (G.matrix g * X * (G.matrix g).conjTranspose).conjTranspose =
    G.matrix g * X * (G.matrix g).conjTranspose
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hH, Matrix.mul_assoc]

theorem native_wideHermitianEigenspace_normalizes {G : GateLibrary} {T : PairMatrix}
    (hN : ReplicaTensorEquations.NativeTensorEquations G 2 (encodePairMatrix T))
    (g : Fin G.size) (r : ℝ) :
    (wideHermitianEigenspace T (G.arity g) r).map
      (conjugationLinear (G.matrix g)) = wideHermitianEigenspace T (G.arity g) r := by
  apply Submodule.eq_of_le_of_finrank_eq (native_wideHermitianEigenspace_map_le hN g r)
  exact (conjugationRealEquiv (G.matrix g) (G.unitary g)).finrank_map_eq _

theorem native_strict_top_siteSpace_normalizes {G : GateLibrary} {T : PairMatrix}
    (hT : IsUnitary T)
    (hN : ReplicaTensorEquations.NativeTensorEquations G 2 (encodePairMatrix T))
    (j : Fin 3) (hmax : ∀ k, gramEigenvalues T hT k ≤ gramEigenvalues T hT j)
    (hr0 : 0 < gramEigenvalues T hT j) (hr1 : gramEigenvalues T hT j < 1)
    (g : Fin G.size) :
    (siteSpace (gramLocalEigenspace T (gramEigenvalues T hT j)) (G.arity g)).map
      (conjugationLinear (G.matrix g)) =
        siteSpace (gramLocalEigenspace T (gramEigenvalues T hT j)) (G.arity g) := by
  rw [← strict_gram_eigenspace_eq_siteSpace T hT j hmax hr0 hr1]
  exact native_wideHermitianEigenspace_normalizes hN g _

/-- The source's entire 0<s<1 branch, with r=s²: actual native covariance,
actual spectral separation, and actual normalizers force one of the two
original library alternatives. All native widths, including zero, remain. -/
theorem strict_top_eigenvalue_forces_product_or_monomial
    {G : GateLibrary} {T : PairMatrix} (hT : IsUnitary T)
    (hN : ReplicaTensorEquations.NativeTensorEquations G 2 (encodePairMatrix T))
    (j : Fin 3) (hmax : ∀ k, gramEigenvalues T hT k ≤ gramEigenvalues T hT j)
    (hr0 : 0 < gramEigenvalues T hT j) (hr1 : gramEigenvalues T hT j < 1) :
    SatisfiesProductCondition G ∨ SatisfiesMonomialCondition G := by
  let L := gramLocalEigenspace T (gramEigenvalues T hT j)
  have hpos : 0 < Module.finrank ℝ L := gramLocalEigenspace_finrank_pos T hT j
  have hH : ∀ X ∈ L, Hermitian X := fun _ hX => hX.1.1
  have ht : ∀ X ∈ L, Matrix.trace X = 0 := fun _ hX => hX.1.2
  have hn : ∀ g, (siteSpace L (G.arity g)).map (conjugationLinear (G.matrix g)) =
      siteSpace L (G.arity g) :=
    native_strict_top_siteSpace_normalizes hT hN j hmax hr0 hr1
  by_cases hd : Module.finrank ℝ L = 1
  · exact Or.inr (library_one_dimensional_adjoint_spaces_monomial G L hd hH ht hn)
  · have hd2 : 2 ≤ Module.finrank ℝ L := by omega
    exact Or.inl (FullLocalNormalizerProduct.library_high_dimensional_adjoint_spaces_product
      G L hd2 hH ht hn)

end
end AdditiveDichotomyRebuild.TwoReplicaStrictBranch
