import AdditiveDichotomyRebuild.SymmetricCommutantContractions
import AdditiveDichotomyRebuild.PolynomialAnnihilationBridge

/-!
# Native commutants in the actual polynomial annihilation kernel

Direct matrix-entry bridge to the checked generic bosons. No operator or
kernel identification is assumed. The source polynomials retain their
original definitions in ReplicaTensorEquations.
-/
namespace AdditiveDichotomyRebuild.NativePolynomialCommutantBridge
open GateSemantics ProjectiveTower ReplicaTensorEquations
open SymmetricCommutantContractions TensorMonomialReflection TensorFrameReflection
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The literal entrywise symmetric-sector equivalence. -/
def matrixSectorEquiv (n t : ℕ) : symmetricMatrices n t ≃ₗ[ℂ]
    symmetricSector (α := Bits t × Bits t) n where
  toFun X := ⟨WithLp.toLp 2 ((coefficientMatrixEquiv n t).symm X.val), by
    intro σ w
    exact X.property σ (fun i => (w i).1) (fun i => (w i).2)⟩
  invFun X := ⟨coefficientMatrixEquiv n t X.val.ofLp, by
    intro σ y x
    exact X.property σ (fun i => (y i, x i))⟩
  left_inv X := by apply Subtype.ext; rfl
  right_inv X := by apply Subtype.ext; rfl
  map_add' X Y := by apply Subtype.ext; rfl
  map_smul' c X := by apply Subtype.ext; rfl

@[simp] theorem matrixSectorEquiv_coordinate (n t : ℕ) (X : symmetricMatrices n t)
    (w : Fin n → Bits t × Bits t) :
    (matrixSectorEquiv n t X).val w = X.val (fun i => (w i).1) (fun i => (w i).2) := rfl

/-- Pairing all output and input site coordinates is a genuine equivalence. -/
def wordMatrixEquiv (n t : ℕ) :
    (Fin n → Bits t × Bits t) ≃ SiteBits n t × SiteBits n t where
  toFun w := (fun i => (w i).1, fun i => (w i).2)
  invFun w := fun i => (w.1 i, w.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The full Hilbert coordinate map is an isometry for Hilbert–Schmidt
coordinates, not for the matrix function-space supremum norm. -/
def hilbertCoordinateIsometry (n t : ℕ) :
    EuclideanSpace ℂ (SiteBits n t × SiteBits n t) ≃ₗᵢ[ℂ]
      TensorHilbert n (Bits t × Bits t) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (wordMatrixEquiv n t).symm

@[simp] theorem hilbertCoordinateIsometry_apply (n t : ℕ)
    (X : EuclideanSpace ℂ (SiteBits n t × SiteBits n t))
    (w : Fin n → Bits t × Bits t) :
    hilbertCoordinateIsometry n t X w = X ((wordMatrixEquiv n t) w) := rfl

theorem matrixSectorEquiv_hilbert_coordinate (n t : ℕ) (X : symmetricMatrices n t) :
    (matrixSectorEquiv n t X).val = hilbertCoordinateIsometry n t
      (WithLp.toLp 2 (fun q : SiteBits n t × SiteBits n t => X.val q.1 q.2)) := rfl

theorem matrixSectorEquiv_norm_sq (n t : ℕ) (X : symmetricMatrices n t) :
    ‖(matrixSectorEquiv n t X).val‖ ^ 2 = ∑ y, ∑ x, ‖X.val y x‖ ^ 2 := by
  rw [matrixSectorEquiv_hilbert_coordinate, LinearIsometryEquiv.norm_map,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

/-- Matrix Hilbert coordinates whose associated actual matrix is symmetric. -/
def symmetricMatrixHilbert (n t : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (SiteBits n t × SiteBits n t)) :=
  (symmetricSector (α := Bits t × Bits t) n).comap
    (hilbertCoordinateIsometry n t).toLinearEquiv.toLinearMap

theorem symmetricMatrixHilbert_iff (n t : ℕ)
    (X : EuclideanSpace ℂ (SiteBits n t × SiteBits n t)) :
    X ∈ symmetricMatrixHilbert n t ↔ SymmetricMatrix (fun y x => X (y, x)) := by
  constructor
  · intro h σ y x
    exact h σ (fun i => (y i, x i))
  · intro h σ w
    exact h σ (fun i => (w i).1) (fun i => (w i).2)

/-- The actual permutation-fixed Hilbert sectors are isometrically identified. -/
def symmetricHilbertSectorIsometry (n t : ℕ) :
    symmetricMatrixHilbert n t ≃ₗᵢ[ℂ] symmetricSector (α := Bits t × Bits t) n where
  toFun X := ⟨hilbertCoordinateIsometry n t X.val, X.property⟩
  invFun X := ⟨(hilbertCoordinateIsometry n t).symm X.val, by
    change hilbertCoordinateIsometry n t ((hilbertCoordinateIsometry n t).symm X.val) ∈
      symmetricSector (α := Bits t × Bits t) n
    simpa using X.property⟩
  left_inv X := by apply Subtype.ext; exact (hilbertCoordinateIsometry n t).symm_apply_apply X.val
  right_inv X := by apply Subtype.ext; exact (hilbertCoordinateIsometry n t).apply_symm_apply X.val
  map_add' X Y := by apply Subtype.ext; exact (hilbertCoordinateIsometry n t).map_add _ _
  map_smul' c X := by apply Subtype.ext; exact (hilbertCoordinateIsometry n t).map_smul c X.val
  norm_map' X := (hilbertCoordinateIsometry n t).norm_map X.val

/-- The actual original entry monomial is precisely a generic bosonic word. -/
theorem homogeneousEntryPolynomial_eq_word (r t : ℕ) (u v : SiteBits r t) :
    homogeneousEntryPolynomial r u v = wordPolynomial r (fun i => (u i, v i)) := rfl

theorem polynomial_entry_component (k r t : ℕ) (u v : SiteBits r t)
    (X : SectorProduct (Bits t × Bits t)) (w : Fin k → Bits t × Bits t) :
    (polynomialOperator (homogeneousEntryPolynomial r u v) X k).val w =
      wordNormalization k r * (X (k + r)).val (Fin.append w (fun i => (u i, v i))) := by
  rw [homogeneousEntryPolynomial_eq_word, polynomialOperator_word, annihilateWord_coeff]

/-- Literal finite coefficient contraction for the original native polynomial. -/
theorem native_polynomial_component (G : GateLibrary) (t k : ℕ)
    (e : EquationIndex G t) (X : SectorProduct (Bits t × Bits t))
    (w : Fin k → Bits t × Bits t) :
    (polynomialOperator (tensorEquationPolynomial G t e) X k).val w =
      wordNormalization k (G.arity e.1) *
        ((∑ z : SiteBits (G.arity e.1) t,
          replicated t (G.matrix e.1) e.2.1 z *
            (X (k + G.arity e.1)).val (Fin.append w (fun i => (z i, e.2.2 i)))) -
        (∑ z : SiteBits (G.arity e.1) t,
          (X (k + G.arity e.1)).val (Fin.append w (fun i => (e.2.1 i, z i))) *
            replicated t (G.matrix e.1) z e.2.2)) := by
  classical
  simp only [tensorEquationPolynomial, map_sub, map_sum, map_mul,
    polynomialOperator_C, LinearMap.sub_apply, LinearMap.sum_apply,
    Pi.sub_apply, Finset.sum_apply, Submodule.coe_sum, Submodule.coe_sub, Submodule.coe_smul,
    WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul, Module.End.mul_apply,
    LinearMap.smul_apply, Module.End.one_apply, polynomial_entry_component,
    map_smul, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro z hz <;> ring

theorem native_polynomial_sector_support (G : GateLibrary) (n t k : ℕ)
    (e : EquationIndex G t) (X : symmetricSector (α := Bits t × Bits t) n)
    (h : k + G.arity e.1 ≠ n) :
    polynomialOperator (tensorEquationPolynomial G t e) (sectorEmbedding n X) k = 0 := by
  apply Subtype.ext
  ext w
  rw [native_polynomial_component]
  simp [sectorEmbedding, h]

/-- Excessive degree vanishing follows from actual substitution. -/
theorem native_polynomial_above_width (G : GateLibrary) (n t : ℕ)
    (e : EquationIndex G t) (h : n < G.arity e.1)
    (X : symmetricSector (α := Bits t × Bits t) n) :
    polynomialOperator (tensorEquationPolynomial G t e) (sectorEmbedding n X) = 0 := by
  funext k
  exact native_polynomial_sector_support G n t k e X (by omega)

def finalPlacement (k r : ℕ) : Placement r (k + r) where
  toFun := Fin.natAdd k
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change k + i.val = k + j.val at hv
    omega

/-- The first k positions are precisely the complement of that placement. -/
def frontOffEquiv (k r : ℕ) : Fin k ≃ OffSite (finalPlacement k r) where
  toFun i := ⟨Fin.castAdd r i, by
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    change k + j.val = i.val at hv
    have hi := i.isLt
    omega⟩
  invFun w := ⟨w.val.val, by
    by_contra h
    have hw := w.val.isLt
    have hk : k ≤ w.val.val := by omega
    have hj : w.val.val - k < r := by omega
    apply w.property
    refine ⟨⟨w.val.val - k, hj⟩, ?_⟩
    apply Fin.ext
    change k + (w.val.val - k) = w.val.val
    omega⟩
  left_inv i := by apply Fin.ext; rfl
  right_inv w := by apply Subtype.ext; apply Fin.ext; rfl

def frontWordsEquiv (k r t : ℕ) :
    ComplementWords (t := t) (finalPlacement k r) ≃ SiteBits k t where
  toFun c i := c (frontOffEquiv k r i)
  invFun c w := c ((frontOffEquiv k r).symm w)
  left_inv c := by funext w; simp
  right_inv c := by funext i; simp

theorem siteFill_finalPlacement (k r t : ℕ) (u : SiteBits r t)
    (c : ComplementWords (t := t) (finalPlacement k r)) :
    siteFill (finalPlacement k r) u c = Fin.append (frontWordsEquiv k r t c) u := by
  funext w
  refine Fin.addCases (fun i => ?_) (fun j => ?_) w
  · change siteFill (finalPlacement k r) u c (frontOffEquiv k r i).val = _
    rw [siteFill_off]
    simp [frontWordsEquiv]
  · change siteFill (finalPlacement k r) u c (finalPlacement k r j) = _
    rw [siteFill_port]
    simp

/-- A canonical actual contraction on the final ordered native ports. The
remaining sites are identified using their literal initial order. -/
def finalNativeContraction (G : GateLibrary) (k t : ℕ) (e : EquationIndex G t) :
    SiteMatrix (k + G.arity e.1) t →ₗ[ℂ] SiteMatrix k t :=
  (matrixReindexLinearEquiv (frontWordsEquiv k (G.arity e.1) t).symm).toLinearMap.comp
    (coordinateContraction (finalPlacement k (G.arity e.1))
      (replicated t (G.matrix e.1)) e.2.1 e.2.2)

theorem finalNativeContraction_apply (G : GateLibrary) (k t : ℕ)
    (e : EquationIndex G t) (X : SiteMatrix (k + G.arity e.1) t)
    (y x : SiteBits k t) :
    finalNativeContraction G k t e X y x =
      (∑ z : SiteBits (G.arity e.1) t,
        replicated t (G.matrix e.1) e.2.1 z * X (Fin.append y z) (Fin.append x e.2.2)) -
      (∑ z : SiteBits (G.arity e.1) t,
        X (Fin.append y e.2.1) (Fin.append x z) * replicated t (G.matrix e.1) z e.2.2) := by
  change tracePair (entryProbe e.2.2 e.2.1 * replicated t (G.matrix e.1) -
      replicated t (G.matrix e.1) * entryProbe e.2.2 e.2.1)
    (localBlock (finalPlacement k (G.arity e.1)) X
      ((frontWordsEquiv k (G.arity e.1) t).symm y)
      ((frontWordsEquiv k (G.arity e.1) t).symm x)) = _
  rw [tracePair_commutator, tracePair_entryProbe]
  simp [Matrix.mul_apply, localBlock, siteFill_finalPlacement]



theorem append_fst {k r t : ℕ} (w : Fin k → Bits t × Bits t)
    (v : Fin r → Bits t × Bits t) :
    (fun i => (Fin.append w v i).1) = Fin.append (fun i => (w i).1) (fun i => (v i).1) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem append_snd {k r t : ℕ} (w : Fin k → Bits t × Bits t)
    (v : Fin r → Bits t × Bits t) :
    (fun i => (Fin.append w v i).2) = Fin.append (fun i => (w i).2) (fun i => (v i).2) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- The actual polynomial operator is the normalized actual commutator
contraction, on every symmetric input and every output coefficient. -/
theorem native_substitution_eq_normalized_contraction (G : GateLibrary) (k t : ℕ)
    (e : EquationIndex G t) (X : symmetricMatrices (k + G.arity e.1) t)
    (w : Fin k → Bits t × Bits t) :
    (polynomialOperator (tensorEquationPolynomial G t e)
      (sectorEmbedding (k + G.arity e.1) (matrixSectorEquiv _ t X)) k).val w =
      wordNormalization k (G.arity e.1) *
        finalNativeContraction G k t e X.val (fun i => (w i).1) (fun i => (w i).2) := by
  rw [native_polynomial_component, sectorEmbedding_same, finalNativeContraction_apply]
  simp only [matrixSectorEquiv_coordinate, append_fst, append_snd]

/-- Native replicated group membership directly supplies the contraction
vanishing, without replacing it by any assumed kernel bridge. -/
theorem commutant_finalContraction_zero (G : GateLibrary) (k t : ℕ)
    (e : EquationIndex G t) (X : SiteMatrix (k + G.arity e.1) t)
    (hX : CommutesWithReplicatedWidthGroup G (k + G.arity e.1) t X) :
    finalNativeContraction G k t e X = 0 := by
  have hc := (commutesWithReplicatedWidthGroup_iff_generators G _ t X).mp hX
  have hp := hc.1 (⟨e.1, finalPlacement k (G.arity e.1)⟩ : GateApplication G _)
  change replicated t (place (finalPlacement k (G.arity e.1)) (G.matrix e.1)) * X =
    X * replicated t (place (finalPlacement k (G.arity e.1)) (G.matrix e.1)) at hp
  rw [replicated_place] at hp
  have hz := (coordinateContractions_zero_iff (finalPlacement k (G.arity e.1)) _ X).mpr
    hp e.2.1 e.2.2
  simp [finalNativeContraction, hz]

/-- The exact original-polynomial hypothesis consumed by coherent localization,
now derived from the literal native replicated commutant at arbitrary width. -/
theorem native_commutant_generic_kernels (G : GateLibrary) (n t : ℕ)
    (X : symmetricMatrices n t)
    (hX : CommutesWithReplicatedWidthGroup G n t X.val) :
    ∀ e : EquationIndex G t,
      polynomialOperator (tensorEquationPolynomial G t e)
        (sectorEmbedding n (matrixSectorEquiv n t X)) = 0 := by
  intro e
  funext k
  by_cases hk : k + G.arity e.1 = n
  · subst n
    apply Subtype.ext
    ext w
    rw [native_substitution_eq_normalized_contraction,
      commutant_finalContraction_zero G k t e X.val hX]
    simp
  · exact native_polynomial_sector_support G n t k e _ hk


/-- Symmetry is obtained from the actual physical permutations in Γ_n. -/
def commutantSector (G : GateLibrary) (n t : ℕ) (X : SiteMatrix n t)
    (hX : CommutesWithReplicatedWidthGroup G n t X) :
    symmetricSector (α := Bits t × Bits t) n :=
  matrixSectorEquiv n t ⟨X, ((symmetric_nativeContractions_iff_commutant G n t X).mpr hX).1⟩

@[simp] theorem commutantSector_coordinate (G : GateLibrary) (n t : ℕ)
    (X : SiteMatrix n t) (hX : CommutesWithReplicatedWidthGroup G n t X)
    (w : Fin n → Bits t × Bits t) :
    (commutantSector G n t X hX).val w = X (fun i => (w i).1) (fun i => (w i).2) := rfl

theorem commutantSector_norm_sq (G : GateLibrary) (n t : ℕ)
    (X : SiteMatrix n t) (hX : CommutesWithReplicatedWidthGroup G n t X) :
    ‖(commutantSector G n t X hX).val‖ ^ 2 = ∑ y, ∑ x, ‖X y x‖ ^ 2 :=
  matrixSectorEquiv_norm_sq n t _

theorem commutantSector_kernels (G : GateLibrary) (n t : ℕ)
    (X : SiteMatrix n t) (hX : CommutesWithReplicatedWidthGroup G n t X)
    (e : EquationIndex G t) :
    polynomialOperator (tensorEquationPolynomial G t e)
      (sectorEmbedding n (commutantSector G n t X hX)) = 0 :=
  native_commutant_generic_kernels G n t _ hX e

/-- Linear inclusion of the actual replicated commutant into its concrete
permutation-symmetric Hilbert coordinates. -/
def commutantSectorEmbedding (G : GateLibrary) (n t : ℕ) :
    actualWidthCommutant G n t →ₗ[ℂ] symmetricSector (α := Bits t × Bits t) n where
  toFun X := commutantSector G n t X.val X.property
  map_add' X Y := by apply Subtype.ext; rfl
  map_smul' c X := by apply Subtype.ext; rfl

@[simp] theorem commutantSectorEmbedding_coordinate (G : GateLibrary) (n t : ℕ)
    (X : actualWidthCommutant G n t) (w : Fin n → Bits t × Bits t) :
    (commutantSectorEmbedding G n t X).val w =
      X.val (fun i => (w i).1) (fun i => (w i).2) := rfl

theorem commutantSectorEmbedding_injective (G : GateLibrary) (n t : ℕ) :
    Function.Injective (commutantSectorEmbedding G n t) := by
  intro X Y h
  apply Subtype.ext
  ext y x
  exact congrArg (fun Z : symmetricSector (α := Bits t × Bits t) n =>
    Z.val (fun i => (y i, x i))) h

/-- Each literal native equation has exactly its gate's homogeneous degree. -/
theorem homogeneousEntryPolynomial_isHomogeneous (n t : ℕ) (y x : SiteBits n t) :
    (homogeneousEntryPolynomial n y x).IsHomogeneous n := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin n => (MvPolynomial.X (y i, x i) : EntryPolynomial t))
    (fun _ => 1) (fun i hi => MvPolynomial.isHomogeneous_X ℂ (y i, x i))
  simpa [homogeneousEntryPolynomial] using h

theorem tensorEquationPolynomial_isHomogeneous (G : GateLibrary) (t : ℕ)
    (e : EquationIndex G t) : (tensorEquationPolynomial G t e).IsHomogeneous (G.arity e.1) := by
  unfold tensorEquationPolynomial
  apply MvPolynomial.IsHomogeneous.sub
  · apply MvPolynomial.IsHomogeneous.sum
    intro z hz
    exact (homogeneousEntryPolynomial_isHomogeneous (G.arity e.1) t z e.2.2).C_mul _
  · apply MvPolynomial.IsHomogeneous.sum
    intro z hz
    simpa only [mul_comm] using
      (homogeneousEntryPolynomial_isHomogeneous (G.arity e.1) t e.2.1 z).C_mul
        (replicated t (G.matrix e.1) z e.2.2)

end
end AdditiveDichotomyRebuild.NativePolynomialCommutantBridge
