import AdditiveDichotomyRebuild.BosonicAnnihilatorIdentity
import AdditiveDichotomyRebuild.PolynomialAnnihilationBridge
import Mathlib.Algebra.Algebra.Equiv

/-!
# Polynomial annihilation in matrix and tensor coordinates

The entrywise equivalence of symmetric sectors intertwines the matrix
annihilators with their tensor counterparts. Conjugating the polynomial
operators by this equivalence identifies their kernels and transfers
the native commutant equations to the tensor coordinates.
-/
namespace AdditiveDichotomyRebuild.NativePolynomialKernelAdapter
open GateSemantics ProjectiveTower ReplicaTensorEquations SymmetricCommutantContractions
open scoped BigOperators
noncomputable section

/-- The two Hilbert sectors are the same permutation-fixed subspace
of the Euclidean space of ordered words. -/
def hilbertSectorEquiv (n t : ℕ) :
    BosonicAnnihilatorIdentity.symmetricHilbert n t ≃ₗ[ℂ]
      PolynomialAnnihilationBridge.symmetricSector (α := Bits t × Bits t) n where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl
  map_smul' c x := rfl

/-- The matrix-unit coefficient map under the entrywise equivalence. -/
def matrixSectorEquiv (n t : ℕ) : symmetricMatrices n t ≃ₗ[ℂ]
    PolynomialAnnihilationBridge.symmetricSector (α := Bits t × Bits t) n :=
  (BosonicAnnihilatorIdentity.hilbertMatrixEquiv n t).symm.trans (hilbertSectorEquiv n t)

theorem matrixSectorEquiv_coordinate (n t : ℕ) (x : symmetricMatrices n t)
    (w : Fin n → Bits t × Bits t) :
    (matrixSectorEquiv n t x).val w = x.val (fun i => (w i).1) (fun i => (w i).2) := rfl

/-- This is an equality of actual square-root-normalized coordinate operators. -/
theorem matrixSectorEquiv_annihilate (n t : ℕ) (j : Bits t × Bits t)
    (x : symmetricMatrices (n + 1) t) :
    matrixSectorEquiv n t (BosonicAnnihilatorIdentity.coordinateAnnihilator n t j x) =
      PolynomialAnnihilationBridge.symmetricAnnihilator n j (matrixSectorEquiv (n + 1) t x) := by
  apply Subtype.ext
  ext w
  simp only [matrixSectorEquiv_coordinate, BosonicAnnihilatorIdentity.coordinateAnnihilator_apply]
  change _ * x.val (Fin.snoc (fun i => (w i).1) j.1)
      (Fin.snoc (fun i => (w i).2) j.2) =
    _ * x.val (fun i => (Fin.snoc (α := fun _ => Bits t × Bits t) w j i).1) (fun i => (Fin.snoc (α := fun _ => Bits t × Bits t) w j i).2)
  have hfst : Fin.snoc (α := fun _ => Bits t) (fun i => (w i).1) j.1 =
      (fun i => (Fin.snoc (α := fun _ => Bits t × Bits t) w j i).1) := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
  have hsnd : Fin.snoc (α := fun _ => Bits t) (fun i => (w i).2) j.2 =
      (fun i => (Fin.snoc (α := fun _ => Bits t × Bits t) w j i).2) := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
  rw [hfst, hsnd]

def sectorProductEquiv (t : ℕ) : BosonicAnnihilatorIdentity.SectorProduct t ≃ₗ[ℂ]
    PolynomialAnnihilationBridge.SectorProduct (Bits t × Bits t) where
  toFun x n := matrixSectorEquiv n t (x n)
  invFun x n := (matrixSectorEquiv n t).symm (x n)
  left_inv x := by funext n; exact (matrixSectorEquiv n t).left_inv _
  right_inv x := by funext n; exact (matrixSectorEquiv n t).right_inv _
  map_add' x y := by funext n; exact (matrixSectorEquiv n t).map_add _ _
  map_smul' c x := by funext n; exact (matrixSectorEquiv n t).map_smul c _

theorem sectorProductEquiv_annihilate (t : ℕ) (j : Bits t × Bits t)
    (x : BosonicAnnihilatorIdentity.SectorProduct t) :
    sectorProductEquiv t (BosonicAnnihilatorIdentity.annihilator t j x) =
      PolynomialAnnihilationBridge.annihilator j (sectorProductEquiv t x) := by
  funext n
  exact matrixSectorEquiv_annihilate n t j (x (n + 1))

theorem conjugate_annihilator (t : ℕ) (j : Bits t × Bits t) :
    (sectorProductEquiv t).conjAlgEquiv ℂ (BosonicAnnihilatorIdentity.annihilator t j) =
      PolynomialAnnihilationBridge.annihilator j := by
  apply LinearMap.ext
  intro x
  change sectorProductEquiv t (BosonicAnnihilatorIdentity.annihilator t j
    ((sectorProductEquiv t).symm x)) = _
  rw [sectorProductEquiv_annihilate, LinearEquiv.apply_symm_apply]

/-- Algebra-homomorphism extensionality transfers every polynomial, not only
individual coordinates or a chosen monomial presentation. -/
theorem conjugate_polynomialOperator (t : ℕ) :
    ((sectorProductEquiv t).conjAlgEquiv ℂ).toAlgHom.comp
      (BosonicAnnihilatorIdentity.polynomialOperator t) =
        PolynomialAnnihilationBridge.polynomialOperator := by
  apply MvPolynomial.algHom_ext
  intro j
  change (sectorProductEquiv t).conjAlgEquiv ℂ
    (BosonicAnnihilatorIdentity.polynomialOperator t (MvPolynomial.X j)) =
      PolynomialAnnihilationBridge.polynomialOperator (MvPolynomial.X j)
  rw [BosonicAnnihilatorIdentity.polynomialOperator_X,
    PolynomialAnnihilationBridge.polynomialOperator_X]
  exact conjugate_annihilator t j

theorem sectorProductEquiv_polynomial (t : ℕ) (f : EntryPolynomial t)
    (x : BosonicAnnihilatorIdentity.SectorProduct t) :
    sectorProductEquiv t (BosonicAnnihilatorIdentity.polynomialOperator t f x) =
      PolynomialAnnihilationBridge.polynomialOperator f (sectorProductEquiv t x) := by
  have h := DFunLike.congr_fun (conjugate_polynomialOperator t) f
  have hx := LinearMap.congr_fun h (sectorProductEquiv t x)
  simpa [AlgHom.comp_apply, LinearEquiv.conjAlgEquiv_apply] using hx

theorem sectorProductEquiv_embedding (n t : ℕ) (x : symmetricMatrices n t) :
    sectorProductEquiv t (BosonicAnnihilatorIdentity.sectorEmbedding n t x) =
      PolynomialAnnihilationBridge.sectorEmbedding n (matrixSectorEquiv n t x) := by
  funext k
  by_cases hk : k = n
  · subst k
    simp [sectorProductEquiv, BosonicAnnihilatorIdentity.sectorEmbedding,
      PolynomialAnnihilationBridge.sectorEmbedding]
  · simp [sectorProductEquiv, BosonicAnnihilatorIdentity.sectorEmbedding,
      PolynomialAnnihilationBridge.sectorEmbedding, hk]

theorem polynomial_kernel_iff (n t : ℕ) (f : EntryPolynomial t)
    (x : symmetricMatrices n t) :
    BosonicAnnihilatorIdentity.polynomialOperator t f
      (BosonicAnnihilatorIdentity.sectorEmbedding n t x) = 0 ↔
    PolynomialAnnihilationBridge.polynomialOperator f
      (PolynomialAnnihilationBridge.sectorEmbedding n (matrixSectorEquiv n t x)) = 0 := by
  have h := sectorProductEquiv_polynomial t f
    (BosonicAnnihilatorIdentity.sectorEmbedding n t x)
  rw [sectorProductEquiv_embedding] at h
  rw [← h]
  exact (sectorProductEquiv t).map_eq_zero_iff.symm

/-- A symmetric matrix commuting with the replicated width group
lies in the kernel of every native polynomial operator in tensor coordinates. -/
theorem native_commutant_generic_kernels (G : GateLibrary) (n t : ℕ)
    (x : symmetricMatrices n t)
    (hx : CommutesWithReplicatedWidthGroup G n t x.val) :
    ∀ e : EquationIndex G t,
      PolynomialAnnihilationBridge.polynomialOperator (tensorEquationPolynomial G t e)
        (PolynomialAnnihilationBridge.sectorEmbedding n (matrixSectorEquiv n t x)) = 0 := by
  intro e
  apply (polynomial_kernel_iff n t _ x).mp
  apply (BosonicAnnihilatorIdentity.native_polynomial_zero_iff_restriction G n t e x).mpr
  exact (BosonicAnnihilatorIdentity.native_annihilation_iff_commutant G n t x).mpr hx e

end
end AdditiveDichotomyRebuild.NativePolynomialKernelAdapter
