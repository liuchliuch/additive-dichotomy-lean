import AdditiveDichotomyRebuild.SymmetricCommutantContractions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Coordinate annihilation operators and the commutant at each width

The symmetric Hilbert space is the permutation-fixed subspace of the
Euclidean space of ordered matrix-unit tensor coefficients. A coordinate
annihilator evaluates one tensor index and multiplies by the square root
of the degree. Symmetry makes these operators commute, so substitution
defines the algebra homomorphism `polynomialOperator` on `MvPolynomial`.

For the native polynomials, substitution agrees with normalized
coefficient contraction. The common kernel of the resulting annihilators
maps onto the width commutant under the identification with matrices.
-/

namespace AdditiveDichotomyRebuild.BosonicAnnihilatorIdentity

open GateSemantics ProjectiveTower ReplicaTensorEquations
open SymmetricCommutantContractions
open TensorMonomialReflection TensorFrameReflection
open scoped BigOperators IsMulCommutative

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ## Explicit finite Hilbert realization -/

abbrev TensorHilbert (n t : ℕ) :=
  EuclideanSpace ℂ (Fin n → Bits t × Bits t)

/-- The inherited Euclidean inner product, not the sup norm on a function
space and not the bilinear trace pairing used to encode the equations. -/
theorem tensorHilbert_inner (n t : ℕ) (X Y : TensorHilbert n t) :
    inner ℂ X Y = ∑ q, star (X.ofLp q) * Y.ofLp q := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro q hq
  exact mul_comm _ _

/-- The one-site matrix space carries precisely the Hilbert–Schmidt inner
product in its matrix-unit coordinates. -/
def localHilbertSchmidt (t : ℕ) (A : LocalMatrix t) :
    EuclideanSpace ℂ (Bits t × Bits t) :=
  WithLp.toLp 2 (fun q => A q.1 q.2)

theorem localHilbertSchmidt_inner (t : ℕ) (A B : LocalMatrix t) :
    inner ℂ (localHilbertSchmidt t A) (localHilbertSchmidt t B) =
      ∑ y : Bits t, ∑ x : Bits t, star (A y x) * B y x := by
  simp [localHilbertSchmidt, EuclideanSpace.inner_toLp_toLp, dotProduct,
    Fintype.sum_prod_type, mul_comm]

/-- Matrix-unit tensor coefficients are an orthonormal basis of the ambient
finite Hilbert space. At degree one this is the Hilbert–Schmidt basis. -/
theorem tensorHilbert_matrixUnits_orthonormal (n t : ℕ) :
    Orthonormal ℂ (fun q : Fin n → Bits t × Bits t =>
      (EuclideanSpace.single q 1 : TensorHilbert n t)) :=
  EuclideanSpace.orthonormal_single

/-- This concrete fixed subspace IS the symmetric-power realization used
here. Its norm and inner product are inherited from `TensorHilbert`. -/
def symmetricHilbert (n t : ℕ) : Submodule ℂ (TensorHilbert n t) where
  carrier := {X | SymmetricCoefficients X.ofLp}
  zero_mem' := by intro σ q; rfl
  add_mem' := by
    intro X Y hX hY σ q
    change X.ofLp _ + Y.ofLp _ = X.ofLp _ + Y.ofLp _
    rw [hX σ, hY σ]
  smul_mem' := by
    intro z X hX σ q
    change z * X.ofLp _ = z * X.ofLp _
    rw [hX σ]

/-- Entrywise identification with the actual permutation-symmetric matrices;
there is no dimension-count or unspecified equivalence in this definition. -/
def hilbertMatrixEquiv (n t : ℕ) :
    symmetricHilbert n t ≃ₗ[ℂ] symmetricMatrices n t where
  toFun X := ⟨coefficientMatrixEquiv n t X.val.ofLp,
    (symmetricCoefficients_iff n t X.val.ofLp).mp X.property⟩
  invFun X := ⟨WithLp.toLp 2 ((coefficientMatrixEquiv n t).symm X.val),
    (symmetricCoefficients_iff n t _).mpr (by
      change SymmetricMatrix (coefficientMatrixEquiv n t ((coefficientMatrixEquiv n t).symm X.val))
      rw [LinearEquiv.apply_symm_apply]
      exact X.property)⟩
  left_inv X := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    exact (coefficientMatrixEquiv n t).left_inv X.val.ofLp
  right_inv X := by
    apply Subtype.ext
    exact (coefficientMatrixEquiv n t).right_inv X.val
  map_add' X Y := by apply Subtype.ext; rfl
  map_smul' z X := by apply Subtype.ext; rfl

@[simp] theorem hilbertMatrixEquiv_apply (n t : ℕ)
    (X : symmetricHilbert n t) (y x : SiteBits n t) :
    (hilbertMatrixEquiv n t X).val y x =
      X.val.ofLp (fun i => (y i, x i)) := rfl

/-! ## Single-coordinate annihilation, with its actual degree factor -/

/-- Extend a permutation by fixing the last coordinate. -/
def fixLast {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (σ.symm i).castSucc)
  left_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem snoc_fixLast {α : Type*} {n : ℕ} (q : Fin n → α) (j : α)
    (σ : Equiv.Perm (Fin n)) :
    (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => α) q j (fixLast σ i)) =
      Fin.snoc (α := fun _ => α) (fun i => q (σ i)) j := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [fixLast]

/-- The last two positions are interchanged, all preceding positions fixed. -/
def swapLastTwoFn (n : ℕ) : Fin (n + 2) → Fin (n + 2) :=
  Fin.lastCases (Fin.last n).castSucc
    (Fin.lastCases (Fin.last (n + 1)) (fun i => i.castSucc.castSucc))

theorem swapLastTwoFn_involutive (n : ℕ) :
    Function.Involutive (swapLastTwoFn n) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [swapLastTwoFn]
  · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [swapLastTwoFn]

def swapLastTwo (n : ℕ) : Equiv.Perm (Fin (n + 2)) where
  toFun := swapLastTwoFn n
  invFun := swapLastTwoFn n
  left_inv := swapLastTwoFn_involutive n
  right_inv := swapLastTwoFn_involutive n

theorem snoc_swapLastTwo {α : Type*} {n : ℕ} (q : Fin n → α) (j k : α) :
    (fun i : Fin (n + 2) => Fin.snoc (α := fun _ => α) (Fin.snoc q j) k (swapLastTwo n i)) =
      Fin.snoc (α := fun _ => α) (Fin.snoc q k) j := by
  funext i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp [swapLastTwo, swapLastTwoFn]
  · refine Fin.lastCases ?_ (fun l => ?_) l <;>
      simp [swapLastTwo, swapLastTwoFn]

/-- Coordinate partial evaluation on the final tensor factor, multiplied
by √(n+1). Using the last factor instead of the first is harmless on the
symmetric subspace, and keeps all dependent degrees in a fixed convention. -/
def coordinateAnnihilator (n t : ℕ) (j : Bits t × Bits t) :
    symmetricMatrices (n + 1) t →ₗ[ℂ] symmetricMatrices n t where
  toFun X := ⟨fun y x => (Real.sqrt (n + 1 : ℝ) : ℂ) *
      X.val (Fin.snoc y j.1) (Fin.snoc x j.2), by
    intro σ y x
    have h := X.property (fixLast σ) (Fin.snoc y j.1) (Fin.snoc x j.2)
    rw [snoc_fixLast, snoc_fixLast] at h
    exact congrArg (fun z : ℂ => (Real.sqrt (n + 1 : ℝ) : ℂ) * z) h⟩
  map_add' X Y := by apply Subtype.ext; ext y x; exact mul_add _ _ _
  map_smul' z X := by
    apply Subtype.ext
    ext y x
    change _ * (z * _) = z * (_ * _)
    ring

@[simp] theorem coordinateAnnihilator_apply (n t : ℕ) (j : Bits t × Bits t)
    (X : symmetricMatrices (n + 1) t) (y x : SiteBits n t) :
    (coordinateAnnihilator n t j X).val y x =
      (Real.sqrt (n + 1 : ℝ) : ℂ) * X.val (Fin.snoc y j.1) (Fin.snoc x j.2) := rfl

/-- The same map between the concrete finite Hilbert symmetric powers. -/
def hilbertAnnihilator (n t : ℕ) (j : Bits t × Bits t) :
    symmetricHilbert (n + 1) t →ₗ[ℂ] symmetricHilbert n t :=
  (hilbertMatrixEquiv n t).symm.toLinearMap.comp
    ((coordinateAnnihilator n t j).comp (hilbertMatrixEquiv (n + 1) t).toLinearMap)

/-- This coordinate formula fixes the Hilbert normalization without an
occupation-basis convention or an external identification hypothesis. -/
theorem hilbertAnnihilator_coeff (n t : ℕ) (j : Bits t × Bits t)
    (X : symmetricHilbert (n + 1) t) (q : Fin n → Bits t × Bits t) :
    (hilbertAnnihilator n t j X).val.ofLp q =
      (Real.sqrt (n + 1 : ℝ) : ℂ) * X.val.ofLp (Fin.snoc q j) := by
  change _ * X.val.ofLp
    (fun i : Fin (n + 1) => (Fin.snoc (α := fun _ => Bits t) (fun k => (q k).1) j.1 i,
      Fin.snoc (α := fun _ => Bits t) (fun k => (q k).2) j.2 i)) = _
  apply congrArg (fun w => (Real.sqrt (n + 1 : ℝ) : ℂ) * X.val.ofLp w)
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i <;> simp

/-- The two possible orders of deleting coordinates agree on every symmetric
input, not merely on pure powers. -/
theorem coordinateAnnihilators_commute (n t : ℕ) (j k : Bits t × Bits t) :
    (coordinateAnnihilator n t j).comp (coordinateAnnihilator (n + 1) t k) =
      (coordinateAnnihilator n t k).comp (coordinateAnnihilator (n + 1) t j) := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  ext y x
  have h := X.property (swapLastTwo n)
    (Fin.snoc (Fin.snoc y j.1) k.1) (Fin.snoc (Fin.snoc x j.2) k.2)
  rw [snoc_swapLastTwo, snoc_swapLastTwo] at h
  change _ * (_ * X.val _ _) = _ * (_ * X.val _ _)
  rw [h]

/-! ## Genuine substitution into commuting operators -/

/-- An algebraic product of sectors, used only to put operators of different
degrees in one endomorphism ring. It is NOT a completed Hilbert Fock space.
All source operators below are subsequently restricted to finite sectors. -/
abbrev SectorProduct (t : ℕ) := ∀ n : ℕ, symmetricMatrices n t

def annihilator (t : ℕ) (j : Bits t × Bits t) : Module.End ℂ (SectorProduct t) where
  toFun X n := coordinateAnnihilator n t j (X (n + 1))
  map_add' X Y := by funext n; exact (coordinateAnnihilator n t j).map_add _ _
  map_smul' z X := by funext n; exact (coordinateAnnihilator n t j).map_smul z _

theorem annihilators_commute (t : ℕ) (j k : Bits t × Bits t) :
    Commute (annihilator t j) (annihilator t k) := by
  change annihilator t j * annihilator t k = annihilator t k * annihilator t j
  apply LinearMap.ext
  intro X
  funext n
  exact LinearMap.congr_fun (coordinateAnnihilators_commute n t j k) (X (n + 2))

def annihilatorAlgebra (t : ℕ) : Subalgebra ℂ (Module.End ℂ (SectorProduct t)) :=
  Algebra.adjoin ℂ (Set.range (annihilator t))

/-- Commutativity of the generated algebra is derived, not assumed for the
ambient (noncommutative) endomorphism ring. -/
instance annihilatorAlgebraCommRing (t : ℕ) : CommRing (annihilatorAlgebra t) := by
  letI : Ring (annihilatorAlgebra t) :=
    Subalgebra.toRing (R := ℂ) (A := Module.End ℂ (SectorProduct t)) (annihilatorAlgebra t)
  letI : IsMulCommutative (annihilatorAlgebra t) :=
    Algebra.isMulCommutative_adjoin ℂ (by
      rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _
      exact annihilators_commute t j k)
  infer_instance

def annihilatorGenerator (t : ℕ) (j : Bits t × Bits t) : annihilatorAlgebra t :=
  ⟨annihilator t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

/-- Literal multivariate polynomial substitution. Consequently this depends
on the polynomial itself, not on a selected sum-of-products presentation. -/
def polynomialOperator (t : ℕ) :
    EntryPolynomial t →ₐ[ℂ] Module.End ℂ (SectorProduct t) :=
  letI : Algebra ℂ (annihilatorAlgebra t) :=
    Subalgebra.algebra (annihilatorAlgebra t)
  (annihilatorAlgebra t).val.comp (MvPolynomial.aeval (R := ℂ) (annihilatorGenerator t))

@[simp] theorem polynomialOperator_X (t : ℕ) (j : Bits t × Bits t) :
    polynomialOperator t (MvPolynomial.X j) = annihilator t j := by
  simp [polynomialOperator, annihilatorGenerator]

@[simp] theorem polynomialOperator_C (t : ℕ) (z : ℂ) :
    polynomialOperator t (MvPolynomial.C z) = z • (1 : Module.End ℂ (SectorProduct t)) := by
  simp [polynomialOperator, Algebra.algebraMap_eq_smul_one]

/-! ## Iterated coordinate annihilation and the falling factorial -/

/-- The standard factor for removing r particles from degree k+r. -/
def normalization (k r : ℕ) : ℂ :=
  (Real.sqrt (((k + r).descFactorial r : ℕ) : ℝ) : ℂ)

@[simp] theorem normalization_zero (k : ℕ) : normalization k 0 = 1 := by
  simp [normalization]

theorem normalization_succ (k r : ℕ) :
    normalization k (r + 1) =
      normalization k r * (Real.sqrt (k + r + 1 : ℝ) : ℂ) := by
  unfold normalization
  rw [show k + (r + 1) = (k + r) + 1 by omega,
    Nat.succ_descFactorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  push_cast
  ring

theorem normalization_ne_zero (k r : ℕ) : normalization k r ≠ 0 := by
  have h : 0 < (k + r).descFactorial r := Nat.descFactorial_pos.mpr (by omega)
  have hr : 0 < Real.sqrt (((k + r).descFactorial r : ℕ) : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast h)
  unfold normalization
  exact_mod_cast ne_of_gt hr

/-- The product of r actual single-coordinate operators is the normalized
ordered partial evaluation on arbitrary symmetric tensors. -/
theorem polynomialOperator_word (t k r : ℕ) (u v : SiteBits r t)
    (X : SectorProduct t) (y x : SiteBits k t) :
    (polynomialOperator t (homogeneousEntryPolynomial r u v) X k).val y x =
      normalization k r * (X (k + r)).val (Fin.append y u) (Fin.append x v) := by
  induction r generalizing X with
  | zero =>
      have hu : u = Fin.elim0 := Subsingleton.elim _ _
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst u
      subst v
      simp [homogeneousEntryPolynomial, Fin.append_elim0]
  | succ r ih =>
      have hu : u = Fin.snoc (Fin.init u) (u (Fin.last r)) := (Fin.snoc_init_self u).symm
      have hv : v = Fin.snoc (Fin.init v) (v (Fin.last r)) := (Fin.snoc_init_self v).symm
      rw [hu, hv]
      have hp : homogeneousEntryPolynomial (r + 1)
          (Fin.snoc (Fin.init u) (u (Fin.last r)))
          (Fin.snoc (Fin.init v) (v (Fin.last r))) =
          homogeneousEntryPolynomial r (Fin.init u) (Fin.init v) *
            MvPolynomial.X (u (Fin.last r), v (Fin.last r)) := by
        simp [homogeneousEntryPolynomial, Fin.prod_univ_castSucc, Fin.init]
      rw [hp, map_mul, polynomialOperator_X]
      change (polynomialOperator t (homogeneousEntryPolynomial r (Fin.init u) (Fin.init v))
        (annihilator t (u (Fin.last r), v (Fin.last r)) X) k).val y x = _
      rw [ih]
      change normalization k r * ((coordinateAnnihilator (k + r) t
        (u (Fin.last r), v (Fin.last r)) (X (k + r + 1))).val
        (Fin.append y (Fin.init u)) (Fin.append x (Fin.init v))) = _
      simp only [coordinateAnnihilator_apply, Fin.append_snoc, normalization_succ]
      simp only [Nat.add_assoc, Nat.cast_add, Nat.cast_one]
      ring_nf
      congr 1

/-- A general fixed-degree finite coefficient contraction. This theorem is
presentation independent because its left side uses `polynomialOperator`.
It applies directly to each of the two literal native polynomial sums. -/
theorem polynomialOperator_homogeneous_sum {ι : Type*} [Fintype ι]
    (t k r : ℕ) (c : ι → ℂ) (u v : ι → SiteBits r t)
    (X : SectorProduct t) (y x : SiteBits k t) :
    (polynomialOperator t (∑ i, MvPolynomial.C (c i) *
      homogeneousEntryPolynomial r (u i) (v i)) X k).val y x =
      normalization k r * ∑ i, c i *
        (X (k + r)).val (Fin.append y (u i)) (Fin.append x (v i)) := by
  classical
  simp only [map_sum, map_mul, polynomialOperator_C, LinearMap.sum_apply,
    Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Submodule.coe_sum, Submodule.coe_smul, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.one_apply, polynomialOperator_word, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-! ## Finite-sector restriction and genuine excessive-degree vanishing -/

def sectorEmbedding (n t : ℕ) : symmetricMatrices n t →ₗ[ℂ] SectorProduct t where
  toFun X k := if h : k = n then h.symm ▸ X else 0
  map_add' X Y := by
    funext k
    by_cases h : k = n
    · subst k; simp
    · simp [h]
  map_smul' z X := by
    funext k
    by_cases h : k = n
    · subst k; simp
    · simp [h]

@[simp] theorem sectorEmbedding_same (n t : ℕ) (X : symmetricMatrices n t) :
    sectorEmbedding n t X n = X := by simp [sectorEmbedding]

@[simp] theorem sectorEmbedding_other (n t k : ℕ) (h : k ≠ n)
    (X : symmetricMatrices n t) : sectorEmbedding n t X k = 0 := by
  simp [sectorEmbedding, h]

/-- Every displayed fixed-degree coefficient sum really shifts sectors by
that degree. This also shows the finite restriction is not an arbitrary
projection of a mixed-degree operator. -/
theorem homogeneous_sum_sector_support {ι : Type*} [Fintype ι]
    (n t k r : ℕ) (c : ι → ℂ) (u v : ι → SiteBits r t)
    (X : symmetricMatrices n t) (h : k + r ≠ n) :
    polynomialOperator t (∑ i, MvPolynomial.C (c i) *
      homogeneousEntryPolynomial r (u i) (v i)) (sectorEmbedding n t X) k = 0 := by
  apply Subtype.ext
  ext y x
  rw [polynomialOperator_homogeneous_sum, sectorEmbedding_other n t _ h]
  simp

theorem homogeneous_sum_above_width {ι : Type*} [Fintype ι]
    (n t r : ℕ) (c : ι → ℂ) (u v : ι → SiteBits r t)
    (X : symmetricMatrices n t) (h : n < r) :
    polynomialOperator t (∑ i, MvPolynomial.C (c i) *
      homogeneousEntryPolynomial r (u i) (v i)) (sectorEmbedding n t X) = 0 := by
  funext k
  exact homogeneous_sum_sector_support n t k r c u v X (by omega)

def sectorProjection (n t : ℕ) : SectorProduct t →ₗ[ℂ] symmetricMatrices n t where
  toFun X := X n
  map_add' X Y := rfl
  map_smul' z X := rfl

/-- Restrict the actual polynomial operator to a finite input sector and
project to degree n-r. The later support theorem justifies this codomain. -/
def homogeneousAnnihilator (n t r : ℕ) (f : EntryPolynomial t) :
    symmetricMatrices n t →ₗ[ℂ] symmetricMatrices (n - r) t :=
  (sectorProjection (n - r) t).comp
    ((polynomialOperator t f).comp (sectorEmbedding n t))

def nativeAnnihilator (G : GateLibrary) (n t : ℕ) (e : EquationIndex G t) :
    symmetricMatrices n t →ₗ[ℂ] symmetricMatrices (n - G.arity e.1) t :=
  homogeneousAnnihilator n t (G.arity e.1) (tensorEquationPolynomial G t e)

/-- Expanded coefficient contraction of the ACTUAL native polynomial,
obtained from genuine polynomial substitution, without pure-power spanning. -/
theorem native_polynomial_component (G : GateLibrary) (t k : ℕ)
    (e : EquationIndex G t) (X : SectorProduct t) (y x : SiteBits k t) :
    (polynomialOperator t (tensorEquationPolynomial G t e) X k).val y x =
      normalization k (G.arity e.1) *
        ((∑ z : SiteBits (G.arity e.1) t,
          replicated t (G.matrix e.1) e.2.1 z *
            (X (k + G.arity e.1)).val (Fin.append y z) (Fin.append x e.2.2)) -
        (∑ z : SiteBits (G.arity e.1) t,
          (X (k + G.arity e.1)).val (Fin.append y e.2.1) (Fin.append x z) *
            replicated t (G.matrix e.1) z e.2.2)) := by
  classical
  simp only [tensorEquationPolynomial, map_sub, map_sum, map_mul,
    polynomialOperator_C, LinearMap.sub_apply, LinearMap.sum_apply,
    Pi.sub_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Submodule.coe_sum, Submodule.coe_sub, Submodule.coe_smul, Module.End.mul_apply,
    LinearMap.smul_apply, Module.End.one_apply, polynomialOperator_word,
    map_smul, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro z hz <;> ring

theorem native_polynomial_sector_support (G : GateLibrary) (n t k : ℕ)
    (e : EquationIndex G t) (X : symmetricMatrices n t)
    (h : k + G.arity e.1 ≠ n) :
    polynomialOperator t (tensorEquationPolynomial G t e) (sectorEmbedding n t X) k = 0 := by
  apply Subtype.ext
  ext y x
  rw [native_polynomial_component, sectorEmbedding_other n t _ h]
  simp

/-- Degree above the input width vanishes under the actual iterated
operators. Zero is a proved property, not a replacement definition. -/
theorem native_polynomial_above_width (G : GateLibrary) (n t : ℕ)
    (e : EquationIndex G t) (h : n < G.arity e.1) (X : symmetricMatrices n t) :
    polynomialOperator t (tensorEquationPolynomial G t e) (sectorEmbedding n t X) = 0 := by
  funext k
  exact native_polynomial_sector_support G n t k e X (by omega)

@[simp] theorem nativeAnnihilator_of_lt (G : GateLibrary) (n t : ℕ)
    (e : EquationIndex G t) (h : n < G.arity e.1) : nativeAnnihilator G n t e = 0 := by
  apply LinearMap.ext
  intro X
  exact congrFun (native_polynomial_above_width G n t e h X) (n - G.arity e.1)

theorem native_polynomial_zero_iff_restriction (G : GateLibrary) (n t : ℕ)
    (e : EquationIndex G t) (X : symmetricMatrices n t) :
    polynomialOperator t (tensorEquationPolynomial G t e) (sectorEmbedding n t X) = 0 ↔
      nativeAnnihilator G n t e X = 0 := by
  constructor
  · intro h
    exact congrFun h (n - G.arity e.1)
  · intro h
    funext k
    by_cases hk : k + G.arity e.1 = n
    · have he : k = n - G.arity e.1 := by omega
      subst k
      exact h
    · exact native_polynomial_sector_support G n t k e X hk

/-! ## Match the normalized operator to an actual placed trace contraction -/

/-- The r native ports occupy the final r positions, in their given order. -/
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

/-- The promised adapter: f(a) was constructed by substitution into genuine
commuting coordinate annihilators. Here it is PROVED to be the falling-
factorial square-root times the actual trace-pairing contraction. -/
theorem native_substitution_eq_normalized_contraction (G : GateLibrary) (k t : ℕ)
    (e : EquationIndex G t) (X : symmetricMatrices (k + G.arity e.1) t) :
    (polynomialOperator t (tensorEquationPolynomial G t e)
      (sectorEmbedding (k + G.arity e.1) t X) k).val =
      normalization k (G.arity e.1) • finalNativeContraction G k t e X.val := by
  ext y x
  change (polynomialOperator t (tensorEquationPolynomial G t e)
    (sectorEmbedding (k + G.arity e.1) t X) k).val y x =
    normalization k (G.arity e.1) * finalNativeContraction G k t e X.val y x
  rw [native_polynomial_component, sectorEmbedding_same, finalNativeContraction_apply]

theorem native_polynomial_add_zero_iff (G : GateLibrary) (k t : ℕ)
    (e : EquationIndex G t) (X : symmetricMatrices (k + G.arity e.1) t) :
    polynomialOperator t (tensorEquationPolynomial G t e)
      (sectorEmbedding (k + G.arity e.1) t X) = 0 ↔
        finalNativeContraction G k t e X.val = 0 := by
  constructor
  · intro h
    have hv := congrArg Subtype.val (congrFun h k)
    rw [native_substitution_eq_normalized_contraction] at hv
    exact (smul_eq_zero.mp hv).resolve_left (normalization_ne_zero k (G.arity e.1))
  · intro h
    funext m
    by_cases hm : m = k
    · subst m
      apply Subtype.ext
      rw [native_substitution_eq_normalized_contraction, h, smul_zero]
      rfl
    · exact native_polynomial_sector_support G (k + G.arity e.1) t m e X (by omega)

theorem nativeAnnihilator_add_zero_iff (G : GateLibrary) (k t : ℕ)
    (e : EquationIndex G t) (X : symmetricMatrices (k + G.arity e.1) t) :
    nativeAnnihilator G (k + G.arity e.1) t e X = 0 ↔
      finalNativeContraction G k t e X.val = 0 := by
  rw [← native_polynomial_zero_iff_restriction]
  exact native_polynomial_add_zero_iff G k t e X

theorem finalNativeContraction_zero_iff (G : GateLibrary) (k t : ℕ)
    (e : EquationIndex G t) (X : SiteMatrix (k + G.arity e.1) t) :
    finalNativeContraction G k t e X = 0 ↔
      coordinateContraction (finalPlacement k (G.arity e.1))
        (replicated t (G.matrix e.1)) e.2.1 e.2.2 X = 0 := by
  let E := matrixReindexLinearEquiv (frontWordsEquiv k (G.arity e.1) t).symm
  change E (coordinateContraction (finalPlacement k (G.arity e.1))
    (replicated t (G.matrix e.1)) e.2.1 e.2.2 X) = 0 ↔ _ = 0
  constructor
  · intro h
    exact E.injective (by simpa using h)
  · intro h
    rw [h, map_zero]

/-! ## Pure powers, including zero and singular one-site matrices -/

def symmetricPower (t n : ℕ) (A : LocalMatrix t) : symmetricMatrices n t :=
  ⟨homogeneous A n, by
    intro σ y x
    exact prod_equiv σ (fun i => A (y i) (x i))⟩

theorem finalNativeContraction_purePower (G : GateLibrary) (k t : ℕ)
    (e : EquationIndex G t) (A : LocalMatrix t) :
    finalNativeContraction G k t e (homogeneous A (k + G.arity e.1)) =
      tensorEquation G t e A • homogeneous A k := by
  ext y x
  change coordinateContraction (finalPlacement k (G.arity e.1))
    (replicated t (G.matrix e.1)) e.2.1 e.2.2
    (homogeneous A (k + G.arity e.1))
    ((frontWordsEquiv k (G.arity e.1) t).symm y)
    ((frontWordsEquiv k (G.arity e.1) t).symm x) = _
  rw [coordinateContraction_homogeneous]
  change tensorEquation G t e A *
    (∏ w : OffSite (finalPlacement k (G.arity e.1)),
      A (y ((frontOffEquiv k (G.arity e.1)).symm w))
        (x ((frontOffEquiv k (G.arity e.1)).symm w))) =
    tensorEquation G t e A * (∏ i : Fin k, A (y i) (x i))
  rw [prod_equiv (frontOffEquiv k (G.arity e.1)).symm (fun i => A (y i) (x i))]

/-- The source pure-power formula, with the actual native polynomial and
without needing a unit-vector hypothesis. The unit-vector case is included. -/
theorem native_substitution_purePower (G : GateLibrary) (k t : ℕ)
    (e : EquationIndex G t) (A : LocalMatrix t) :
    (polynomialOperator t (tensorEquationPolynomial G t e)
      (sectorEmbedding (k + G.arity e.1) t (symmetricPower t (k + G.arity e.1) A)) k).val =
      (normalization k (G.arity e.1) *
        MvPolynomial.eval (fun b : Bits t × Bits t => A b.1 b.2)
          (tensorEquationPolynomial G t e)) • homogeneous A k := by
  rw [native_substitution_eq_normalized_contraction]
  change normalization k (G.arity e.1) •
    finalNativeContraction G k t e (homogeneous A (k + G.arity e.1)) = _
  rw [finalNativeContraction_purePower, smul_smul, eval_tensorEquationPolynomial]

/-! ## Equality of kernels and the actual replicated width commutant -/

def NativeAnnihilatorsVanish (G : GateLibrary) (n t : ℕ)
    (X : symmetricMatrices n t) : Prop :=
  ∀ e : EquationIndex G t, nativeAnnihilator G n t e X = 0

/-- Both families have the same joint kernel. The proof uses actual trace
nondegeneracy and ordered-placement transport; no invertibility, positivity,
nonzero input, or pure-power spanning premise is introduced. -/
theorem native_annihilators_iff_contractions (G : GateLibrary) (n t : ℕ)
    (X : symmetricMatrices n t) :
    NativeAnnihilatorsVanish G n t X ↔ NativeContractionsVanish G n t X.val := by
  constructor
  · intro h
    apply (nativeContractionsVanish_iff_initial G n t X.val).mpr
    intro g hn
    obtain ⟨k, hk⟩ : ∃ k, n = k + G.arity g :=
      ⟨n - G.arity g, (Nat.sub_add_cancel hn).symm⟩
    subst n
    have hf : sitePlace (finalPlacement k (G.arity g)) (replicated t (G.matrix g)) * X.val =
        X.val * sitePlace (finalPlacement k (G.arity g)) (replicated t (G.matrix g)) := by
      apply (coordinateContractions_zero_iff (finalPlacement k (G.arity g)) _ X.val).mp
      intro y x
      have he := (nativeAnnihilator_add_zero_iff G k t ⟨g, y, x⟩ X).mp (h ⟨g, y, x⟩)
      exact (finalNativeContraction_zero_iff G k t ⟨g, y, x⟩ X.val).mp he
    exact symmetric_commutes_transport (finalPlacement k (G.arity g))
      (initialPlacement hn) (G.matrix g) X.val X.property hf
  · intro h e
    by_cases hn : G.arity e.1 ≤ n
    · obtain ⟨k, hk⟩ : ∃ k, n = k + G.arity e.1 :=
        ⟨n - G.arity e.1, (Nat.sub_add_cancel hn).symm⟩
      subst n
      apply (nativeAnnihilator_add_zero_iff G k t e X).mpr
      apply (finalNativeContraction_zero_iff G k t e X.val).mpr
      have hi := (nativeContractionsVanish_iff_initial G (k + G.arity e.1) t X.val).mp h e.1 hn
      have hf := symmetric_commutes_transport (initialPlacement hn)
        (finalPlacement k (G.arity e.1)) (G.matrix e.1) X.val X.property hi
      exact (coordinateContractions_zero_iff (finalPlacement k (G.arity e.1)) _ X.val).mpr
        hf e.2.1 e.2.2
    · rw [nativeAnnihilator_of_lt G n t e (Nat.lt_of_not_ge hn)]
      rfl

theorem native_annihilation_iff_commutant (G : GateLibrary) (n t : ℕ)
    (X : symmetricMatrices n t) :
    NativeAnnihilatorsVanish G n t X ↔ CommutesWithReplicatedWidthGroup G n t X.val := by
  rw [native_annihilators_iff_contractions]
  constructor
  · intro h
    exact (symmetric_nativeContractions_iff_commutant G n t X.val).mp ⟨X.property, h⟩
  · intro h
    exact ((symmetric_nativeContractions_iff_commutant G n t X.val).mpr h).2

/-- The every-width equality on the concrete symmetric matrix realization.
The source's RHS already contains the physical permutation condition. -/
theorem native_annihilator_kernel_intersection (G : GateLibrary) (n t : ℕ) :
    (⨅ e : EquationIndex G t, LinearMap.ker (nativeAnnihilator G n t e)).map
        (symmetricMatrices n t).subtype = actualWidthCommutant G n t := by
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    apply (native_annihilation_iff_commutant G n t Y).mp
    change Y ∈ ⨅ e, LinearMap.ker (nativeAnnihilator G n t e) at hY
    simpa only [Submodule.mem_iInf, LinearMap.mem_ker, NativeAnnihilatorsVanish] using hY
  · intro hX
    have hs := ((symmetric_nativeContractions_iff_commutant G n t X).mpr hX).1
    refine ⟨⟨X, hs⟩, ?_, rfl⟩
    change (⟨X, hs⟩ : symmetricMatrices n t) ∈ ⨅ e, LinearMap.ker (nativeAnnihilator G n t e)
    simpa only [Submodule.mem_iInf, LinearMap.mem_ker, NativeAnnihilatorsVanish] using
      (native_annihilation_iff_commutant G n t ⟨X, hs⟩).mpr hX

/-- Polynomial substitution on the actual finite Hilbert symmetric spaces,
transported only through the explicitly written entrywise equivalences. -/
def nativeHilbertAnnihilator (G : GateLibrary) (n t : ℕ) (e : EquationIndex G t) :
    symmetricHilbert n t →ₗ[ℂ] symmetricHilbert (n - G.arity e.1) t :=
  (hilbertMatrixEquiv (n - G.arity e.1) t).symm.toLinearMap.comp
    ((nativeAnnihilator G n t e).comp (hilbertMatrixEquiv n t).toLinearMap)

@[simp] theorem nativeHilbertAnnihilator_zero_iff (G : GateLibrary) (n t : ℕ)
    (e : EquationIndex G t) (X : symmetricHilbert n t) :
    nativeHilbertAnnihilator G n t e X = 0 ↔
      nativeAnnihilator G n t e (hilbertMatrixEquiv n t X) = 0 := by
  change (hilbertMatrixEquiv (n - G.arity e.1) t).symm
    (nativeAnnihilator G n t e (hilbertMatrixEquiv n t X)) = 0 ↔ _ = 0
  constructor
  · intro h
    exact (hilbertMatrixEquiv (n - G.arity e.1) t).symm.injective (by simpa using h)
  · intro h
    rw [h, map_zero]

def hilbertToMatrix (n t : ℕ) : symmetricHilbert n t →ₗ[ℂ] SiteMatrix n t :=
  (symmetricMatrices n t).subtype.comp (hilbertMatrixEquiv n t).toLinearMap

/-- In the symmetric Hilbert–Schmidt realization, the image of the common
kernel of the native annihilators is the width commutant. This includes
`n = 0`, `t = 0`, gates of arity zero and the empty library. -/
theorem exact_annihilation_identity (G : GateLibrary) (n t : ℕ) :
    (⨅ e : EquationIndex G t, LinearMap.ker (nativeHilbertAnnihilator G n t e)).map
        (hilbertToMatrix n t) = actualWidthCommutant G n t := by
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    apply (native_annihilation_iff_commutant G n t (hilbertMatrixEquiv n t Y)).mp
    intro e
    apply (nativeHilbertAnnihilator_zero_iff G n t e Y).mp
    exact (Submodule.mem_iInf _).mp hY e
  · intro hX
    have hs := ((symmetric_nativeContractions_iff_commutant G n t X).mpr hX).1
    let Y : symmetricMatrices n t := ⟨X, hs⟩
    refine ⟨(hilbertMatrixEquiv n t).symm Y, ?_, ?_⟩
    · apply (Submodule.mem_iInf _).mpr
      intro e
      apply (nativeHilbertAnnihilator_zero_iff G n t e _).mpr
      simp only [LinearEquiv.apply_symm_apply]
      exact (native_annihilation_iff_commutant G n t Y).mpr hX e
    · change (hilbertMatrixEquiv n t ((hilbertMatrixEquiv n t).symm Y)).val = X
      rw [LinearEquiv.apply_symm_apply]

end

end AdditiveDichotomyRebuild.BosonicAnnihilatorIdentity
