import AdditiveDichotomyRebuild.SymmetricCreationOperators
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Polynomial adjoints and the first normal-order identity

The operators act on symmetric sectors of ordered words. The mixed
canonical commutation relation gives `[f(a), a_j†] = (∂_j f)(a)` for
every multivariate polynomial. The finite-sector adjoints and the
reduction from kernels to commutators use the inherited Euclidean
inner product.

The finite correction-term expansion and its degree drop are algebraic
results. The commutator norm estimate and its sphere integral are
separate analytic estimates.
-/
namespace AdditiveDichotomyRebuild.PolynomialEnergyCommutator
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open SymmetricCreationOperators
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Creation on the algebraic product, with the vacuum component zero. -/
def creator (j : α) : Module.End ℂ (SectorProduct α) where
  toFun x
    | 0 => 0
    | n + 1 => symmetricCreation n j (x n)
  map_add' x y := by
    funext n
    cases n with
    | zero => simp
    | succ n => exact (symmetricCreation n j).map_add _ _
  map_smul' c x := by
    funext n
    cases n with
    | zero => simp
    | succ n => exact (symmetricCreation n j).map_smul c _

@[simp] theorem creator_zero (j : α) (x : SectorProduct α) : creator j x 0 = 0 := rfl
@[simp] theorem creator_succ (j : α) (x : SectorProduct α) (n : ℕ) :
    creator j x (n + 1) = symmetricCreation n j (x n) := rfl

/-- The mixed CCR on every sector, including degree zero. -/
theorem operator_CCR (j k : α) :
    annihilator j * creator k = creator k * annihilator j +
      (if j = k then 1 else 0 : Module.End ℂ (SectorProduct α)) := by
  apply LinearMap.ext
  intro x
  funext n
  cases n with
  | zero =>
      change symmetricAnnihilator 0 j (symmetricCreation 0 k (x 0)) = _
      rw [symmetric_vacuum_CCR]
      split_ifs <;> simp [LinearMap.add_apply, Module.End.mul_apply]
  | succ n =>
      change symmetricAnnihilator (n + 1) j (symmetricCreation (n + 1) k (x (n + 1))) = _
      rw [symmetric_mixed_CCR]
      split_ifs <;> rfl

/-- Creators commute on the algebraic product because their sector restrictions
are the genuine Hilbert adjoints of commuting annihilators. -/
theorem creators_commute (j k : α) : Commute (creator j) (creator k) := by
  apply LinearMap.ext
  intro x
  funext n
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero => simp [creator, Module.End.mul_apply]
      | succ n =>
          exact congrArg (fun T => T (x n)) (symmetric_creators_commute n j k)

/-- Exact polynomial normal ordering against one creator. In particular,
the lower-degree term is an actual formal derivative, not a supplied bound. -/
theorem polynomial_normal_order_one (f : MvPolynomial α ℂ) (j : α) :
    polynomialOperator f * creator j = creator j * polynomialOperator f +
      polynomialOperator (MvPolynomial.pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
      simp only [polynomialOperator_C, MvPolynomial.pderiv_C, map_zero, add_zero,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  | add f g hf hg =>
      simp only [map_add, add_mul, mul_add, hf, hg]
      abel
  | mul_X f k hf =>
      rw [map_mul, polynomialOperator_X, mul_assoc, operator_CCR, mul_add,
        ← mul_assoc, hf, add_mul]
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul, polynomialOperator_X,
        MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases h : k = j
      · simp only [h, ite_true, map_one, mul_one]
        noncomm_ring
      · simp only [h, ite_false, map_zero, mul_zero, add_zero]
        noncomm_ring

theorem polynomial_creator_commutator (f : MvPolynomial α ℂ) (j : α) :
    polynomialOperator f * creator j - creator j * polynomialOperator f =
      polynomialOperator (MvPolynomial.pderiv j f) := by
  rw [polynomial_normal_order_one]
  abel

/-- The existing sector embedding packaged as a linear map. -/
def sectorEmbeddingLinear (N : ℕ) :
    symmetricSector (α := α) N →ₗ[ℂ] SectorProduct α where
  toFun := sectorEmbedding N
  map_add' x y := by
    funext k
    by_cases h : k = N
    · subst k; simp [sectorEmbedding]
    · simp [sectorEmbedding, h]
  map_smul' c x := by
    funext k
    by_cases h : k = N
    · subst k; simp [sectorEmbedding]
    · simp [sectorEmbedding, h]

/-- The degree-r block of *generic* polynomial substitution. For a homogeneous
polynomial of degree r, this is its full nonzero block from degree n+r. -/
def polynomialSectorOperator (n r : ℕ) (f : MvPolynomial α ℂ) :
    symmetricSector (α := α) (n + r) →ₗ[ℂ] symmetricSector (α := α) n :=
  (LinearMap.proj n).comp ((polynomialOperator f).comp (sectorEmbeddingLinear (n + r)))

@[simp] theorem polynomialSectorOperator_apply (n r : ℕ) (f : MvPolynomial α ℂ)
    (x : symmetricSector (α := α) (n + r)) :
    polynomialSectorOperator n r f x = polynomialOperator f (sectorEmbedding (n + r) x) n := rfl

/-- The finite polynomial block is exactly the actual normalized word contraction. -/
theorem polynomialSectorOperator_word_sum {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α)
    (x : symmetricSector (α := α) (n + r)) :
    (polynomialSectorOperator n r (∑ k, c k • wordPolynomial r (v k)) x).val =
      homogeneousTransverseOperator n r c v x.val := by
  rw [polynomialSectorOperator_apply, polynomialOperator_word_sum_component, sectorEmbedding_same]

/-- The genuine finite-sector Hilbert adjoint of polynomial substitution. -/
def polynomialSectorCreation (n r : ℕ) (f : MvPolynomial α ℂ) :
    symmetricSector (α := α) n →ₗ[ℂ] symmetricSector (α := α) (n + r) :=
  LinearMap.adjoint (𝕜 := ℂ) (E := symmetricSector (α := α) (n + r))
    (F := symmetricSector (α := α) n) (polynomialSectorOperator n r f)

/-- The numerator in the source energy identity is a genuine squared Hilbert norm. -/
theorem polynomial_energy_eq_norm_sq (n r : ℕ) (f : MvPolynomial α ℂ)
    (x : symmetricSector (α := α) n) :
    ⟪x, polynomialSectorOperator n r f (polynomialSectorCreation n r f x)⟫_ℂ =
      (‖polynomialSectorCreation n r f x‖ ^ 2 : ℂ) := by
  rw [← LinearMap.adjoint_inner_left (𝕜 := ℂ)
    (E := symmetricSector (α := α) (n + r)) (F := symmetricSector (α := α) n)]
  exact inner_self_eq_norm_sq_to_K _

/-- The fixed-r raising/lowering commutator from the same actual polynomial
substitution. For degree-r homogeneous f this is the relevant block of
`[f(a),f(a)†]`; for arbitrary f this definition uses only its degree-r blocks. -/
def polynomialSectorCommutator (n r : ℕ) (f : MvPolynomial α ℂ) :
    Module.End ℂ (symmetricSector (α := α) (n + r)) :=
  (polynomialSectorOperator (n + r) r f).comp (polynomialSectorCreation (n + r) r f) -
    (polynomialSectorCreation n r f).comp (polynomialSectorOperator n r f)

/-- Exact source reduction from an actual finite-sector polynomial kernel. -/
theorem polynomial_energy_eq_commutator_of_kernel (n r : ℕ) (f : MvPolynomial α ℂ)
    (x : symmetricSector (α := α) (n + r))
    (hx : polynomialSectorOperator n r f x = 0) :
    ⟪x, polynomialSectorOperator (n + r) r f (polynomialSectorCreation (n + r) r f x)⟫_ℂ =
      ⟪x, polynomialSectorCommutator n r f x⟫_ℂ := by
  simp only [polynomialSectorCommutator, LinearMap.sub_apply, LinearMap.comp_apply,
    hx, map_zero, sub_zero]

/-- The product-sector kernel used by the algebraic bridge implies the
finite-sector kernel required in the energy reduction. -/
theorem polynomialSector_kernel_of_product_kernel (n r : ℕ) (f : MvPolynomial α ℂ)
    (x : symmetricSector (α := α) (n + r))
    (hx : polynomialOperator f (sectorEmbedding (n + r) x) = 0) :
    polynomialSectorOperator n r f x = 0 := by
  exact congrFun hx n

/-- Coherent tensors have literal permutation symmetry in ordered-word coordinates. -/
theorem coherentTensor_symmetric (n : ℕ) (z : EuclideanSpace ℂ α) :
    IsSymmetric (coherentTensor n z) := by
  intro σ w
  exact Equiv.prod_comp σ (fun i => z (w i))

def symmetricCoherentTensor (n : ℕ) (z : EuclideanSpace ℂ α) :
    symmetricSector (α := α) n :=
  ⟨coherentTensor n z, coherentTensor_symmetric n z⟩

/-- Coherent eigenvector formula for an actual annihilation word. -/
theorem annihilateWord_coherent (n r : ℕ) (v : Fin r → α) (z : EuclideanSpace ℂ α) :
    annihilateWord n r v (coherentTensor (n + r) z) =
      (wordNormalization n r * ∏ i, z (v i)) • coherentTensor n z := by
  ext w
  rw [annihilateWord_coeff]
  change wordNormalization n r * (∏ i : Fin (n + r), z (Fin.append w v i)) =
    (wordNormalization n r * ∏ i, z (v i)) * ∏ i, z (w i)
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

/-- The exact coherent evaluation of an actual homogeneous polynomial block. -/
theorem polynomialSectorOperator_coherent_word_sum {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α) (z : EuclideanSpace ℂ α) :
    polynomialSectorOperator n r (∑ k, c k • wordPolynomial r (v k))
      (symmetricCoherentTensor (n + r) z) =
    (wordNormalization n r * MvPolynomial.eval z (∑ k, c k • wordPolynomial r (v k))) •
      symmetricCoherentTensor n z := by
  apply Subtype.ext
  rw [polynomialSectorOperator_word_sum]
  simp only [homogeneousTransverseOperator, LinearMap.sum_apply, LinearMap.smul_apply,
    symmetricCoherentTensor, annihilateWord_coherent, Submodule.coe_smul]
  simp only [map_sum, MvPolynomial.smul_eval, wordPolynomial, map_prod, MvPolynomial.eval_X]
  rw [Finset.mul_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [smul_smul]
  congr 1
  ring

/-- Integral-ready coherent overlap formula. No sphere-moment premise is used. -/
theorem polynomialCreation_coherent_overlap {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α)
    (x : symmetricSector (α := α) n) (z : EuclideanSpace ℂ α) :
    ⟪polynomialSectorCreation n r (∑ k, c k • wordPolynomial r (v k)) x,
      symmetricCoherentTensor (n + r) z⟫_ℂ =
    (wordNormalization n r * MvPolynomial.eval z (∑ k, c k • wordPolynomial r (v k))) *
      ⟪x, symmetricCoherentTensor n z⟫_ℂ := by
  rw [polynomialSectorCreation, LinearMap.adjoint_inner_left (𝕜 := ℂ)
    (E := symmetricSector (α := α) (n + r)) (F := symmetricSector (α := α) n),
    polynomialSectorOperator_coherent_word_sum]
  exact inner_smul_right (𝕜 := ℂ) x (symmetricCoherentTensor n z) _


/-- Inner adjointness restated without a separate continuity layer. -/
theorem symmetricCreation_inner_left (n : ℕ) (j : α)
    (x : symmetricSector (α := α) n) (y : symmetricSector (α := α) (n + 1)) :
    ⟪symmetricCreation n j x, y⟫_ℂ = ⟪x, symmetricAnnihilator n j y⟫_ℂ :=
  create_inner n j x.val y.val y.property

theorem symmetricCreation_inner_right (n : ℕ) (j : α)
    (x : symmetricSector (α := α) (n + 1)) (y : symmetricSector (α := α) n) :
    ⟪x, symmetricCreation n j y⟫_ℂ = ⟪symmetricAnnihilator n j x, y⟫_ℂ := by
  rw [← inner_conj_symm, symmetricCreation_inner_left, inner_conj_symm]

/-- Exact one-particle energy gain, derived from the actual mixed CCR. -/
theorem creation_norm_sq_succ (n : ℕ) (j : α)
    (x : symmetricSector (α := α) (n + 1)) :
    ‖symmetricCreation (n + 1) j x‖ ^ 2 =
      ‖symmetricAnnihilator n j x‖ ^ 2 + ‖x‖ ^ 2 := by
  have h := congrArg (fun y => ⟪x, y⟫_ℂ) (symmetric_mixed_CCR n j j x)
  simp only [ite_true, inner_add_right, ← symmetricCreation_inner_left,
    symmetricCreation_inner_right, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

/-- Exact creation norm at the vacuum boundary. -/
theorem creation_norm_sq_zero (j : α) (x : symmetricSector (α := α) 0) :
    ‖symmetricCreation 0 j x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := congrArg (fun y => ⟪x, y⟫_ℂ) (symmetric_vacuum_CCR j j x)
  simp only [ite_true, ← symmetricCreation_inner_left, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

/-- The sharp single-creator degree bound in the actual word norm. -/
theorem creation_norm_sq_le (n : ℕ) (j : α)
    (x : symmetricSector (α := α) n) :
    ‖symmetricCreation n j x‖ ^ 2 ≤ (n + 1 : ℝ) * ‖x‖ ^ 2 := by
  cases n with
  | zero => rw [creation_norm_sq_zero]; simp
  | succ n =>
      rw [creation_norm_sq_succ]
      have h := annihilate_norm_sq_le n j x.val
      change ‖symmetricAnnihilator n j x‖ ^ 2 ≤ (n + 1 : ℝ) * ‖x‖ ^ 2 at h
      push_cast
      nlinarith

/-- The exact constant commutator energy when a coordinate annihilates x. -/
theorem coordinate_kernel_energy (n : ℕ) (j : α)
    (x : symmetricSector (α := α) (n + 1)) (hx : symmetricAnnihilator n j x = 0) :
    ‖symmetricCreation (n + 1) j x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [creation_norm_sq_succ, hx, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]

/-- A finite ordered creation word on the same product of symmetric sectors. -/
def creatorWord : List α → Module.End ℂ (SectorProduct α)
  | [] => 1
  | j :: v => creator j * creatorWord v

/-- The explicit finite telescoping sum. Each term has one formal derivative
of f and one fewer creator. It is not supplied as a normal-order oracle. -/
def polynomialWordCorrection (f : MvPolynomial α ℂ) : List α → Module.End ℂ (SectorProduct α)
  | [] => 0
  | j :: v => polynomialOperator (MvPolynomial.pderiv j f) * creatorWord v +
      creator j * polynomialWordCorrection f v

/-- Commuting a genuine polynomial past any finite creation word leaves
exactly the recursively listed lower-degree correction terms. -/
theorem polynomial_normal_order_word (f : MvPolynomial α ℂ) (v : List α) :
    polynomialOperator f * creatorWord v =
      creatorWord v * polynomialOperator f + polynomialWordCorrection f v := by
  induction v with
  | nil => simp [creatorWord, polynomialWordCorrection]
  | cons j v ih =>
      simp only [creatorWord, polynomialWordCorrection]
      rw [← mul_assoc, polynomial_normal_order_one, add_mul, mul_assoc, ih]
      noncomm_ring

theorem polynomial_word_commutator (f : MvPolynomial α ℂ) (v : List α) :
    polynomialOperator f * creatorWord v - creatorWord v * polynomialOperator f =
      polynomialWordCorrection f v := by
  rw [polynomial_normal_order_word]
  abel


/-- One explicitly listed term in the creation-word commutator. -/
structure NormalOrderTerm (α : Type*) where
  left : List α
  polynomial : MvPolynomial α ℂ
  right : List α

def NormalOrderTerm.operator (t : NormalOrderTerm α) : Module.End ℂ (SectorProduct α) :=
  creatorWord t.left * polynomialOperator t.polynomial * creatorWord t.right

def NormalOrderTerm.prepend (j : α) (t : NormalOrderTerm α) : NormalOrderTerm α :=
  ⟨j :: t.left, t.polynomial, t.right⟩

/-- This list is computed from f and the word alone. -/
def normalOrderTerms (f : MvPolynomial α ℂ) : List α → List (NormalOrderTerm α)
  | [] => []
  | j :: v => ⟨[], MvPolynomial.pderiv j f, v⟩ ::
      (normalOrderTerms f v).map (NormalOrderTerm.prepend j)

theorem normalOrderTerms_length (f : MvPolynomial α ℂ) (v : List α) :
    (normalOrderTerms f v).length = v.length := by
  induction v with
  | nil => rfl
  | cons j v ih => simp [normalOrderTerms, ih]

/-- Each correction term has exactly one less creation and one formal derivative. -/
theorem normalOrderTerms_degree (f : MvPolynomial α ℂ) (r : ℕ)
    (hf : f.IsHomogeneous r) (v : List α) (t : NormalOrderTerm α)
    (ht : t ∈ normalOrderTerms f v) :
    t.polynomial.IsHomogeneous (r - 1) ∧ t.left.length + t.right.length + 1 = v.length := by
  induction v generalizing t with
  | nil => simp [normalOrderTerms] at ht
  | cons j v ih =>
      simp only [normalOrderTerms, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨u, hu, rfl⟩
      · exact ⟨hf.pderiv, by simp⟩
      · obtain ⟨hp, hl⟩ := ih u hu
        exact ⟨hp, by simpa [NormalOrderTerm.prepend, Nat.add_assoc, Nat.add_left_comm] using congrArg Nat.succ hl⟩

/-- Source degree drop: for a degree-r polynomial and r creators, every
explicit term has at most 2r−2 operator letters. This is a proved degree
statement about the listed correction, not a commutator-bound hypothesis. -/
theorem normalOrderTerms_totalDegree_le (f : MvPolynomial α ℂ) (r : ℕ)
    (hf : f.IsHomogeneous r) (v : List α) (hv : v.length = r)
    (t : NormalOrderTerm α) (ht : t ∈ normalOrderTerms f v) :
    t.left.length + t.polynomial.totalDegree + t.right.length ≤ 2 * r - 2 := by
  obtain ⟨hp, hl⟩ := normalOrderTerms_degree f r hf v t ht
  have hd := hp.totalDegree_le
  omega

theorem normalOrderTerms_sum (f : MvPolynomial α ℂ) (v : List α) :
    ((normalOrderTerms f v).map NormalOrderTerm.operator).sum = polynomialWordCorrection f v := by
  induction v with
  | nil => simp [normalOrderTerms, polynomialWordCorrection]
  | cons j v ih =>
      simp only [normalOrderTerms, List.map_cons, List.sum_cons, List.map_map,
        polynomialWordCorrection]
      have he : NormalOrderTerm.operator ∘ NormalOrderTerm.prepend j =
          fun t : NormalOrderTerm α => creator j * t.operator := by
        funext t
        simp only [Function.comp_apply, NormalOrderTerm.operator, NormalOrderTerm.prepend,
          creatorWord, mul_assoc]
      rw [he, List.sum_map_mul_left, ih]
      simp only [NormalOrderTerm.operator, creatorWord, one_mul]

/-- The exact finite expansion and degree bound are provided together. -/
theorem homogeneous_polynomial_creation_word_commutator (f : MvPolynomial α ℂ)
    (r : ℕ) (hf : f.IsHomogeneous r) (v : List α) (hv : v.length = r) :
    polynomialOperator f * creatorWord v - creatorWord v * polynomialOperator f =
        ((normalOrderTerms f v).map NormalOrderTerm.operator).sum ∧
      ∀ t ∈ normalOrderTerms f v,
        t.left.length + t.polynomial.totalDegree + t.right.length ≤ 2 * r - 2 := by
  constructor
  · rw [normalOrderTerms_sum, polynomial_word_commutator]
  · exact fun t ht => normalOrderTerms_totalDegree_le f r hf v hv t ht

end
end AdditiveDichotomyRebuild.PolynomialEnergyCommutator
