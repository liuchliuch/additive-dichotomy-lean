import AdditiveDichotomyRebuild.TensorProductReflection
import AdditiveDichotomyRebuild.TensorProjectiveReflection

/-!
# Homogeneous product eigenrays and positive tensor powers

The homogeneous ray set consists of the spans of nonzero unary vectors
whose tensor powers are eigenvectors of all native gates. The nonzero
condition applies even to the empty library. Unitarity ensures that the
output vector used in the contraction argument is nonzero.

The library `tensorSquareLibrary` uses consecutive blocks of physical wires
and has the same homogeneous ray set as the original library. For any
positive number of copies, the corresponding equivalence uses the product
basis `Fin ell → Bits r` and the tensor powers of `LiteralTensorCoordinates`.
This formulation for general copy counts does not require an identification
with `Bits (ell * r)`.
-/

namespace AdditiveDichotomyRebuild.HomogeneousRayReflection

open GateSemantics TensorMonomialReflection TensorFrameReflection
open TensorProductReflection TensorProjectiveReflection
open ProjectiveTower
open scoped BigOperators

noncomputable section

/-! ## Actual homogeneous states and nonzero unitary outputs -/

/-- The same unary vector is used at each physical site. No normalization
or chosen global phase is inserted. At arity zero the product equals one. -/
def homogeneousState (v : UnaryState) (r : ℕ) : State r :=
  tensorState (fun _ => v)

@[simp] theorem homogeneousState_apply (v : UnaryState) (r : ℕ) (x : Bits r) :
    homogeneousState v r x = ∏ i : Fin r, v (x i) := rfl

@[simp] theorem homogeneousState_zero (v : UnaryState) :
    homogeneousState v 0 = fun _ => 1 := by
  funext x
  simp [homogeneousState, tensorState]

theorem exists_nonzero_coordinate {ι : Type*} {a : ι → ℂ}
    (ha : a ≠ 0) : ∃ i, a i ≠ 0 := by
  classical
  by_contra hn
  apply ha
  funext i
  by_contra hi
  exact hn ⟨i, hi⟩

/-- A single nonzero unary coordinate gives a nonzero constant bitstring.
For `r = 0`, this is the unique empty string and its coefficient is one. -/
theorem homogeneousState_ne_zero {v : UnaryState} (hv : v ≠ 0) (r : ℕ) :
    homogeneousState v r ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_nonzero_coordinate hv
  intro hzero
  have he : v b ^ r = 0 := by
    have he := congrFun hzero (fun _ => b)
    simpa [homogeneousState, tensorState] using he
  exact pow_ne_zero r hb he

theorem homogeneousState_add (v : UnaryState) (n m : ℕ) :
    homogeneousState v (n + m) =
      blockTensor (homogeneousState v n) (homogeneousState v m) := by
  exact tensorState_split (fun _ => v)

theorem homogeneousState_smul (z : ℂ) (v : UnaryState) (r : ℕ) :
    homogeneousState (z • v) r = (z ^ r) • homogeneousState v r := by
  funext x
  simp [homogeneousState, tensorState, smul_eq_mul, Finset.prod_mul_distrib]

@[simp] theorem applyMatrix_zero_state {r : ℕ} (U : QubitMatrix r) :
    applyMatrix U (0 : State r) = 0 := by
  funext y
  simp [applyMatrix]

theorem applyMatrix_smul_state {r : ℕ} (U : QubitMatrix r)
    (z : ℂ) (ψ : State r) :
    applyMatrix U (z • ψ) = z • applyMatrix U ψ := by
  funext y
  change (∑ x : Bits r, U y x * (z * ψ x)) =
    z * ∑ x : Bits r, U y x * ψ x
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- The inverse identity, rather than a norm or nonzero-output assumption,
excludes a zero output. The singleton basis at zero arity is included. -/
theorem applyMatrix_ne_zero_of_unitary {r : ℕ} {U : QubitMatrix r}
    (hU : IsUnitary U) {ψ : State r} (hψ : ψ ≠ 0) :
    applyMatrix U ψ ≠ 0 := by
  intro hzero
  apply hψ
  calc
    ψ = applyMatrix (1 : QubitMatrix r) ψ := (applyMatrix_one ψ).symm
    _ = applyMatrix (U.conjTranspose * U) ψ := by rw [hU.1]
    _ = applyMatrix U.conjTranspose (applyMatrix U ψ) :=
      applyMatrix_mul _ _ _
    _ = 0 := by rw [hzero, applyMatrix_zero_state]

/-! ## Native homogeneous common eigenrays -/

/-- An actual native eigenvector equation, with a nonzero scalar. -/
def NativeHomogeneousEigenvector {r : ℕ} (U : QubitMatrix r)
    (v : UnaryState) (z : ℂ) : Prop :=
  applyMatrix U (homogeneousState v r) = z • homogeneousState v r

/-- Nonzero unary input remains explicit even for a zero-arity gate. -/
def NativeHomogeneousEigenray {r : ℕ} (U : QubitMatrix r)
    (v : UnaryState) : Prop :=
  v ≠ 0 ∧ ∃ z : ℂ, z ≠ 0 ∧ NativeHomogeneousEigenvector U v z

/-- The native eigenvalues may differ from gate to gate. An empty library
admits every nonzero unary vector, but never the zero vector. -/
def CommonHomogeneousEigenray (G : GateLibrary) (v : UnaryState) : Prop :=
  v ≠ 0 ∧ ∀ g, ∃ z : ℂ, z ≠ 0 ∧ NativeHomogeneousEigenvector (G.matrix g) v z

/-- Complex one-dimensional rays represented by their spans. The witnesses
are explicitly nonzero; no arbitrary unary frame or phase is substituted. -/
def homogeneousRaySet (G : GateLibrary) : Set (Submodule ℂ UnaryState) :=
  {L | ∃ v : UnaryState, CommonHomogeneousEigenray G v ∧
    L = Submodule.span ℂ ({v} : Set UnaryState)}

theorem commonHomogeneousEigenray_native {G : GateLibrary} {v : UnaryState}
    (h : CommonHomogeneousEigenray G v) (g : Fin G.size) :
    NativeHomogeneousEigenray (G.matrix g) v := ⟨h.1, h.2 g⟩

/-- Explicit nonzero eigenvalues do not strengthen the source definition:
a unitary gate acting on a nonzero homogeneous input forces this property. -/
theorem nativeHomogeneousEigenvector_scalar_ne_zero {r : ℕ}
    {U : QubitMatrix r} (hU : IsUnitary U) {v : UnaryState}
    (hv : v ≠ 0) {z : ℂ} (h : NativeHomogeneousEigenvector U v z) : z ≠ 0 := by
  intro hz
  have hzero : applyMatrix U (homogeneousState v r) = 0 := by
    simpa only [NativeHomogeneousEigenvector, hz, zero_smul] using h
  exact applyMatrix_ne_zero_of_unitary hU (homogeneousState_ne_zero hv r) hzero

theorem commonHomogeneousEigenray_iff_exists_eigenvalues (G : GateLibrary)
    (v : UnaryState) :
    CommonHomogeneousEigenray G v ↔
      v ≠ 0 ∧ ∀ g, ∃ z : ℂ, NativeHomogeneousEigenvector (G.matrix g) v z := by
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    intro g
    obtain ⟨z, hz, heq⟩ := h g
    exact ⟨z, heq⟩
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    intro g
    obtain ⟨z, heq⟩ := h g
    exact ⟨z, nativeHomogeneousEigenvector_scalar_ne_zero (G.unitary g) hv heq, heq⟩

/-- The eigenvalue is unique because the input is a nonzero vector. -/
theorem nativeHomogeneousEigenvector_unique {r : ℕ} (U : QubitMatrix r)
    {v : UnaryState} (hv : v ≠ 0) {z w : ℂ}
    (hz : NativeHomogeneousEigenvector U v z)
    (hw : NativeHomogeneousEigenvector U v w) : z = w := by
  obtain ⟨x, hx⟩ := exists_nonzero_coordinate (homogeneousState_ne_zero hv r)
  have heq : z • homogeneousState v r = w • homogeneousState v r :=
    hz.symm.trans hw
  exact mul_right_cancel₀ hx (congrFun heq x)

/-- Changing a nonzero unary representative does not change any native
eigenvalue. The homogeneous input itself scales by the arity-th power. -/
theorem nativeHomogeneousEigenvector_smul {r : ℕ} (U : QubitMatrix r)
    {v : UnaryState} {c : ℂ} (h : NativeHomogeneousEigenvector U v c)
    (z : ℂ) : NativeHomogeneousEigenvector U (z • v) c := by
  unfold NativeHomogeneousEigenvector at h ⊢
  rw [homogeneousState_smul, applyMatrix_smul_state, h]
  simp only [smul_smul, mul_comm]

theorem commonHomogeneousEigenray_smul {G : GateLibrary} {v : UnaryState}
    (h : CommonHomogeneousEigenray G v) {z : ℂ} (hz : z ≠ 0) :
    CommonHomogeneousEigenray G (z • v) := by
  refine ⟨?_, ?_⟩
  · intro heq
    exact (smul_eq_zero.mp heq).elim hz h.1
  · intro g
    obtain ⟨c, hc, heq⟩ := h.2 g
    exact ⟨c, hc, nativeHomogeneousEigenvector_smul (G.matrix g) heq z⟩

theorem commonHomogeneousEigenray_smul_iff (G : GateLibrary)
    (v : UnaryState) {z : ℂ} (hz : z ≠ 0) :
    CommonHomogeneousEigenray G (z • v) ↔ CommonHomogeneousEigenray G v := by
  constructor
  · intro h
    have hh := commonHomogeneousEigenray_smul h (inv_ne_zero hz)
    simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using hh
  · intro h
    exact commonHomogeneousEigenray_smul h hz

theorem homogeneousRaySet_ne_bot {G : GateLibrary} {L : Submodule ℂ UnaryState}
    (hL : L ∈ homogeneousRaySet G) : L ≠ ⊥ := by
  obtain ⟨v, hv, rfl⟩ := hL
  intro hbot
  have hmem : v ∈ Submodule.span ℂ ({v} : Set UnaryState) :=
    Submodule.subset_span (by simp)
  rw [hbot] at hmem
  exact hv.1 (by simpa using hmem)

/-! ## Physical wire permutations impose no extra homogeneous-ray condition -/

theorem homogeneousState_wireAction (v : UnaryState) {r : ℕ}
    (σ : Equiv.Perm (Fin r)) (x : Bits r) :
    homogeneousState v r (wireAction σ x) = homogeneousState v r x := by
  change (∏ i : Fin r, v (x (σ.symm i))) = ∏ i : Fin r, v (x i)
  exact prod_equiv σ.symm (fun i => v (x i))

theorem applyMatrix_permutationMatrix {r : ℕ} (e : Equiv.Perm (Bits r))
    (ψ : State r) : applyMatrix (permutationMatrix e) ψ = fun y => ψ (e.symm y) := by
  classical
  funext y
  have heq (x : Bits r) : y = e x ↔ x = e.symm y := by
    constructor
    · intro h
      simpa using (congrArg e.symm h).symm
    · intro h
      simpa using (congrArg e h).symm
  simp only [applyMatrix, permutationMatrix]
  simp_rw [heq]
  simp

/-- These are the existing active physical permutations, not arbitrary
permutations of the computational basis. Their eigenvalue is exactly one. -/
theorem applyMatrix_physicalPermutation_homogeneousState (v : UnaryState)
    {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    applyMatrix (physicalPermutation σ) (homogeneousState v r) =
      homogeneousState v r := by
  unfold physicalPermutation
  rw [applyMatrix_permutationMatrix]
  funext y
  change (∏ i : Fin r, v (y (σ i))) = ∏ i : Fin r, v (y i)
  exact prod_equiv σ (fun i => v (y i))

/-! ## Coordinate contraction of two actual consecutive blocks -/

/-- States are encoded as single-column matrices solely to reuse the
already proved coordinate contraction, not to assume a reflection oracle. -/
theorem exists_nonzero_smul_eq_of_blockTensor_self_eq_smul
    {r : ℕ} {ψ φ : State r} (hψ : ψ ≠ 0) {c : ℂ}
    (h : blockTensor ψ ψ = c • blockTensor φ φ) :
    ∃ z : ℂ, z ≠ 0 ∧ ψ = z • φ ∧ z * z = c := by
  let A : Matrix (Bits r) Unit ℂ := fun x _ => ψ x
  let B : Matrix (Bits r) Unit ℂ := fun x _ => φ x
  have hA : A ≠ 0 := by
    intro hz
    apply hψ
    funext x
    exact congrFun (congrFun hz x) ()
  have hsquare : tensorSquare A = c • tensorSquare B := by
    ext p q
    have he := congrFun h (joinBits p)
    change blockTensor ψ ψ (joinBits p) = c * blockTensor φ φ (joinBits p) at he
    change ψ p.1 * ψ p.2 = c * (φ p.1 * φ p.2)
    simpa only [blockTensor, splitBits_joinBits] using he
  obtain ⟨z, hz, heq, hscalar⟩ :=
    exists_nonzero_smul_eq_of_tensorSquare_eq_smul hA hsquare
  refine ⟨z, hz, ?_, hscalar⟩
  funext x
  exact congrFun (congrFun heq x) ()

theorem blockTensor_smul_self {r : ℕ} (z : ℂ) (ψ : State r) :
    blockTensor (z • ψ) (z • ψ) = (z * z) • blockTensor ψ ψ := by
  funext x
  change (z * ψ (splitBits x).1) * (z * ψ (splitBits x).2) =
    (z * z) * (ψ (splitBits x).1 * ψ (splitBits x).2)
  ring

/-- Native eigenvalues are squared, without dropping the phase. -/
theorem nativeHomogeneousEigenvector_tensorSquare {r : ℕ}
    (U : QubitMatrix r) (v : UnaryState) {z : ℂ}
    (h : NativeHomogeneousEigenvector U v z) :
    NativeHomogeneousEigenvector (tensorSquareQubits U) v (z * z) := by
  unfold NativeHomogeneousEigenvector at h ⊢
  rw [homogeneousState_add, applyMatrix_tensorSquareQubits_blockTensor, h]
  exact blockTensor_smul_self z (homogeneousState v r)

/-- Reflection uses the actual nonzero output `U (v tensor ... tensor v)`.
The original eigenvalue and its square relation are conclusions. -/
theorem nativeHomogeneousEigenvector_of_tensorSquare {r : ℕ}
    {U : QubitMatrix r} (hU : IsUnitary U) {v : UnaryState}
    (hv : v ≠ 0) {c : ℂ}
    (h : NativeHomogeneousEigenvector (tensorSquareQubits U) v c) :
    ∃ z : ℂ, z ≠ 0 ∧ NativeHomogeneousEigenvector U v z ∧ z * z = c := by
  unfold NativeHomogeneousEigenvector at h ⊢
  rw [homogeneousState_add, applyMatrix_tensorSquareQubits_blockTensor] at h
  exact exists_nonzero_smul_eq_of_blockTensor_self_eq_smul
    (applyMatrix_ne_zero_of_unitary hU (homogeneousState_ne_zero hv r)) h

theorem nativeHomogeneousEigenray_tensorSquare_iff {r : ℕ}
    {U : QubitMatrix r} (hU : IsUnitary U) (v : UnaryState) :
    NativeHomogeneousEigenray (tensorSquareQubits U) v ↔
      NativeHomogeneousEigenray U v := by
  constructor
  · rintro ⟨hv, c, hc, heq⟩
    obtain ⟨z, hz, heqz, hzsquare⟩ :=
      nativeHomogeneousEigenvector_of_tensorSquare hU hv heq
    exact ⟨hv, z, hz, heqz⟩
  · rintro ⟨hv, z, hz, heq⟩
    exact ⟨hv, z * z, mul_ne_zero hz hz,
      nativeHomogeneousEigenvector_tensorSquare U v heq⟩

/-- The same unary vector works gate by gate in both directions. This uses
the genuine finite/algebraic/unitary native tensor-square library. -/
theorem commonHomogeneousEigenray_tensorSquareLibrary_iff (G : GateLibrary)
    (v : UnaryState) :
    CommonHomogeneousEigenray (tensorSquareLibrary G) v ↔
      CommonHomogeneousEigenray G v := by
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    intro g
    exact ((nativeHomogeneousEigenray_tensorSquare_iff (G.unitary g) v).mp
      ⟨hv, h g⟩).2
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    intro g
    exact ((nativeHomogeneousEigenray_tensorSquare_iff (G.unitary g) v).mpr
      ⟨hv, h g⟩).2

/-- Equality of the homogeneous product-ray sets, with rays represented by
complex spans rather than by a choice of normalized vector. -/
theorem homogeneousRaySet_tensorSquareLibrary (G : GateLibrary) :
    homogeneousRaySet (tensorSquareLibrary G) = homogeneousRaySet G := by
  ext L
  constructor
  · rintro ⟨v, hv, hL⟩
    exact ⟨v, (commonHomogeneousEigenray_tensorSquareLibrary_iff G v).mp hv, hL⟩
  · rintro ⟨v, hv, hL⟩
    exact ⟨v, (commonHomogeneousEigenray_tensorSquareLibrary_iff G v).mpr hv, hL⟩

/-! ## Zero arity and an empty native library -/

theorem nativeHomogeneousEigenray_zero_arity {U : QubitMatrix 0}
    (hU : IsUnitary U) (v : UnaryState) :
    NativeHomogeneousEigenray U v ↔ v ≠ 0 := by
  constructor
  · exact And.left
  · intro hv
    let x₀ : Bits 0 := fun i => Fin.elim0 i
    let z : ℂ := applyMatrix U (homogeneousState v 0) x₀
    have hz : z ≠ 0 := by
      intro hz
      apply applyMatrix_ne_zero_of_unitary hU (homogeneousState_ne_zero hv 0)
      funext x
      have hx : x = x₀ := Subsingleton.elim _ _
      change applyMatrix U (homogeneousState v 0) x = 0
      rw [hx]
      exact hz
    refine ⟨hv, z, hz, ?_⟩
    unfold NativeHomogeneousEigenvector
    funext x
    have hx : x = x₀ := Subsingleton.elim _ _
    simp [homogeneousState_zero, hx, z]

theorem commonHomogeneousEigenray_of_size_eq_zero {G : GateLibrary}
    (hG : G.size = 0) (v : UnaryState) :
    CommonHomogeneousEigenray G v ↔ v ≠ 0 := by
  constructor
  · exact And.left
  · intro hv
    refine ⟨hv, ?_⟩
    intro g
    have hg : g.val < 0 := by simpa only [hG] using g.isLt
    omega

/-! ## Standalone contraction for every positive finite copy count -/

/-- The literal repeated tensor of a vector in its ordered product basis. -/
def vectorTensorPower {ι : Type*} (a : ι → ℂ) (ell : ℕ) :
    (Fin ell → ι) → ℂ := fun x => ∏ k : Fin ell, a (x k)

@[simp] theorem vectorTensorPower_constant {ι : Type*} (a : ι → ℂ)
    (ell : ℕ) (i : ι) :
    vectorTensorPower a ell (fun _ => i) = a i ^ ell := by
  simp [vectorTensorPower]

theorem vectorTensorPower_ne_zero {ι : Type*} {a : ι → ℂ}
    (ha : a ≠ 0) (ell : ℕ) : vectorTensorPower a ell ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_nonzero_coordinate ha
  intro hzero
  have he := congrFun hzero (fun _ => i)
  have hz : a i ^ ell = 0 := by simpa using he
  exact pow_ne_zero ell hi hz

theorem vectorTensorPower_smul {ι : Type*} (z : ℂ) (a : ι → ℂ)
    (ell : ℕ) :
    vectorTensorPower (z • a) ell = (z ^ ell) • vectorTensorPower a ell := by
  funext x
  simp [vectorTensorPower, smul_eq_mul, Finset.prod_mul_distrib]

/-- All but the first coordinate are contracted at a nonzero input entry.
Positivity is essential: at zero copies all vector powers equal one. Neither
a factor-proportionality oracle nor a nonzero scalar premise is assumed. -/
theorem exists_nonzero_smul_eq_of_vectorTensorPower_eq_smul
    {ι : Type*} {a b : ι → ℂ} (ha : a ≠ 0) {ell : ℕ}
    (hell : 0 < ell) {c : ℂ}
    (h : vectorTensorPower a ell = c • vectorTensorPower b ell) :
    ∃ z : ℂ, z ≠ 0 ∧ a = z • b ∧ z ^ ell = c := by
  classical
  cases ell with
  | zero => omega
  | succ k =>
    obtain ⟨i₀, ha₀⟩ := exists_nonzero_coordinate ha
    have hdiag : a i₀ ^ (k + 1) = c * b i₀ ^ (k + 1) := by
      have he := congrFun h (fun _ => i₀)
      simpa only [vectorTensorPower_constant, Pi.smul_apply, smul_eq_mul] using he
    have hc : c ≠ 0 := by
      intro hc
      have hz : a i₀ ^ (k + 1) = 0 := by simpa [hc] using hdiag
      exact pow_ne_zero (k + 1) ha₀ hz
    have hb₀ : b i₀ ≠ 0 := by
      intro hb
      have hz : a i₀ ^ (k + 1) = 0 := by simpa [hb] using hdiag
      exact pow_ne_zero (k + 1) ha₀ hz
    have hentry (i : ι) : a i * a i₀ ^ k = c * (b i * b i₀ ^ k) := by
      have he := congrFun h (Fin.cons i (fun _ : Fin k => i₀))
      simpa [vectorTensorPower, Fin.prod_univ_succ] using he
    let z : ℂ := c * b i₀ ^ k / a i₀ ^ k
    have haPow : a i₀ ^ k ≠ 0 := pow_ne_zero k ha₀
    have hbPow : b i₀ ^ k ≠ 0 := pow_ne_zero k hb₀
    have hz : z ≠ 0 := div_ne_zero (mul_ne_zero hc hbPow) haPow
    have heq : a = z • b := by
      funext i
      change a i = z * b i
      apply mul_right_cancel₀ haPow
      calc
        a i * a i₀ ^ k = c * (b i * b i₀ ^ k) := hentry i
        _ = (z * b i) * a i₀ ^ k := by
          dsimp [z]
          field_simp [haPow]
    refine ⟨z, hz, heq, ?_⟩
    have heq₀ : a i₀ = z * b i₀ := congrFun heq i₀
    apply mul_right_cancel₀ (pow_ne_zero (k + 1) hb₀)
    calc
      z ^ (k + 1) * b i₀ ^ (k + 1) = (z * b i₀) ^ (k + 1) :=
        (mul_pow z (b i₀) (k + 1)).symm
      _ = a i₀ ^ (k + 1) := by rw [← heq₀]
      _ = c * b i₀ ^ (k + 1) := hdiag

/-! ## Actual arbitrary-copy matrices in the ordered product basis -/

def indexedApply {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ)
    (a : ι → ℂ) : ι → ℂ := fun y => ∑ x : ι, U y x * a x

/-- The vector contraction also applies to rectangular matrix factors.
Pairing row and column coordinates proves the adapter; no finite/nonempty
index assumption is needed beyond the explicitly nonzero matrix. -/
theorem exists_nonzero_smul_eq_of_matrixTensorPower_eq_smul
    {ι κ : Type*} {A B : Matrix ι κ ℂ} (hA : A ≠ 0) {ell : ℕ}
    (hell : 0 < ell) {c : ℂ}
    (h : matrixTensorPower A ell = c • matrixTensorPower B ell) :
    ∃ z : ℂ, z ≠ 0 ∧ A = z • B ∧ z ^ ell = c := by
  let a : (ι × κ) → ℂ := fun p => A p.1 p.2
  let b : (ι × κ) → ℂ := fun p => B p.1 p.2
  have ha : a ≠ 0 := by
    intro hz
    apply hA
    ext i j
    exact congrFun hz (i, j)
  have hp : vectorTensorPower a ell = c • vectorTensorPower b ell := by
    funext p
    exact congrFun (congrFun h (fun k => (p k).1)) (fun k => (p k).2)
  obtain ⟨z, hz, heq, hpower⟩ :=
    exists_nonzero_smul_eq_of_vectorTensorPower_eq_smul ha hell hp
  refine ⟨z, hz, ?_, hpower⟩
  ext i j
  exact congrFun heq (i, j)

/-- Finite distributivity proves the action equation. This is the actual
matrix tensor power, not a postulated action on repeated vectors. -/
theorem indexedApply_matrixTensorPower_vectorTensorPower {ι : Type*}
    [Fintype ι] (U : Matrix ι ι ℂ) (a : ι → ℂ) (ell : ℕ) :
    indexedApply (matrixTensorPower U ell) (vectorTensorPower a ell) =
      vectorTensorPower (indexedApply U a) ell := by
  classical
  funext y
  simp only [indexedApply, matrixTensorPower, vectorTensorPower]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x hx
  exact (Finset.prod_mul_distrib).symm

/-- Repeated homogeneous native input, in `ell` explicitly ordered blocks.
Only the basis differs from the existing `Bits (ell * r)` convention. -/
def RepeatedNativeHomogeneousEigenvector {r : ℕ} (U : QubitMatrix r)
    (ell : ℕ) (v : UnaryState) (z : ℂ) : Prop :=
  indexedApply (matrixTensorPower U ell)
      (vectorTensorPower (homogeneousState v r) ell) =
    z • vectorTensorPower (homogeneousState v r) ell

theorem repeatedNativeHomogeneousEigenvector {r : ℕ} (U : QubitMatrix r)
    (v : UnaryState) {z : ℂ} (h : NativeHomogeneousEigenvector U v z)
    (ell : ℕ) : RepeatedNativeHomogeneousEigenvector U ell v (z ^ ell) := by
  unfold RepeatedNativeHomogeneousEigenvector
  rw [indexedApply_matrixTensorPower_vectorTensorPower]
  change vectorTensorPower (applyMatrix U (homogeneousState v r)) ell = _
  rw [h]
  exact vectorTensorPower_smul z (homogeneousState v r) ell

theorem nativeHomogeneousEigenvector_of_repeated {r : ℕ}
    {U : QubitMatrix r} (hU : IsUnitary U) {v : UnaryState}
    (hv : v ≠ 0) {ell : ℕ} (hell : 0 < ell) {c : ℂ}
    (h : RepeatedNativeHomogeneousEigenvector U ell v c) :
    ∃ z : ℂ, z ≠ 0 ∧ NativeHomogeneousEigenvector U v z ∧ z ^ ell = c := by
  unfold RepeatedNativeHomogeneousEigenvector at h
  rw [indexedApply_matrixTensorPower_vectorTensorPower] at h
  exact exists_nonzero_smul_eq_of_vectorTensorPower_eq_smul
    (applyMatrix_ne_zero_of_unitary hU (homogeneousState_ne_zero hv r)) hell h

/-- Product-basis equations for every native gate, not an abstract lifted
library or an assumed gate reflection property. -/
def RepeatedCommonHomogeneousEigenray (G : GateLibrary) (ell : ℕ)
    (v : UnaryState) : Prop :=
  v ≠ 0 ∧ ∀ g, ∃ z : ℂ, z ≠ 0 ∧
    RepeatedNativeHomogeneousEigenvector (G.matrix g) ell v z

theorem repeatedCommonHomogeneousEigenray_iff (G : GateLibrary) {ell : ℕ}
    (hell : 0 < ell) (v : UnaryState) :
    RepeatedCommonHomogeneousEigenray G ell v ↔ CommonHomogeneousEigenray G v := by
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    intro g
    obtain ⟨c, hc, heq⟩ := h g
    obtain ⟨z, hz, hnative, hpower⟩ :=
      nativeHomogeneousEigenvector_of_repeated (G.unitary g) hv hell heq
    exact ⟨z, hz, hnative⟩
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    intro g
    obtain ⟨z, hz, heq⟩ := h g
    exact ⟨z ^ ell, pow_ne_zero ell hz,
      repeatedNativeHomogeneousEigenvector (G.matrix g) v heq ell⟩

/-- Ray set for the explicit ordered product-basis equations above. This
name does not assert the existence of an arbitrary-copy native library. -/
def repeatedHomogeneousRaySet (G : GateLibrary) (ell : ℕ) :
    Set (Submodule ℂ UnaryState) :=
  {L | ∃ v : UnaryState, RepeatedCommonHomogeneousEigenray G ell v ∧
    L = Submodule.span ℂ ({v} : Set UnaryState)}

theorem repeatedHomogeneousRaySet_eq (G : GateLibrary) {ell : ℕ}
    (hell : 0 < ell) : repeatedHomogeneousRaySet G ell = homogeneousRaySet G := by
  ext L
  constructor
  · rintro ⟨v, hv, hL⟩
    exact ⟨v, (repeatedCommonHomogeneousEigenray_iff G hell v).mp hv, hL⟩
  · rintro ⟨v, hv, hL⟩
    exact ⟨v, (repeatedCommonHomogeneousEigenray_iff G hell v).mpr hv, hL⟩

end

end AdditiveDichotomyRebuild.HomogeneousRayReflection
