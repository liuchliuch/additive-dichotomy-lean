import AdditiveDichotomyRebuild.ReplicaTensorEquations

/-!
# Symmetric coefficient contractions and the width commutant

Ordered lists of matrix-unit labels index the coefficients of site matrices.
For symmetric coefficients, the native contractions vanish exactly when the
matrix commutes with the replicated width group. The proof uses the trace
pairing on selected sites and transports contractions along ordered
placements. It applies to arbitrary complex matrices at every width.

For `r ≤ n`, the unnormalized contraction for an `r`-qubit gate sends the
`n`th tensor power to the remaining `n - r` factors multiplied by the native
equation polynomial evaluated at the one-site matrix. The module
`NativePolynomialCommutantBridge` relates these coordinates to normalized
operators on symmetric tensors.
-/

namespace AdditiveDichotomyRebuild.SymmetricCommutantContractions

open GateSemantics ProjectiveTower ReplicaTensorEquations
open TensorMonomialReflection TensorFrameReflection
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ## Tensor coefficients and actual matrix entries -/

abbrev TensorCoefficients (n t : ℕ) := (Fin n → Bits t × Bits t) → ℂ

/-- The ordered tensor product of local matrix-unit bases is the actual
matrix-unit basis on the site-major register. No dimension count is assumed. -/
def coefficientMatrixEquiv (n t : ℕ) : TensorCoefficients n t ≃ₗ[ℂ] SiteMatrix n t where
  toFun c y x := c (fun i => (y i, x i))
  invFun X q := X (fun i => (q i).1) (fun i => (q i).2)
  left_inv c := by funext q; rfl
  right_inv X := by funext y x; rfl
  map_add' c d := rfl
  map_smul' z c := rfl

def SymmetricCoefficients {n t : ℕ} (c : TensorCoefficients n t) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ q, c (fun i => q (σ i)) = c q

def SymmetricMatrix {n t : ℕ} (X : SiteMatrix n t) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ y x,
    X (fun i => y (σ i)) (fun i => x (σ i)) = X y x

theorem symmetricCoefficients_iff (n t : ℕ) (c : TensorCoefficients n t) :
    SymmetricCoefficients c ↔ SymmetricMatrix (coefficientMatrixEquiv n t c) := by
  constructor
  · intro h σ y x
    exact h σ (fun i => (y i, x i))
  · intro h σ q
    exact h σ (fun i => (q i).1) (fun i => (q i).2)

/-- Fixedness under physical wire conjugation is exactly symmetry of the
matrix-unit tensor coefficients, for every matrix, not only pure powers. -/
theorem symmetricMatrix_iff_permutations {n t : ℕ} (X : SiteMatrix n t) :
    SymmetricMatrix X ↔ ∀ σ : Equiv.Perm (Fin n),
      replicated t (physicalPermutation σ) * X = X * replicated t (physicalPermutation σ) := by
  constructor
  · intro h σ
    rw [replicated_physicalPermutation]
    ext y x
    rw [basisPermutation_left, basisPermutation_right]
    have he := h σ y (siteWireAction σ x)
    simpa [siteWireAction] using he
  · intro h σ y x
    have he := congrArg
      (fun M : SiteMatrix n t => M y ((siteWireAction σ).symm x)) (h σ)
    rw [replicated_physicalPermutation, basisPermutation_left,
      basisPermutation_right] at he
    simpa [siteWireAction] using he

def symmetricMatrices (n t : ℕ) : Submodule ℂ (SiteMatrix n t) where
  carrier := Set.ofPred SymmetricMatrix
  zero_mem' := by intro σ y x; rfl
  add_mem' := by
    intro X Y hX hY σ y x
    change X _ _ + Y _ _ = X _ _ + Y _ _
    rw [hX σ, hY σ]
  smul_mem' := by
    intro z X hX σ y x
    change z * X _ _ = z * X _ _
    rw [hX σ]

/-! ## The nondegenerate complex-bilinear trace pairing -/

/-- This is Tr(BY), not the sesquilinear Hilbert–Schmidt inner product. -/
def tracePair {α : Type*} [Fintype α] (B Y : Matrix α α ℂ) : ℂ :=
  ∑ i : α, ∑ j : α, B i j * Y j i

theorem tracePair_eq_trace_mul {α : Type*} [Fintype α]
    (B Y : Matrix α α ℂ) : tracePair B Y = Matrix.trace (B * Y) := by
  simp only [tracePair, Matrix.trace, Matrix.diag, Matrix.mul_apply]

def entryProbe {α : Type*} (row col : α) : Matrix α α ℂ := by
  classical
  exact fun i j => if i = row then if j = col then 1 else 0 else 0

@[simp] theorem tracePair_entryProbe {α : Type*} [Fintype α]
    (row col : α) (Y : Matrix α α ℂ) : tracePair (entryProbe row col) Y = Y col row := by
  classical
  simp [tracePair, entryProbe]

@[simp] theorem tracePair_zero_right {α : Type*} [Fintype α] (B : Matrix α α ℂ) :
    tracePair B 0 = 0 := by simp [tracePair]

theorem tracePair_nondegenerate {α : Type*} [Fintype α] (Y : Matrix α α ℂ) :
    (∀ B : Matrix α α ℂ, tracePair B Y = 0) ↔ Y = 0 := by
  constructor
  · intro h
    ext y x
    simpa using h (entryProbe x y)
  · intro h B
    rw [h, tracePair_zero_right]

theorem tracePair_symm {α : Type*} [Fintype α] (B Y : Matrix α α ℂ) :
    tracePair B Y = tracePair Y B := by
  unfold tracePair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem tracePair_mul {α : Type*} [Fintype α] (A B C : Matrix α α ℂ) :
    tracePair (A * B) C = tracePair A (B * C) := by
  simp only [tracePair, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem tracePair_sub_left {α : Type*} [Fintype α] (A B C : Matrix α α ℂ) :
    tracePair (A - B) C = tracePair A C - tracePair B C := by
  simp [tracePair, sub_mul, Finset.sum_sub_distrib]

theorem tracePair_sub_right {α : Type*} [Fintype α] (A B C : Matrix α α ℂ) :
    tracePair A (B - C) = tracePair A B - tracePair A C := by
  simp [tracePair, mul_sub, Finset.sum_sub_distrib]

/-- The manuscript's exact cyclic trace calculation, with its sign/order. -/
theorem tracePair_commutator {α : Type*} [Fintype α] (B W Y : Matrix α α ℂ) :
    tracePair (B * W - W * B) Y = tracePair B (W * Y - Y * W) := by
  have hc : tracePair (W * B) Y = tracePair B (Y * W) := by
    calc
      _ = tracePair Y (W * B) := tracePair_symm _ _
      _ = tracePair (Y * W) B := (tracePair_mul Y W B).symm
      _ = _ := tracePair_symm _ _
  rw [tracePair_sub_left, tracePair_sub_right, tracePair_mul, hc]

/-! ## Literal contraction on ordered sites, retaining every tail entry -/

abbrev ComplementWords {r n t : ℕ} (p : Placement r n) := OffSite p → Bits t
abbrev ComplementMatrix {r n t : ℕ} (p : Placement r n) :=
  Matrix (ComplementWords (t := t) p) (ComplementWords (t := t) p) ℂ

@[simp] theorem placementSplit_siteFill {r n t : ℕ} (p : Placement r n)
    (u : SiteBits r t) (v : ComplementWords (t := t) p) :
    placementSplit p (siteFill p u v) = (u, v) :=
  (placementSplit p).apply_symm_apply (u, v)

@[simp] theorem siteFill_placementSplit {r n t : ℕ} (p : Placement r n)
    (x : SiteBits n t) :
    siteFill p (placementSplit p x).1 (placementSplit p x).2 = x :=
  (placementSplit p).symm_apply_apply x

def localBlock {r n t : ℕ} (p : Placement r n) (X : SiteMatrix n t)
    (c d : ComplementWords (t := t) p) : SiteMatrix r t :=
  fun u v => X (siteFill p u c) (siteFill p v d)

/-- Contract local matrix-unit coefficients against C, keeping every ordered
pair of complement configurations. This is not a trace over the complement. -/
def traceContraction {r n t : ℕ} (p : Placement r n) (C : SiteMatrix r t) :
    SiteMatrix n t →ₗ[ℂ] ComplementMatrix (t := t) p where
  toFun X c d := tracePair C (localBlock p X c d)
  map_add' X Y := by
    ext c d
    simp [tracePair, localBlock, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' z X := by
    ext c d
    simp only [tracePair, localBlock, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring

theorem pairTensor_left_block {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W : Matrix α α ℂ) (X : Matrix (α × β) (α × β) ℂ) (u v : α) (c d : β) :
    (pairTensor W (1 : Matrix β β ℂ) * X) (u, c) (v, d) =
      (W * (Matrix.of (fun i j => X (i, c) (j, d)))) u v := by
  classical
  simp [Matrix.mul_apply, Fintype.sum_prod_type, pairTensor, Matrix.one_apply,
    mul_ite, ite_mul]

theorem pairTensor_right_block {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W : Matrix α α ℂ) (X : Matrix (α × β) (α × β) ℂ) (u v : α) (c d : β) :
    (X * pairTensor W (1 : Matrix β β ℂ)) (u, c) (v, d) =
      ((Matrix.of (fun i j => X (i, c) (j, d))) * W) u v := by
  classical
  simp [Matrix.mul_apply, Fintype.sum_prod_type, pairTensor, Matrix.one_apply,
    mul_ite, ite_mul]

theorem reindex_sitePlace {r n t : ℕ} (p : Placement r n) (W : SiteMatrix r t) :
    reindex (placementSplit p).symm (placementSplit p).symm (sitePlace p W) =
      pairTensor W (1 : ComplementMatrix (t := t) p) := by
  rw [sitePlace_split]
  ext y x
  change pairTensor W 1 (placementSplit p ((placementSplit p).symm y))
    (placementSplit p ((placementSplit p).symm x)) = _
  simp only [Equiv.apply_symm_apply]

theorem localBlock_sitePlace_mul {r n t : ℕ} (p : Placement r n)
    (W : SiteMatrix r t) (X : SiteMatrix n t) (c d : ComplementWords (t := t) p) :
    localBlock p (sitePlace p W * X) c d = W * localBlock p X c d := by
  ext u v
  change (reindex (placementSplit p).symm (placementSplit p).symm
    (sitePlace p W * X)) (u, c) (v, d) = _
  rw [reindex_mul _ (placementSplit p).symm _, reindex_sitePlace, pairTensor_left_block]
  rfl

theorem localBlock_mul_sitePlace {r n t : ℕ} (p : Placement r n)
    (W : SiteMatrix r t) (X : SiteMatrix n t) (c d : ComplementWords (t := t) p) :
    localBlock p (X * sitePlace p W) c d = localBlock p X c d * W := by
  ext u v
  change (reindex (placementSplit p).symm (placementSplit p).symm
    (X * sitePlace p W)) (u, c) (v, d) = _
  rw [reindex_mul _ (placementSplit p).symm _, reindex_sitePlace, pairTensor_right_block]
  rfl

theorem localBlock_sub {r n t : ℕ} (p : Placement r n)
    (X Y : SiteMatrix n t) (c d : ComplementWords (t := t) p) :
    localBlock p (X - Y) c d = localBlock p X c d - localBlock p Y c d := rfl

/-- The local trace against BW-WB equals the actual placed commutator block.
The untouched output and input strings are independent: off-diagonal tail
blocks are not discarded. -/
theorem traceContraction_commutator {r n t : ℕ} (p : Placement r n)
    (B W : SiteMatrix r t) (X : SiteMatrix n t) (c d : ComplementWords (t := t) p) :
    traceContraction p (B * W - W * B) X c d =
      tracePair B (localBlock p (sitePlace p W * X - X * sitePlace p W) c d) := by
  change tracePair (B * W - W * B) (localBlock p X c d) = _
  rw [tracePair_commutator, localBlock_sub, localBlock_sitePlace_mul,
    localBlock_mul_sitePlace]

/-- The nondegenerate pairing gives the equivalence for an arbitrary matrix
X. No symmetry or nonzero/invertible/positive hypothesis is used in this step. -/
theorem traceContractions_zero_iff {r n t : ℕ} (p : Placement r n)
    (W : SiteMatrix r t) (X : SiteMatrix n t) :
    (∀ B : SiteMatrix r t, traceContraction p (B * W - W * B) X = 0) ↔
      sitePlace p W * X = X * sitePlace p W := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    ext y x
    let c := (placementSplit p y).2
    let d := (placementSplit p x).2
    have hb : localBlock p (sitePlace p W * X - X * sitePlace p W) c d = 0 := by
      apply (tracePair_nondegenerate _).mp
      intro B
      rw [← traceContraction_commutator]
      exact congrArg (fun M : ComplementMatrix (t := t) p => M c d) (h B)
    have he := congrArg (fun M : SiteMatrix r t =>
      M (placementSplit p y).1 (placementSplit p x).1) hb
    simpa only [localBlock, c, d, siteFill_placementSplit, Matrix.zero_apply] using he
  · intro h B
    ext c d
    rw [traceContraction_commutator, h, sub_self]
    simp [localBlock, tracePair]

/-- A finite family suffices: the probe E_(x,y) extracts the (y,x) trace
coordinate, so this is exactly the native scalar equation's contraction. -/
def coordinateContraction {r n t : ℕ} (p : Placement r n) (W : SiteMatrix r t)
    (y x : SiteBits r t) : SiteMatrix n t →ₗ[ℂ] ComplementMatrix (t := t) p :=
  traceContraction p (entryProbe x y * W - W * entryProbe x y)

@[simp] theorem coordinateContraction_apply {r n t : ℕ} (p : Placement r n)
    (W : SiteMatrix r t) (y x : SiteBits r t) (X : SiteMatrix n t)
    (c d : ComplementWords (t := t) p) :
    coordinateContraction p W y x X c d =
      (sitePlace p W * X - X * sitePlace p W) (siteFill p y c) (siteFill p x d) := by
  unfold coordinateContraction
  rw [traceContraction_commutator, tracePair_entryProbe]
  rfl

theorem coordinateContractions_zero_iff {r n t : ℕ} (p : Placement r n)
    (W : SiteMatrix r t) (X : SiteMatrix n t) :
    (∀ y x : SiteBits r t, coordinateContraction p W y x X = 0) ↔
      sitePlace p W * X = X * sitePlace p W := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    ext y x
    have he := congrArg (fun M : ComplementMatrix (t := t) p =>
      M (placementSplit p y).2 (placementSplit p x).2)
      (h (placementSplit p y).1 (placementSplit p x).1)
    simpa only [coordinateContraction_apply, siteFill_placementSplit,
      Matrix.zero_apply] using he
  · intro h y x
    exact (traceContractions_zero_iff p W X).mpr h (entryProbe x y)

/-! ## Every ordered placement is a physical relabeling -/

def initialPlacement {r n : ℕ} (h : r ≤ n) : Placement r n where
  toFun i := ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  inj' := by
    intro i j hij
    exact Fin.ext (congrArg (fun x : Fin n => x.val) hij)

theorem offSite_card {r n : ℕ} (p : Placement r n) :
    Fintype.card (OffSite p) = n - r := by
  have h : r + Fintype.card (OffSite p) = n := by
    simpa using Fintype.card_congr (portComplementEquiv p)
  omega

def offSiteFinEquiv {r n : ℕ} (p : Placement r n) : OffSite p ≃ Fin (n - r) :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_fin, offSite_card])

@[simp] theorem portComplementEquiv_port {r n : ℕ} (p : Placement r n) (i : Fin r) :
    portComplementEquiv p (Sum.inl i) = p i := rfl

@[simp] theorem portComplementEquiv_off {r n : ℕ} (p : Placement r n) (w : OffSite p) :
    portComplementEquiv p (Sum.inr w) = w.val := rfl

/-- Extend the prescribed matching of every ordered port, using a bijection
of the two complements. This retains native port order, including r=0. -/
def placementRelabeling {r n : ℕ} (p q : Placement r n) : Equiv.Perm (Fin n) :=
  ((portComplementEquiv p).symm.trans
    ((Equiv.refl (Fin r)).sumCongr
      ((offSiteFinEquiv p).trans (offSiteFinEquiv q).symm))).trans
    (portComplementEquiv q)

@[simp] theorem placementRelabeling_port {r n : ℕ} (p q : Placement r n) (i : Fin r) :
    placementRelabeling p q (p i) = q i := by
  have h : (portComplementEquiv p).symm (p i) = Sum.inl i :=
    (portComplementEquiv p).symm_apply_apply (Sum.inl i)
  simp [placementRelabeling, h]

theorem relabelPlacement_placementRelabeling {r n : ℕ} (p q : Placement r n) :
    relabelPlacement (placementRelabeling p q) p = q := by
  apply Function.Embedding.ext
  intro i
  exact placementRelabeling_port p q i

theorem matrix_commutes_product {α : Type*} [Fintype α]
    (A B X : Matrix α α ℂ) (hA : A * X = X * A) (hB : B * X = X * B) :
    (A * B) * X = X * (A * B) := by
  calc
    _ = A * (B * X) := mul_assoc _ _ _
    _ = A * (X * B) := by rw [hB]
    _ = (A * X) * B := (mul_assoc _ _ _).symm
    _ = _ := by rw [hA, mul_assoc]

/-- Symmetry transports a native commutator from one ordered placement to
any other, by the existing literal physical-conjugation theorem. -/
theorem symmetric_commutes_transport {r n t : ℕ} (p q : Placement r n)
    (U : QubitMatrix r) (X : SiteMatrix n t) (hs : SymmetricMatrix X)
    (hp : sitePlace p (replicated t U) * X = X * sitePlace p (replicated t U)) :
    sitePlace q (replicated t U) * X = X * sitePlace q (replicated t U) := by
  let σ := placementRelabeling p q
  have hperm := (symmetricMatrix_iff_permutations X).mp hs
  have hP := hperm σ
  have hPi : replicated t (physicalPermutation σ).conjTranspose * X =
      X * replicated t (physicalPermutation σ).conjTranspose := by
    have hmat : (physicalPermutation σ).conjTranspose = physicalPermutation σ⁻¹ := by
      simp only [physicalPermutation, permutationMatrix_conjTranspose]
      rfl
    rw [hmat]
    exact hperm σ⁻¹
  have hplace : replicated t (place p U) * X = X * replicated t (place p U) := by
    rw [replicated_place]
    exact hp
  have hc := matrix_commutes_product
    (replicated t (physicalPermutation σ) * replicated t (place p U))
    (replicated t (physicalPermutation σ).conjTranspose) X
    (matrix_commutes_product _ _ _ hP hplace) hPi
  have he : replicated t (physicalPermutation σ) * replicated t (place p U) *
      replicated t (physicalPermutation σ).conjTranspose = sitePlace q (replicated t U) := by
    rw [← replicated_mul, ← replicated_mul, place_relabelPlacement]
    rw [show relabelPlacement σ p = q from relabelPlacement_placementRelabeling p q]
    exact replicated_place q U
  rw [he] at hc
  exact hc

/-! ## Symmetric inputs have symmetric remaining-site coefficients -/

/-- A permutation of unused sites, fixing every ordered native port. -/
def liftComplementPermutation {r n : ℕ} (p : Placement r n)
    (ρ : Equiv.Perm (OffSite p)) : Equiv.Perm (Fin n) :=
  ((portComplementEquiv p).symm.trans
    ((Equiv.refl (Fin r)).sumCongr ρ)).trans (portComplementEquiv p)

@[simp] theorem liftComplementPermutation_port {r n : ℕ} (p : Placement r n)
    (ρ : Equiv.Perm (OffSite p)) (i : Fin r) :
    liftComplementPermutation p ρ (p i) = p i := by
  have h : (portComplementEquiv p).symm (p i) = Sum.inl i :=
    (portComplementEquiv p).symm_apply_apply (Sum.inl i)
  simp [liftComplementPermutation, h]

@[simp] theorem liftComplementPermutation_off {r n : ℕ} (p : Placement r n)
    (ρ : Equiv.Perm (OffSite p)) (w : OffSite p) :
    liftComplementPermutation p ρ w.val = (ρ w).val := by
  have h : (portComplementEquiv p).symm w.val = Sum.inr w :=
    (portComplementEquiv p).symm_apply_apply (Sum.inr w)
  simp [liftComplementPermutation, h]

theorem siteFill_liftComplementPermutation {r n t : ℕ} (p : Placement r n)
    (ρ : Equiv.Perm (OffSite p)) (u : SiteBits r t) (c : ComplementWords (t := t) p) :
    (fun i => siteFill p u c (liftComplementPermutation p ρ i)) =
      siteFill p u (fun w => c (ρ w)) := by
  classical
  funext w
  by_cases hw : w ∈ Set.range p
  · obtain ⟨i, rfl⟩ := hw
    simp only [liftComplementPermutation_port, siteFill_port]
  · let v : OffSite p := ⟨w, hw⟩
    change siteFill p u c (liftComplementPermutation p ρ v.val) =
      siteFill p u (fun j => c (ρ j)) v.val
    rw [liftComplementPermutation_off, siteFill_off, siteFill_off]

theorem localBlock_complementPermutation {r n t : ℕ} (p : Placement r n)
    (ρ : Equiv.Perm (OffSite p)) (X : SiteMatrix n t) (hs : SymmetricMatrix X)
    (c d : ComplementWords (t := t) p) :
    localBlock p X (fun w => c (ρ w)) (fun w => d (ρ w)) = localBlock p X c d := by
  ext u v
  have he := hs (liftComplementPermutation p ρ) (siteFill p u c) (siteFill p v d)
  simpa only [siteFill_liftComplementPermutation, localBlock] using he

theorem traceContraction_complementPermutation {r n t : ℕ} (p : Placement r n)
    (ρ : Equiv.Perm (OffSite p)) (C : SiteMatrix r t)
    (X : SiteMatrix n t) (hs : SymmetricMatrix X) (c d : ComplementWords (t := t) p) :
    traceContraction p C X (fun w => c (ρ w)) (fun w => d (ρ w)) =
      traceContraction p C X c d := by
  change tracePair C (localBlock p X _ _) = tracePair C (localBlock p X _ _)
  rw [localBlock_complementPermutation p ρ X hs]

/-! ## Canonical contractions of the finite native polynomial family -/

def complementWordsEquiv {r n t : ℕ} (p : Placement r n) :
    ComplementWords (t := t) p ≃ SiteBits (n - r) t where
  toFun c j := c ((offSiteFinEquiv p).symm j)
  invFun c j := c (offSiteFinEquiv p j)
  left_inv c := by funext j; simp
  right_inv c := by funext j; simp

/-- Reindexing a matrix is a concrete complex-linear equivalence. -/
def matrixReindexLinearEquiv {α β : Type*} (e : β ≃ α) :
    Matrix α α ℂ ≃ₗ[ℂ] Matrix β β ℂ where
  toFun := reindex e e
  invFun := reindex e.symm e.symm
  left_inv X := by ext y x; simp [reindex]
  right_inv X := by ext y x; simp [reindex]
  map_add' X Y := rfl
  map_smul' z X := rfl

@[simp] theorem matrixReindexLinearEquiv_apply {α β : Type*} (e : β ≃ α)
    (X : Matrix α α ℂ) (y x : β) : matrixReindexLinearEquiv e X y x = X (e y) (e x) := rfl

@[simp] theorem matrixReindexLinearEquiv_toLinearMap_apply {α β : Type*} (e : β ≃ α)
    (X : Matrix α α ℂ) (y x : β) :
    (matrixReindexLinearEquiv e).toLinearMap X y x = X (e y) (e x) := rfl

theorem reindexed_traceContraction_symmetric {r n t : ℕ} (p : Placement r n)
    (C : SiteMatrix r t) (X : SiteMatrix n t) (hs : SymmetricMatrix X) :
    SymmetricMatrix (matrixReindexLinearEquiv (complementWordsEquiv p).symm
      (traceContraction p C X)) := by
  intro σ y x
  let ρ : Equiv.Perm (OffSite p) :=
    ((offSiteFinEquiv p).trans σ).trans (offSiteFinEquiv p).symm
  have hc (v : SiteBits (n - r) t) :
      (complementWordsEquiv p).symm (fun i => v (σ i)) =
        fun w => (complementWordsEquiv p).symm v (ρ w) := by
    funext w
    simp [complementWordsEquiv, ρ]
  change traceContraction p C X
    ((complementWordsEquiv p).symm (fun i => y (σ i)))
    ((complementWordsEquiv p).symm (fun i => x (σ i))) = _
  rw [hc y, hc x]
  exact traceContraction_complementPermutation p ρ C X hs _ _

/-- For degree r≤n, contract on the first r ordered sites and identify the
complement with n-r sites. For degree r>n, this is literally the zero map. -/
def nativeContraction (G : GateLibrary) (n t : ℕ) (e : EquationIndex G t) :
    SiteMatrix n t →ₗ[ℂ] SiteMatrix (n - G.arity e.1) t := by
  classical
  exact if h : G.arity e.1 ≤ n then
    (matrixReindexLinearEquiv (complementWordsEquiv
      (t := t) (initialPlacement h)).symm).toLinearMap.comp
      (coordinateContraction (initialPlacement h) (replicated t (G.matrix e.1)) e.2.1 e.2.2)
  else 0

@[simp] theorem nativeContraction_of_lt (G : GateLibrary) (n t : ℕ)
    (e : EquationIndex G t) (h : n < G.arity e.1) : nativeContraction G n t e = 0 := by
  simp [nativeContraction, Nat.not_le.mpr h]

theorem nativeContraction_symmetric (G : GateLibrary) (n t : ℕ)
    (e : EquationIndex G t) (X : SiteMatrix n t) (hs : SymmetricMatrix X) :
    SymmetricMatrix (nativeContraction G n t e X) := by
  classical
  by_cases h : G.arity e.1 ≤ n
  · simpa only [nativeContraction, dif_pos h, LinearMap.comp_apply,
      coordinateContraction, LinearEquiv.coe_coe] using
      reindexed_traceContraction_symmetric (initialPlacement h)
        (entryProbe e.2.2 e.2.1 * replicated t (G.matrix e.1) -
          replicated t (G.matrix e.1) * entryProbe e.2.2 e.2.1) X hs
  · simp only [nativeContraction, dif_neg h, LinearMap.zero_apply]
    intro σ y x
    rfl

/-- The contraction genuinely maps symmetric coefficient spaces to symmetric
coefficient spaces, without replacing a nonsymmetric result by its average. -/
def symmetricNativeContraction (G : GateLibrary) (n t : ℕ) (e : EquationIndex G t) :
    symmetricMatrices n t →ₗ[ℂ] symmetricMatrices (n - G.arity e.1) t where
  toFun X := ⟨nativeContraction G n t e X,
    nativeContraction_symmetric G n t e X X.property⟩
  map_add' X Y := by
    apply Subtype.ext
    exact (nativeContraction G n t e).map_add X Y
  map_smul' z X := by
    apply Subtype.ext
    exact (nativeContraction G n t e).map_smul z X

def NativeContractionsVanish (G : GateLibrary) (n t : ℕ) (X : SiteMatrix n t) : Prop :=
  ∀ e : EquationIndex G t, nativeContraction G n t e X = 0

theorem nativeContractionsVanish_iff_initial (G : GateLibrary) (n t : ℕ)
    (X : SiteMatrix n t) : NativeContractionsVanish G n t X ↔
      ∀ (g : Fin G.size) (h : G.arity g ≤ n),
        sitePlace (initialPlacement h) (replicated t (G.matrix g)) * X =
          X * sitePlace (initialPlacement h) (replicated t (G.matrix g)) := by
  classical
  constructor
  · intro h g hn
    apply (coordinateContractions_zero_iff (initialPlacement hn) _ X).mp
    intro y x
    ext c d
    have he := congrArg (fun M : SiteMatrix (n - G.arity g) t =>
      M (complementWordsEquiv (initialPlacement hn) c)
        (complementWordsEquiv (initialPlacement hn) d)) (h ⟨g, y, x⟩)
    simpa [nativeContraction, hn, matrixReindexLinearEquiv_toLinearMap_apply, matrixReindexLinearEquiv_apply, reindex] using he
  · intro h e
    by_cases hn : G.arity e.1 ≤ n
    · have hc := (coordinateContractions_zero_iff (initialPlacement hn)
        (replicated t (G.matrix e.1)) X).mpr (h e.1 hn) e.2.1 e.2.2
      simp [nativeContraction, hn, hc]
    · simp [nativeContraction, hn]

/-- Exact finite contraction criterion at EACH width, including width zero.
The general tensor X carries no nonzero, unitary, positive, or invertible
premise. Physical permutations are included in the actual width group. -/
theorem symmetric_nativeContractions_iff_commutant (G : GateLibrary) (n t : ℕ)
    (X : SiteMatrix n t) :
    (SymmetricMatrix X ∧ NativeContractionsVanish G n t X) ↔
      CommutesWithReplicatedWidthGroup G n t X := by
  rw [commutesWithReplicatedWidthGroup_iff_generators]
  constructor
  · rintro ⟨hs, hc⟩
    refine ⟨?_, (symmetricMatrix_iff_permutations X).mp hs⟩
    intro a
    have hn : G.arity a.gate ≤ n := by
      simpa using Fintype.card_le_of_injective a.placement a.placement.injective
    have hp := (nativeContractionsVanish_iff_initial G n t X).mp hc a.gate hn
    change replicated t (place a.placement (G.matrix a.gate)) * X =
      X * replicated t (place a.placement (G.matrix a.gate))
    rw [replicated_place]
    exact symmetric_commutes_transport (initialPlacement hn) a.placement
      (G.matrix a.gate) X hs hp
  · rintro ⟨hnative, hperm⟩
    refine ⟨(symmetricMatrix_iff_permutations X).mpr hperm, ?_⟩
    apply (nativeContractionsVanish_iff_initial G n t X).mpr
    intro g hn
    have he := hnative (⟨g, initialPlacement hn⟩ : GateApplication G n)
    simpa only [GateApplication.matrix, replicated_place] using he

def actualWidthCommutant (G : GateLibrary) (n t : ℕ) : Submodule ℂ (SiteMatrix n t) where
  carrier := Set.ofPred (CommutesWithReplicatedWidthGroup G n t)
  zero_mem' := by intro u hu; simp
  add_mem' := by
    intro X Y hX hY u hu
    simp only [mul_add, add_mul, hX u hu, hY u hu]
  smul_mem' := by
    intro z X hX u hu
    rw [mul_smul_comm, smul_mul_assoc, hX u hu]

/-- An equality of actual subspaces: the symmetric space intersected with
the kernels of the finite native contraction family is the actual commutant.
The bosonic normalization adapter is deliberately NOT claimed here. -/
theorem native_contraction_kernel_intersection (G : GateLibrary) (n t : ℕ) :
    symmetricMatrices n t ⊓
      (⨅ e : EquationIndex G t, LinearMap.ker (nativeContraction G n t e)) =
        actualWidthCommutant G n t := by
  ext X
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  exact symmetric_nativeContractions_iff_commutant G n t X

/-! ## The contraction is tied to the actual native polynomial -/

theorem localBlock_homogeneous {r n t : ℕ} (p : Placement r n)
    (A : LocalMatrix t) (c d : ComplementWords (t := t) p) (u v : SiteBits r t) :
    localBlock p (homogeneous A n) c d u v =
      homogeneous A r u v * complementTensor p A c d := by
  unfold localBlock
  rw [homogeneous_split p A]
  change pairTensor (homogeneous A r) (complementTensor p A)
    (placementSplit p (siteFill p u c)) (placementSplit p (siteFill p v d)) = _
  rw [placementSplit_siteFill, placementSplit_siteFill]
  rfl

theorem traceContraction_homogeneous {r n t : ℕ} (p : Placement r n)
    (C : SiteMatrix r t) (A : LocalMatrix t) (c d : ComplementWords (t := t) p) :
    traceContraction p C (homogeneous A n) c d =
      tracePair C (homogeneous A r) * complementTensor p A c d := by
  change (∑ i, ∑ j, C i j * localBlock p (homogeneous A n) c d j i) = _
  simp only [localBlock_homogeneous, tracePair, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- On pure powers the contraction coefficient is precisely the evaluation
of the previously defined scalar native commutator polynomial. -/
theorem coordinateContraction_homogeneous (G : GateLibrary) (t : ℕ)
    (e : EquationIndex G t) {n : ℕ} (p : Placement (G.arity e.1) n)
    (A : LocalMatrix t) (c d : ComplementWords (t := t) p) :
    coordinateContraction p (replicated t (G.matrix e.1)) e.2.1 e.2.2
        (homogeneous A n) c d = tensorEquation G t e A * complementTensor p A c d := by
  unfold coordinateContraction
  rw [traceContraction_homogeneous, tracePair_commutator, tracePair_entryProbe]
  rfl

theorem complementTensor_reindex {r n t : ℕ} (p : Placement r n)
    (A : LocalMatrix t) (y x : SiteBits (n - r) t) :
    complementTensor p A ((complementWordsEquiv p).symm y)
      ((complementWordsEquiv p).symm x) = homogeneous A (n - r) y x := by
  change (∏ w : OffSite p, A (y (offSiteFinEquiv p w)) (x (offSiteFinEquiv p w))) =
    ∏ i : Fin (n - r), A (y i) (x i)
  exact prod_equiv (offSiteFinEquiv p) (fun i => A (y i) (x i))

/-- The UNNORMALIZED annihilation formula. This is proved for arbitrary A;
there is no unit-vector, invertibility, or positivity assumption. -/
theorem nativeContraction_homogeneous (G : GateLibrary) (n t : ℕ)
    (e : EquationIndex G t) (h : G.arity e.1 ≤ n) (A : LocalMatrix t) :
    nativeContraction G n t e (homogeneous A n) =
      tensorEquation G t e A • homogeneous A (n - G.arity e.1) := by
  ext y x
  simp only [nativeContraction, dif_pos h, LinearMap.comp_apply,
    matrixReindexLinearEquiv_toLinearMap_apply, matrixReindexLinearEquiv_apply, reindex,
    Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [coordinateContraction_homogeneous, complementTensor_reindex]

/-- The same formula with the actual `MvPolynomial`, not a replacement
polynomial system or a zero-classification hypothesis. -/
theorem nativeContraction_homogeneous_polynomial (G : GateLibrary) (n t : ℕ)
    (e : EquationIndex G t) (h : G.arity e.1 ≤ n) (A : LocalMatrix t) :
    nativeContraction G n t e (homogeneous A n) =
      MvPolynomial.eval (fun b : Bits t × Bits t => A b.1 b.2)
        (tensorEquationPolynomial G t e) • homogeneous A (n - G.arity e.1) := by
  rw [eval_tensorEquationPolynomial]
  exact nativeContraction_homogeneous G n t e h A

end

end AdditiveDichotomyRebuild.SymmetricCommutantContractions
