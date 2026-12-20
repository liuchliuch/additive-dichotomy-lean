import AdditiveDichotomyRebuild.TwoReplicaUnitaryRigidity
import AdditiveDichotomyRebuild.InvertibleUnarySolutions

/-!
# Marginals of two-replica projector solutions

Taking either partial trace of a two-replica solution gives a unary solution.
For an orthogonal projector, positivity and the kernel of each marginal
constrain its range. A singular marginal forces rank at most two.

When the projective tower is finite and no common monomial frame exists,
both marginals of a rank-three projector solution are scalar. In rank two,
if a projector has identity partial trace, all `2 × 2` minors of the
correlation matrix of its centered form vanish.
-/

namespace AdditiveDichotomyRebuild.SingularTensorProjectors

open GateSemantics TensorMonomialReflection TensorFrameReflection
open ReplicaTensorEquations SingularUnarySolutions HomogeneousRayReflection
open TwoReplicaUnitaryRigidity InvertibleUnarySolutions
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ## Unnormalized partial trace on actual finite product coordinates -/

/-- Trace the second factor. There is no hidden dimension normalization. -/
def partialTrace {α β : Type*} [Fintype β]
    (X : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun i j => ∑ b, X (i, b) (j, b)

/-- Reverse the two actual factor coordinates, without complex conjugation. -/
def swapMatrix {α β : Type*} (X : Matrix (α × β) (α × β) ℂ) :
    Matrix (β × α) (β × α) ℂ :=
  reindex (Equiv.prodComm β α) (Equiv.prodComm β α) X

def secondPartialTrace {α β : Type*} [Fintype α]
    (X : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  partialTrace (swapMatrix X)

@[simp] theorem swapMatrix_apply {α β : Type*}
    (X : Matrix (α × β) (α × β) ℂ) (i j : β × α) :
    swapMatrix X i j = X (i.2, i.1) (j.2, j.1) := rfl

@[simp] theorem swapMatrix_swapMatrix {α β : Type*}
    (X : Matrix (α × β) (α × β) ℂ) :
    swapMatrix (swapMatrix X) = X := by
  ext i j
  rfl

theorem swapMatrix_mul {α β : Type*} [Fintype α] [Fintype β]
    (X Y : Matrix (α × β) (α × β) ℂ) :
    swapMatrix (X * Y) = swapMatrix X * swapMatrix Y :=
  reindex_mul _ _ _ _ _

@[simp] theorem swapMatrix_adjoint {α β : Type*}
    (X : Matrix (α × β) (α × β) ℂ) :
    swapMatrix X.conjTranspose = (swapMatrix X).conjTranspose := by
  ext i j
  rfl

@[simp] theorem swapMatrix_pairTensor {α β : Type*}
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    swapMatrix (ReplicaTensorEquations.pairTensor A B) =
      ReplicaTensorEquations.pairTensor B A := by
  ext i j
  exact mul_comm _ _

@[simp] theorem partialTrace_add {α β : Type*} [Fintype β]
    (X Y : Matrix (α × β) (α × β) ℂ) :
    partialTrace (X + Y) = partialTrace X + partialTrace Y := by
  ext i j
  simp [partialTrace, Finset.sum_add_distrib]

@[simp] theorem partialTrace_sub {α β : Type*} [Fintype β]
    (X Y : Matrix (α × β) (α × β) ℂ) :
    partialTrace (X - Y) = partialTrace X - partialTrace Y := by
  ext i j
  simp [partialTrace, Finset.sum_sub_distrib]

@[simp] theorem partialTrace_smul {α β : Type*} [Fintype β]
    (z : ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    partialTrace (z • X) = z • partialTrace X := by
  ext i j
  simp [partialTrace, Finset.mul_sum]

@[simp] theorem partialTrace_zero {α β : Type*} [Fintype β] :
    partialTrace (0 : Matrix (α × β) (α × β) ℂ) = 0 := by
  ext i j
  simp [partialTrace]

@[simp] theorem partialTrace_adjoint {α β : Type*} [Fintype β]
    (X : Matrix (α × β) (α × β) ℂ) :
    partialTrace X.conjTranspose = (partialTrace X).conjTranspose := by
  ext i j
  simp [partialTrace, Matrix.conjTranspose_apply]

theorem trace_partialTrace {α β : Type*} [Fintype α] [Fintype β]
    (X : Matrix (α × β) (α × β) ℂ) :
    Matrix.trace (partialTrace X) = Matrix.trace X := by
  simp only [Matrix.trace, Matrix.diag, partialTrace, Fintype.sum_prod_type]

theorem partialTrace_pairTensor {α β : Type*} [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    partialTrace (ReplicaTensorEquations.pairTensor A B) = Matrix.trace B • A := by
  ext i j
  simp [partialTrace, ReplicaTensorEquations.pairTensor, Matrix.trace,
    Finset.mul_sum, mul_comm]

theorem partialTrace_first_left {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (A : Matrix α α ℂ)
    (X : Matrix (α × β) (α × β) ℂ) :
    partialTrace (ReplicaTensorEquations.pairTensor A (1 : Matrix β β ℂ) * X) =
      A * partialTrace X := by
  classical
  ext i j
  simp only [partialTrace, Matrix.mul_apply, ReplicaTensorEquations.pairTensor,
    Fintype.sum_prod_type, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Fintype.sum_ite_eq', Fintype.sum_ite_eq]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem partialTrace_first_right {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (A : Matrix α α ℂ)
    (X : Matrix (α × β) (α × β) ℂ) :
    partialTrace (X * ReplicaTensorEquations.pairTensor A (1 : Matrix β β ℂ)) =
      partialTrace X * A := by
  classical
  ext i j
  simp only [partialTrace, Matrix.mul_apply, ReplicaTensorEquations.pairTensor,
    Fintype.sum_prod_type, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq, Fintype.sum_ite_eq']
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

/-- Cyclicity is valid only in the factor being traced. -/
theorem partialTrace_second_cyclic {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (B : Matrix β β ℂ)
    (X : Matrix (α × β) (α × β) ℂ) :
    partialTrace (ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) B * X) =
      partialTrace (X * ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) B) := by
  classical
  ext i j
  simp only [partialTrace, Matrix.mul_apply, ReplicaTensorEquations.pairTensor,
    Fintype.sum_prod_type, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq', Fintype.sum_ite_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  ring

theorem pairTensor_adjoint_general {α β : Type*}
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (ReplicaTensorEquations.pairTensor A B).conjTranspose =
      ReplicaTensorEquations.pairTensor A.conjTranspose B.conjTranspose := by
  ext i j
  simp [ReplicaTensorEquations.pairTensor, Matrix.conjTranspose_apply,
    star_mul, mul_comm]

theorem pairTensor_one_general {α β : Type*} [DecidableEq α] [DecidableEq β] :
    ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) = 1 := by
  ext i j
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [ReplicaTensorEquations.pairTensor, Matrix.one_apply, hij, hab,
      Prod.mk.injEq]

theorem partialTrace_second_conjugation {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {V : Matrix β β ℂ}
    (hV : IsUnitary V) (X : Matrix (α × β) (α × β) ℂ) :
    partialTrace (ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) V * X *
      ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) V.conjTranspose) =
      partialTrace X := by
  rw [mul_assoc, partialTrace_second_cyclic, mul_assoc,
    ← ReplicaTensorEquations.pairTensor_mul, hV.1, one_mul,
    pairTensor_one_general, mul_one]

/-- The other conjugating factor need not be unitary. -/
theorem partialTrace_conjugation {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (U : Matrix α α ℂ)
    {V : Matrix β β ℂ} (hV : IsUnitary V)
    (X : Matrix (α × β) (α × β) ℂ) :
    partialTrace (ReplicaTensorEquations.pairTensor U V * X *
      (ReplicaTensorEquations.pairTensor U V).conjTranspose) =
      U * partialTrace X * U.conjTranspose := by
  have hl : ReplicaTensorEquations.pairTensor U V =
      ReplicaTensorEquations.pairTensor U (1 : Matrix β β ℂ) *
      ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) V := by
    rw [← ReplicaTensorEquations.pairTensor_mul, mul_one, one_mul]
  have hr : (ReplicaTensorEquations.pairTensor U V).conjTranspose =
      ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) V.conjTranspose *
      ReplicaTensorEquations.pairTensor U.conjTranspose (1 : Matrix β β ℂ) := by
    rw [pairTensor_adjoint_general, ← ReplicaTensorEquations.pairTensor_mul,
      one_mul, mul_one]
  rw [hr, hl]
  have he :
      (ReplicaTensorEquations.pairTensor U (1 : Matrix β β ℂ) *
        ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) V) * X *
        (ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) V.conjTranspose *
          ReplicaTensorEquations.pairTensor U.conjTranspose (1 : Matrix β β ℂ)) =
      ReplicaTensorEquations.pairTensor U (1 : Matrix β β ℂ) *
        (ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) V * X *
          ReplicaTensorEquations.pairTensor (1 : Matrix α α ℂ) V.conjTranspose) *
        ReplicaTensorEquations.pairTensor U.conjTranspose (1 : Matrix β β ℂ) := by
    simp only [mul_assoc]
  rw [he, partialTrace_first_right, partialTrace_first_left,
    partialTrace_second_conjugation hV]

theorem partialTrace_commutes {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {U : Matrix α α ℂ} {V : Matrix β β ℂ}
    (hU : IsUnitary U) (hV : IsUnitary V)
    {X : Matrix (α × β) (α × β) ℂ}
    (hX : ReplicaTensorEquations.pairTensor U V * X =
      X * ReplicaTensorEquations.pairTensor U V) :
    U * partialTrace X = partialTrace X * U := by
  have hunit : ReplicaTensorEquations.pairTensor U V *
      (ReplicaTensorEquations.pairTensor U V).conjTranspose = 1 := by
    rw [pairTensor_adjoint_general, ← ReplicaTensorEquations.pairTensor_mul,
      hU.2, hV.2, pairTensor_one_general]
  have hconj : ReplicaTensorEquations.pairTensor U V * X *
      (ReplicaTensorEquations.pairTensor U V).conjTranspose = X := by
    rw [hX, mul_assoc, hunit, mul_one]
  have he := congrArg partialTrace hconj
  rw [partialTrace_conjugation U hV] at he
  have hh := congrArg (fun Y => Y * U) he
  simpa only [mul_assoc, hU.1, mul_one] using hh

/-! ## Native two-replica equations imply the literal unary equations -/

/-- The two entire replicas are grouped, retaining every ordered site. -/
def pairSitesEquiv (n : ℕ) : SiteBits n 2 ≃ Bits n × Bits n where
  toFun x := (fun i => x i 0, fun i => x i 1)
  invFun x := fun i => ![x.1 i, x.2 i]
  left_inv x := by
    funext i a
    fin_cases a <;> rfl
  right_inv x := by
    cases x
    rfl

def replicaHomogeneous (P : PairMatrix) (n : ℕ) :
    Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ :=
  fun y x => ∏ i : Fin n, P (y.1 i, y.2 i) (x.1 i, x.2 i)

theorem replicated_pair_bridge {n : ℕ} (U : QubitMatrix n) :
    replicated 2 U = reindex (pairSitesEquiv n) (pairSitesEquiv n)
      (ReplicaTensorEquations.pairTensor U U) := by
  ext y x
  simp [replicated_apply, Fin.prod_univ_two, pairSitesEquiv, reindex,
    ReplicaTensorEquations.pairTensor]

theorem homogeneous_pair_bridge (P : PairMatrix) (n : ℕ) :
    homogeneous (encodePairMatrix P) n =
      reindex (pairSitesEquiv n) (pairSitesEquiv n) (replicaHomogeneous P n) := by
  ext y x
  rfl

theorem nativeTensorEquations_pair_iff (G : GateLibrary) (P : PairMatrix) :
    NativeTensorEquations G 2 (encodePairMatrix P) ↔
      ∀ g, ReplicaTensorEquations.pairTensor (G.matrix g) (G.matrix g) *
          replicaHomogeneous P (G.arity g) =
        replicaHomogeneous P (G.arity g) *
          ReplicaTensorEquations.pairTensor (G.matrix g) (G.matrix g) := by
  constructor
  · intro h g
    have he := h g
    rw [replicated_pair_bridge, homogeneous_pair_bridge,
      ← reindex_mul, ← reindex_mul] at he
    exact reindex_injective (pairSitesEquiv _) (pairSitesEquiv _) he
  · intro h g
    rw [replicated_pair_bridge, homogeneous_pair_bridge,
      ← reindex_mul, ← reindex_mul, h g]

theorem partialTrace_replicaHomogeneous (P : PairMatrix) (n : ℕ) :
    partialTrace (replicaHomogeneous P n) = tensorPower (partialTrace P) n := by
  ext y x
  change (∑ b : Fin n → Bit, ∏ i : Fin n, P (y i, b i) (x i, b i)) =
    ∏ i : Fin n, ∑ b : Bit, P (y i, b) (x i, b)
  rw [Fintype.prod_sum]

/-- Neither Hermitianity, positivity, rank, nor residual geometry is needed. -/
theorem nativeTensorEquations_partialTrace {G : GateLibrary} {P : PairMatrix}
    (hP : NativeTensorEquations G 2 (encodePairMatrix P)) :
    NativeTensorEquations G 1 (encodeUnaryMatrix (partialTrace P)) := by
  rw [nativeTensorEquations_encode_iff]
  intro g
  have he := (nativeTensorEquations_pair_iff G P).mp hP g
  have hm := partialTrace_commutes (G.unitary g) (G.unitary g) he
  simpa only [partialTrace_replicaHomogeneous] using hm

theorem replicaHomogeneous_swap (P : PairMatrix) (n : ℕ) :
    replicaHomogeneous (swapMatrix P) n = swapMatrix (replicaHomogeneous P n) := by
  ext y x
  rfl

theorem nativeTensorEquations_swap {G : GateLibrary} {P : PairMatrix}
    (hP : NativeTensorEquations G 2 (encodePairMatrix P)) :
    NativeTensorEquations G 2 (encodePairMatrix (swapMatrix P)) := by
  rw [nativeTensorEquations_pair_iff]
  intro g
  have he := congrArg swapMatrix ((nativeTensorEquations_pair_iff G P).mp hP g)
  simpa only [swapMatrix_mul, swapMatrix_pairTensor, ← replicaHomogeneous_swap] using he

theorem nativeTensorEquations_secondPartialTrace {G : GateLibrary} {P : PairMatrix}
    (hP : NativeTensorEquations G 2 (encodePairMatrix P)) :
    NativeTensorEquations G 1 (encodeUnaryMatrix (secondPartialTrace P)) :=
  nativeTensorEquations_partialTrace (nativeTensorEquations_swap hP)

/-! ## Positivity and actual kernel support derived from projectors -/

def OrthogonalProjector {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) : Prop :=
  P.conjTranspose = P ∧ P * P = P

/-- Concrete positivity in the standard complex coordinate inner product. -/
def PositiveSemidefinite {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
  A.conjTranspose = A ∧ ∀ x, 0 ≤ (hermitianPair x (A.mulVec x)).re

def stateNormSq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ :=
  ∑ i, ((x i).re ^ 2 + (x i).im ^ 2)

theorem hermitianPair_self_re {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    (hermitianPair x x).re = stateNormSq x := by
  simp only [hermitianPair, stateNormSq, Complex.re_sum, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem stateNormSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    0 ≤ stateNormSq x :=
  Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem stateNormSq_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    stateNormSq x = 0 ↔ x = 0 := by
  classical
  constructor
  · intro h
    funext i
    have hi : (x i).re ^ 2 + (x i).im ^ 2 ≤ stateNormSq x :=
      Finset.single_le_sum (fun j _ =>
        add_nonneg (sq_nonneg (x j).re) (sq_nonneg (x j).im)) (Finset.mem_univ i)
    rw [h] at hi
    apply Complex.ext <;> simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im]
    · nlinarith [sq_nonneg (x i).im]
    · nlinarith [sq_nonneg (x i).re]
  · rintro rfl
    simp [stateNormSq]

theorem projector_quadratic {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hP : OrthogonalProjector P) (x : ι → ℂ) :
    hermitianPair x (P.mulVec x) = hermitianPair (P.mulVec x) (P.mulVec x) := by
  rw [← hermitianPair_adjoint, Matrix.mulVec_mulVec, hP.1, hP.2]

theorem projector_positive {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hP : OrthogonalProjector P) : PositiveSemidefinite P := by
  refine ⟨hP.1, fun x => ?_⟩
  rw [projector_quadratic hP, hermitianPair_self_re]
  exact stateNormSq_nonneg _

def fiberState {α β : Type*} [DecidableEq β] (x : α → ℂ) (b : β) : α × β → ℂ :=
  fun z => if z.2 = b then x z.1 else 0

theorem mulVec_fiberState {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (P : Matrix (α × β) (α × β) ℂ)
    (x : α → ℂ) (b : β) (z : α × β) :
    P.mulVec (fiberState x b) z = ∑ j, P z (j, b) * x j := by
  simp [Matrix.mulVec, dotProduct, fiberState, Fintype.sum_prod_type]

theorem hermitianPair_fiberState {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (x : α → ℂ) (b : β) (y : α × β → ℂ) :
    hermitianPair (fiberState x b) y = ∑ i, star (x i) * y (i, b) := by
  simp [hermitianPair, fiberState, Fintype.sum_prod_type, apply_ite, ite_mul]

theorem partialTrace_quadratic {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (P : Matrix (α × β) (α × β) ℂ) (x : α → ℂ) :
    hermitianPair x ((partialTrace P).mulVec x) =
      ∑ b, hermitianPair (fiberState x b) (P.mulVec (fiberState x b)) := by
  simp only [hermitianPair_fiberState, mulVec_fiberState]
  simp only [hermitianPair, Matrix.mulVec, dotProduct, partialTrace,
    Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ i, ∑ j, ∑ b, star (x i) * (P (i, b) (j, b) * x j)) =
        ∑ i, ∑ b, ∑ j, star (x i) * (P (i, b) (j, b) * x j) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ b, ∑ i, ∑ j, star (x i) * (P (i, b) (j, b) * x j) :=
      Finset.sum_comm

/-- Partial trace is positive because each summand is an actual quadratic form. -/
theorem partialTrace_positive {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {P : Matrix (α × β) (α × β) ℂ}
    (hP : PositiveSemidefinite P) : PositiveSemidefinite (partialTrace P) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [← partialTrace_adjoint, hP.1]
  · rw [partialTrace_quadratic, Complex.re_sum]
    exact Finset.sum_nonneg (fun b _ => hP.2 (fiberState x b))

/-- A zero marginal quadratic form forces every corresponding fiber to
be annihilated. This is the positivity step in the manuscript, proved
without assuming a support, range, or Schmidt-decomposition certificate. -/
theorem projector_kills_fibers_of_marginal_kernel
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {P : Matrix (α × β) (α × β) ℂ} (hP : OrthogonalProjector P)
    {x : α → ℂ} (hx : (partialTrace P).mulVec x = 0) (b : β) :
    P.mulVec (fiberState x b) = 0 := by
  classical
  have he := congrArg Complex.re (partialTrace_quadratic P x)
  have hleft : hermitianPair x ((partialTrace P).mulVec x) = 0 := by
    rw [hx]
    simp [hermitianPair]
  rw [hleft, Complex.zero_re] at he
  have hsum : (∑ c, stateNormSq (P.mulVec (fiberState x c))) = 0 := by
    simpa only [Complex.re_sum, projector_quadratic hP, hermitianPair_self_re] using he.symm
  apply (stateNormSq_eq_zero_iff _).mp
  have hb : stateNormSq (P.mulVec (fiberState x b)) ≤
      ∑ c, stateNormSq (P.mulVec (fiberState x c)) :=
    Finset.single_le_sum (fun c _ =>
      stateNormSq_nonneg (P.mulVec (fiberState x c))) (Finset.mem_univ b)
  exact le_antisymm (hsum ▸ hb) (stateNormSq_nonneg _)

theorem projector_swap {α β : Type*} [Fintype α] [Fintype β]
    {P : Matrix (α × β) (α × β) ℂ} (hP : OrthogonalProjector P) :
    OrthogonalProjector (swapMatrix P) := by
  constructor
  · rw [← swapMatrix_adjoint, hP.1]
  · rw [← swapMatrix_mul, hP.2]

theorem projector_marginals_positive {P : PairMatrix} (hP : OrthogonalProjector P) :
    PositiveSemidefinite (partialTrace P) ∧ PositiveSemidefinite (secondPartialTrace P) :=
  ⟨partialTrace_positive (projector_positive hP),
    partialTrace_positive (projector_positive (projector_swap hP))⟩

theorem projector_trace_pos {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hP : OrthogonalProjector P)
    (hP0 : P ≠ 0) : 0 < (Matrix.trace P).re := by
  classical
  have he : (Matrix.trace P).re = ∑ j, stateNormSq (fun i => P i j) := by
    calc
      (Matrix.trace P).re = (Matrix.trace (P.conjTranspose * P)).re := by
        rw [hP.1, hP.2]
      _ = _ := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Complex.re_sum, stateNormSq,
          Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        ring
  obtain ⟨i, j, hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hP0 (Matrix.ext hn)
  have hc0 : (fun i => P i j) ≠ 0 := fun hz => hij (congrFun hz i)
  have hc : 0 < stateNormSq (fun i => P i j) :=
    lt_of_le_of_ne (stateNormSq_nonneg _) (Ne.symm
      (fun hz => hc0 ((stateNormSq_eq_zero_iff _).mp hz)))
  rw [he]
  exact hc.trans_le (Finset.single_le_sum
    (fun k _ => stateNormSq_nonneg (fun i => P i k)) (Finset.mem_univ j))

theorem projector_partialTrace_ne_zero {P : PairMatrix}
    (hP : OrthogonalProjector P) (hP0 : P ≠ 0) : partialTrace P ≠ 0 := by
  intro hz
  have hp := projector_trace_pos hP hP0
  rw [← trace_partialTrace P, hz] at hp
  simpa using hp

/-! ## Full-rank marginals are positive scalars under the actual residual hypotheses -/

/-- A 2-by-2 square that is scalar has scalar base if the trace is nonzero.
The Hermitian and positivity input will be supplied by the actual marginal. -/
theorem unary_scalar_of_scalar_square {A : UnaryMatrix} {z : ℂ}
    (hsq : A * A = z • (1 : UnaryMatrix)) (ht : Matrix.trace A ≠ 0) :
    A = A 0 0 • (1 : UnaryMatrix) := by
  have ht' : A 0 0 + A 1 1 ≠ 0 := by
    simpa only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using ht
  have h00 := congrArg (fun M : UnaryMatrix => M 0 0) hsq
  have h01 := congrArg (fun M : UnaryMatrix => M 0 1) hsq
  have h10 := congrArg (fun M : UnaryMatrix => M 1 0) hsq
  have h11 := congrArg (fun M : UnaryMatrix => M 1 1) hsq
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
  have hd : (A 0 0 + A 1 1) * (A 0 0 - A 1 1) = 0 := by
    linear_combination h00 - h11
  have heq : A 0 0 = A 1 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left ht')
  have hu : A 0 1 = 0 := by
    apply (mul_eq_zero.mp (show (A 0 0 + A 1 1) * A 0 1 = 0 by
      linear_combination h01)).resolve_left ht'
  have hl : A 1 0 = 0 := by
    apply (mul_eq_zero.mp (show (A 0 0 + A 1 1) * A 1 0 = 0 by
      linear_combination h10)).resolve_left ht'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, hu, hl, heq]

theorem unary_positive_scalar_of_scalar_square {A : UnaryMatrix} {z : ℂ}
    (hA : A.conjTranspose = A) (hsq : A * A = z • (1 : UnaryMatrix))
    (htpos : 0 < (Matrix.trace A).re) :
    ∃ c : ℝ, 0 < c ∧ A = (c : ℂ) • (1 : UnaryMatrix) := by
  have ht : Matrix.trace A ≠ 0 := by
    intro h
    rw [h] at htpos
    exact (lt_irrefl (0 : ℝ)) htpos
  have hscalar := unary_scalar_of_scalar_square hsq ht
  have hreal : star (A 0 0) = A 0 0 := congrArg (fun M : UnaryMatrix => M 0 0) hA
  have him : (A 0 0).im = 0 := by
    have hi := congrArg Complex.im hreal
    simp only [Complex.star_def, Complex.conj_im] at hi
    linarith
  have hcoe : ((A 0 0).re : ℂ) = A 0 0 := by
    apply Complex.ext <;> simp [him]
  refine ⟨(A 0 0).re, ?_, ?_⟩
  · have htpos' := htpos
    rw [hscalar] at htpos'
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, ite_true, mul_one, Complex.add_re] at htpos'
    linarith
  · simpa only [hcoe] using hscalar

/-- This is a consequence of the residual hypotheses, not a new marginal oracle. -/
theorem residual_invertible_partialTrace_scalar {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) {P : PairMatrix}
    (hP : OrthogonalProjector P) (hP0 : P ≠ 0)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix P))
    (hunit : IsUnit (partialTrace P)) :
    ∃ c : ℝ, 0 < c ∧ partialTrace P = (c : ℂ) • (1 : UnaryMatrix) := by
  let A := partialTrace P
  have hA : A.conjTranspose = A := (projector_marginals_positive hP).1.1
  have hAe : (encodeUnaryMatrix A).conjTranspose = encodeUnaryMatrix A := by
    change (reindex bitsOneEquiv bitsOneEquiv A).conjTranspose =
      reindex bitsOneEquiv bitsOneEquiv A
    rw [← reindex_conjTranspose, hA]
  obtain ⟨ρ, hρ, hgram⟩ := gram_eq_positive_scalar
    (noUnaryConservation_of_not_monomial hf hm)
    ((reindex_isUnit_iff bitsOneEquiv A).mpr hunit)
    (nativeTensorEquations_partialTrace hsol)
  simp only [encodeUnaryMatrix] at hAe
  rw [hAe] at hgram
  have hsq : A * A = (ρ : ℂ) • (1 : UnaryMatrix) := by
    apply reindex_injective bitsOneEquiv bitsOneEquiv
    have hs : reindex bitsOneEquiv bitsOneEquiv ((ρ : ℂ) • (1 : UnaryMatrix)) =
        (ρ : ℂ) • (1 : LocalMatrix 1) := by
      change (ρ : ℂ) • reindex bitsOneEquiv bitsOneEquiv (1 : UnaryMatrix) = _
      rw [reindex_one]
    rw [reindex_mul bitsOneEquiv bitsOneEquiv bitsOneEquiv, hs]
    exact hgram
  have htpos : 0 < (Matrix.trace A).re := by
    change 0 < (Matrix.trace (partialTrace P)).re
    rw [trace_partialTrace]
    exact projector_trace_pos hP hP0
  exact unary_positive_scalar_of_scalar_square hA hsq htpos

/-! ## Actual common homogeneous eigenrays from singular marginals -/

theorem singular_partialTrace_common_rays {G : GateLibrary} {P : PairMatrix}
    (hP : OrthogonalProjector P) (hP0 : P ≠ 0)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix P))
    (hunit : ¬ IsUnit (partialTrace P)) :
    ∃ c : ℂ, ∃ v w : UnaryState, c ≠ 0 ∧
      partialTrace P = c • outer v w ∧
      CommonHomogeneousEigenray G v ∧ CommonHomogeneousEigenray G w := by
  have hdet : (partialTrace P).det = 0 := by
    by_contra hd
    exact hunit ((unary_isUnit_iff_det_ne_zero _).mpr hd)
  obtain ⟨c, v, w, hc, he, hr⟩ :=
    (nonzero_singular_unary_tensor_solution_iff G (partialTrace P)).mp
      ⟨projector_partialTrace_ne_zero hP hP0, hdet,
        nativeTensorEquations_partialTrace hsol⟩
  exact ⟨c, v, w, hc, he, (sameNativeEigenphases_common hr).1,
    (sameNativeEigenphases_common hr).2⟩

/-- Every nonzero actual projector marginal is either a positive scalar
identity or has its actual range on an actual common homogeneous eigenray.
No rank-two/rank-three exclusion is asserted by this intermediate result. -/
theorem residual_partialTrace_alternative {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) {P : PairMatrix}
    (hP : OrthogonalProjector P) (hP0 : P ≠ 0)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix P)) :
    (∃ c : ℝ, 0 < c ∧ partialTrace P = (c : ℂ) • (1 : UnaryMatrix)) ∨
      ∃ c : ℂ, ∃ v w : UnaryState, c ≠ 0 ∧ partialTrace P = c • outer v w ∧
        CommonHomogeneousEigenray G v ∧ CommonHomogeneousEigenray G w := by
  by_cases hunit : IsUnit (partialTrace P)
  · exact Or.inl (residual_invertible_partialTrace_scalar hf hm hP hP0 hsol hunit)
  · exact Or.inr (singular_partialTrace_common_rays hP hP0 hsol hunit)

/-! ## A singular marginal confines every actual range vector -/

def orthogonalUnary (v : UnaryState) : UnaryState := ![-star (v 1), star (v 0)]

theorem hermitianPair_orthogonalUnary (v : UnaryState) :
    hermitianPair v (orthogonalUnary v) = 0 := by
  simp only [hermitianPair, Fin.sum_univ_two, orthogonalUnary,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

theorem collinear_of_orthogonalUnary {v z : UnaryState} (hv : v ≠ 0)
    (hz : hermitianPair (orthogonalUnary v) z = 0) :
    ∃ c : ℂ, z = c • v := by
  have he : v 0 * z 1 = v 1 * z 0 := by
    have hh : -(v 1) * z 0 + v 0 * z 1 = 0 := by
      simpa [hermitianPair, orthogonalUnary, Fin.sum_univ_two] using hz
    linear_combination hh
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      funext i
      fin_cases i <;> simp [h0, h1]
    have hz0 : z 0 = 0 := by
      rw [h0, zero_mul] at he
      exact (mul_eq_zero.mp he.symm).resolve_left h1
    refine ⟨z 1 / v 1, ?_⟩
    funext i
    fin_cases i
    · simp [Pi.smul_apply, h0, hz0]
    · simp [Pi.smul_apply, smul_eq_mul, h1]
  · refine ⟨z 0 / v 0, ?_⟩
    funext i
    fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul, h0]
    · change z 1 = z 0 / v 0 * v 1
      apply (mul_left_cancel₀ h0)
      field_simp [h0]
      linear_combination he

theorem hermitian_outer_kills_orthogonal {A : UnaryMatrix}
    (hA : A.conjTranspose = A) {c : ℂ} {v w : UnaryState}
    (hfactor : A = c • outer v w) : A.mulVec (orthogonalUnary v) = 0 := by
  calc
    A.mulVec (orthogonalUnary v) = A.conjTranspose.mulVec (orthogonalUnary v) := by
      rw [hA]
    _ = (star c • outer w v).mulVec (orthogonalUnary v) := by
      rw [hfactor, Matrix.conjTranspose_smul, outer_conjTranspose]
    _ = 0 := by
      rw [Matrix.smul_mulVec, outer_mulVec, hermitianPair_orthogonalUnary,
        zero_smul, smul_zero]

theorem projector_range_slice_orthogonal {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {P : Matrix (α × β) (α × β) ℂ}
    (hP : OrthogonalProjector P) {x : α → ℂ}
    (hx : (partialTrace P).mulVec x = 0) (y : α × β → ℂ) (b : β) :
    hermitianPair x (fun i => P.mulVec y (i, b)) = 0 := by
  have hkill := projector_kills_fibers_of_marginal_kernel hP hx b
  have he := hermitianPair_adjoint P (fiberState x b) y
  rw [hP.1, hkill] at he
  rw [hermitianPair_fiberState] at he
  simpa [hermitianPair] using he

/-- The concrete inclusion im(P) ⊆ C v ⊗ C², with the coefficients
constructed separately for every output slice. No range-classification
or dimension premise is used. -/
theorem projector_range_in_first_ray {P : PairMatrix} (hP : OrthogonalProjector P)
    {c : ℂ} {v w : UnaryState} (hv : v ≠ 0)
    (hfactor : partialTrace P = c • outer v w) :
    ∀ y : Bit × Bit → ℂ, ∃ a : Bit → ℂ,
      ∀ i b, P.mulVec y (i, b) = a b * v i := by
  have hker : (partialTrace P).mulVec (orthogonalUnary v) = 0 :=
    hermitian_outer_kills_orthogonal (projector_marginals_positive hP).1.1 hfactor
  intro y
  have hcol : ∀ b : Bit, ∃ z : ℂ,
      (fun i => P.mulVec y (i, b)) = z • v := by
    intro b
    exact collinear_of_orthogonalUnary hv
      (projector_range_slice_orthogonal hP hker y b)
  choose a ha using hcol
  refine ⟨a, ?_⟩
  intro i b
  exact congrFun (ha b) i

/-- Literal inclusion of a unary ray tensored with the whole second factor. -/
def rayInclusionMatrix (v : UnaryState) : Matrix (Bit × Bit) Bit ℂ :=
  fun z b => if z.2 = b then v z.1 else 0

theorem factor_through_first_ray {P : PairMatrix} {v : UnaryState}
    (h : ∀ y : Bit × Bit → ℂ, ∃ a : Bit → ℂ,
      ∀ i b, P.mulVec y (i, b) = a b * v i) :
    ∃ B : Matrix Bit (Bit × Bit) ℂ, P = rayInclusionMatrix v * B := by
  classical
  have hc : ∀ j : Bit × Bit, ∃ a : Bit → ℂ,
      ∀ i b, P (i, b) j = a b * v i := by
    intro j
    obtain ⟨a, ha⟩ := h (Pi.single j 1)
    refine ⟨a, ?_⟩
    intro i b
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using ha i b
  choose B hB using hc
  let R : Matrix Bit (Bit × Bit) ℂ := Matrix.of (fun b j => B j b)
  refine ⟨R, ?_⟩
  ext i j
  rcases i with ⟨i, b⟩
  rw [hB j i b]
  change B j b * v i = ∑ k : Bit, rayInclusionMatrix v (i, b) k * R k j
  simp [R, rayInclusionMatrix, ite_mul, mul_comm]

theorem rank_le_two_of_range_in_first_ray {P : PairMatrix} {v : UnaryState}
    (h : ∀ y : Bit × Bit → ℂ, ∃ a : Bit → ℂ,
      ∀ i b, P.mulVec y (i, b) = a b * v i) : Matrix.rank P ≤ 2 := by
  obtain ⟨B, hB⟩ := factor_through_first_ray h
  rw [hB]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa only [Bit, Fintype.card_fin] using
      Matrix.rank_le_card_width (rayInclusionMatrix v))

/-- This is the genuine matrix-rank bound, not a supplied range dimension. -/
theorem projector_rank_le_two_of_singular_partialTrace {P : PairMatrix}
    (hP : OrthogonalProjector P) (hP0 : P ≠ 0)
    (hunit : ¬ IsUnit (partialTrace P)) : Matrix.rank P ≤ 2 := by
  have hdet : (partialTrace P).det = 0 := by
    by_contra hd
    exact hunit ((unary_isUnit_iff_det_ne_zero _).mpr hd)
  obtain ⟨v, w, hv, hw, hfactor⟩ := exists_outer_of_det_zero
    (projector_partialTrace_ne_zero hP hP0) hdet
  exact rank_le_two_of_range_in_first_ray
    (projector_range_in_first_ray (c := 1) hP hv
      (by simpa only [one_smul] using hfactor))

theorem rank_swapMatrix {α β : Type*} [Fintype α] [Fintype β]
    (P : Matrix (α × β) (α × β) ℂ) : Matrix.rank (swapMatrix P) = Matrix.rank P :=
  Matrix.rank_submatrix P (Equiv.prodComm β α) (Equiv.prodComm β α)

/-- The common eigenray and the actual projector range inclusion are
both outputs of singularity of the actual marginal. -/
theorem singular_partialTrace_range_in_common_ray {G : GateLibrary} {P : PairMatrix}
    (hP : OrthogonalProjector P) (hP0 : P ≠ 0)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix P))
    (hunit : ¬ IsUnit (partialTrace P)) :
    ∃ v : UnaryState, CommonHomogeneousEigenray G v ∧
      ∀ y : Bit × Bit → ℂ, ∃ a : Bit → ℂ,
        ∀ i b, P.mulVec y (i, b) = a b * v i := by
  obtain ⟨c, v, w, hc, he, hv, hw⟩ :=
    singular_partialTrace_common_rays hP hP0 hsol hunit
  exact ⟨v, hv, projector_range_in_first_ray hP hv.1 he⟩

/-- The second marginal has the same conclusion after the literal replica
swap, so no symmetry of the unknown projector is assumed. -/
theorem singular_secondPartialTrace_range_in_common_ray
    {G : GateLibrary} {P : PairMatrix}
    (hP : OrthogonalProjector P) (hP0 : P ≠ 0)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix P))
    (hunit : ¬ IsUnit (secondPartialTrace P)) :
    ∃ v : UnaryState, CommonHomogeneousEigenray G v ∧
      ∀ y : Bit × Bit → ℂ, ∃ a : Bit → ℂ,
        ∀ i b, (swapMatrix P).mulVec y (i, b) = a b * v i := by
  have hswap0 : swapMatrix P ≠ 0 := by
    intro hz
    apply hP0
    have he := congrArg swapMatrix hz
    simpa only [swapMatrix_swapMatrix, show swapMatrix (0 : PairMatrix) = 0 from rfl] using he
  exact singular_partialTrace_range_in_common_ray (projector_swap hP) hswap0
    (nativeTensorEquations_swap hsol) hunit

/-- For a finite projective tower without a common monomial frame, both partial
traces of a rank-three projector solution are positive scalar matrices. -/
theorem residual_rank_three_marginals_scalar {G : GateLibrary}
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) {P : PairMatrix}
    (hP : OrthogonalProjector P) (hrank : Matrix.rank P = 3)
    (hsol : NativeTensorEquations G 2 (encodePairMatrix P)) :
    (∃ c : ℝ, 0 < c ∧ partialTrace P = (c : ℂ) • (1 : UnaryMatrix)) ∧
    (∃ c : ℝ, 0 < c ∧ secondPartialTrace P = (c : ℂ) • (1 : UnaryMatrix)) := by
  have hP0 : P ≠ 0 := by
    intro hz
    rw [hz, Matrix.rank_zero] at hrank
    omega
  have hunit : IsUnit (partialTrace P) := by
    by_contra hn
    have hb := projector_rank_le_two_of_singular_partialTrace hP hP0 hn
    omega
  have hswap0 : swapMatrix P ≠ 0 := by
    intro hz
    have he := congrArg swapMatrix hz
    apply hP0
    simpa only [swapMatrix_swapMatrix, show swapMatrix (0 : PairMatrix) = 0 from rfl] using he
  have hunit' : IsUnit (partialTrace (swapMatrix P)) := by
    by_contra hn
    have hb := projector_rank_le_two_of_singular_partialTrace (projector_swap hP) hswap0 hn
    rw [rank_swapMatrix] at hb
    omega
  exact ⟨residual_invertible_partialTrace_scalar hf hm hP hP0 hsol hunit,
    residual_invertible_partialTrace_scalar hf hm (projector_swap hP) hswap0
      (nativeTensorEquations_swap hsol) hunit'⟩

/-! ## Rank-two projectors with scalar marginals -/

theorem partialTrace_one_pair : partialTrace (1 : PairMatrix) = (2 : ℂ) • (1 : UnaryMatrix) := by
  rw [← TwoReplicaUnitaryRigidity.pairTensor_one]
  change partialTrace (ReplicaTensorEquations.pairTensor
    (1 : UnaryMatrix) (1 : UnaryMatrix)) = _
  rw [partialTrace_pairTensor]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem partialTrace_eq_twice_marginal (P : PairMatrix) :
    partialTrace P = (2 : ℂ) • marginal P := by
  ext i j
  simp only [partialTrace, Fin.sum_univ_two, marginal,
    Matrix.smul_apply, smul_eq_mul]
  ring

def centeredProjector (P : PairMatrix) : PairMatrix := (2 : ℂ) • P - 1

theorem centeredProjector_hermitian {P : PairMatrix} (hP : OrthogonalProjector P) :
    (centeredProjector P).conjTranspose = centeredProjector P := by
  simp [centeredProjector, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    hP.1]

theorem centeredProjector_square {P : PairMatrix} (hP : OrthogonalProjector P) :
    centeredProjector P * centeredProjector P = 1 := by
  simp only [centeredProjector, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    smul_smul, hP.2, mul_one, one_mul]
  module

theorem centeredProjector_zero_partialTrace {P : PairMatrix}
    (hm : partialTrace P = 1) : partialTrace (centeredProjector P) = 0 := by
  rw [centeredProjector, partialTrace_sub, partialTrace_smul, hm, partialTrace_one_pair]
  simp

/-- The source's cofactor/minor step is applied to the actual matrix 2P−I.
The remaining realignment/diagonal-normalizer argument is not assumed. -/
theorem centeredProjector_correlation_minors {P : PairMatrix}
    (hP : OrthogonalProjector P) (hm : partialTrace P = 1) :
    TwoReplicaRankOneFactors.VanishingMinors (correlation (centeredProjector P)) := by
  apply correlation_vanishingMinors (z := 1) (centeredProjector_hermitian hP)
  · have hz := centeredProjector_zero_partialTrace hm
    rw [partialTrace_eq_twice_marginal] at hz
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  · simpa only [one_smul] using centeredProjector_square hP

/-! ## Direct adapter for the existing four-by-four local unknown -/

theorem decodePairMatrix_projector {P : LocalMatrix 2} (hP : OrthogonalProjector P) :
    OrthogonalProjector (decodePairMatrix P) := by
  constructor
  · change (reindex bitsTwoEquiv.symm bitsTwoEquiv.symm P).conjTranspose =
      reindex bitsTwoEquiv.symm bitsTwoEquiv.symm P
    rw [← reindex_conjTranspose, hP.1]
  · change reindex bitsTwoEquiv.symm bitsTwoEquiv.symm P *
      reindex bitsTwoEquiv.symm bitsTwoEquiv.symm P =
      reindex bitsTwoEquiv.symm bitsTwoEquiv.symm P
    rw [← reindex_mul, hP.2]

/-- Positivity and BOTH actual unary native equations, starting with the
original `LocalMatrix 2` rather than an independently supplied marginal. -/
theorem native_projector_marginals {G : GateLibrary} {P : LocalMatrix 2}
    (hP : OrthogonalProjector P) (hsol : NativeTensorEquations G 2 P) :
    PositiveSemidefinite (partialTrace (decodePairMatrix P)) ∧
    PositiveSemidefinite (secondPartialTrace (decodePairMatrix P)) ∧
    NativeTensorEquations G 1 (encodeUnaryMatrix (partialTrace (decodePairMatrix P))) ∧
    NativeTensorEquations G 1
      (encodeUnaryMatrix (secondPartialTrace (decodePairMatrix P))) := by
  have hp := projector_marginals_positive (decodePairMatrix_projector hP)
  have hs : NativeTensorEquations G 2 (encodePairMatrix (decodePairMatrix P)) := by
    simpa only [encode_decodePairMatrix] using hsol
  exact ⟨hp.1, hp.2, nativeTensorEquations_partialTrace hs,
    nativeTensorEquations_secondPartialTrace hs⟩

end

end AdditiveDichotomyRebuild.SingularTensorProjectors
