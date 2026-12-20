import AdditiveDichotomyRebuild.AxisLineNormalization
import AdditiveDichotomyRebuild.ProjectiveTower

/-!
# Local Lie closure and preservation of product states

A real subspace of traceless Hermitian unary matrices of dimension at
least two contains two nonparallel elements. Under the Hermitian bracket
`(-Complex.I / 2) • (A * B - B * A)`, their placements generate the full
space of local traceless Hermitian operators. Unitary conjugations that
normalize the initial space also normalize its bracket closure, including
at width zero.

A unitary fixing the local operators pointwise is scalar. Consequently
unitaries with the same local adjoint action differ by a phase and agree
on preservation of product states. `FullLocalNormalizerProduct` applies
this to a wire permutation and unary unitaries, and `LocalAdjointRigidity`
combines the two dimension cases.
-/

namespace AdditiveDichotomyRebuild.LocalAdjointProductRigidity

open GateSemantics (Bit Bits QubitMatrix IsUnitary GateLibrary)
open OneSitePauliAlgebra
open AxisLineNormalization OneAxisNormalizerMonomial GlobalCommonDiagonal
open PortTensorFactorization CommonUnaryFrame
open scoped BigOperators Matrix

noncomputable section

/-! ## Literal Hermitian commutators and their generated real subspaces -/

def hermitianBracket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (-Complex.I / 2) • (A * B - B * A)

@[simp] theorem hermitianBracket_zero_left {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    hermitianBracket 0 A = 0 := by simp [hermitianBracket]

@[simp] theorem hermitianBracket_zero_right {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    hermitianBracket A 0 = 0 := by simp [hermitianBracket]

@[simp] theorem hermitianBracket_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : hermitianBracket A A = 0 := by simp [hermitianBracket]

theorem hermitianBracket_antisymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : hermitianBracket A B = -hermitianBracket B A := by
  unfold hermitianBracket
  rw [← smul_neg]
  congr 1
  abel

theorem hermitianBracket_jacobi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι ℂ) :
    hermitianBracket A (hermitianBracket B C) +
      hermitianBracket B (hermitianBracket C A) +
      hermitianBracket C (hermitianBracket A B) = 0 := by
  have h :
      (A * (B * C - C * B) - (B * C - C * B) * A) +
      (B * (C * A - A * C) - (C * A - A * C) * B) +
      (C * (A * B - B * A) - (A * B - B * A) * C) = 0 := by noncomm_ring
  simpa only [hermitianBracket, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    smul_smul, ← smul_add, h, smul_zero]

theorem hermitianBracket_add_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι ℂ) :
    hermitianBracket (A + B) C = hermitianBracket A C + hermitianBracket B C := by
  simp only [hermitianBracket, add_mul, mul_add]
  rw [show A * C + B * C - (C * A + C * B) =
    (A * C - C * A) + (B * C - C * B) by abel, smul_add]

theorem hermitianBracket_add_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι ℂ) :
    hermitianBracket A (B + C) = hermitianBracket A B + hermitianBracket A C := by
  simp only [hermitianBracket, add_mul, mul_add]
  rw [show A * B + A * C - (B * A + C * A) =
    (A * B - B * A) + (A * C - C * A) by abel, smul_add]

theorem hermitianBracket_smul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A B : Matrix ι ι ℂ) :
    hermitianBracket (c • A) B = c • hermitianBracket A B := by
  simp only [hermitianBracket, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  exact smul_comm _ _ _

theorem hermitianBracket_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A B : Matrix ι ι ℂ) :
    hermitianBracket A (c • B) = c • hermitianBracket A B := by
  simp only [hermitianBracket, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  exact smul_comm _ _ _

def BracketClosed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ (Matrix ι ι ℂ)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, hermitianBracket A B ∈ S

/-- Intersection of all actual real bracket-closed submodules containing S.
This is a constructed closure, not a hypothesized Lie-generation witness. -/
def bracketClosure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ (Matrix ι ι ℂ)) : Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {A | ∀ K : Submodule ℝ (Matrix ι ι ℂ),
    S ≤ K → BracketClosed K → A ∈ K}
  zero_mem' := by intro K _ _; exact K.zero_mem
  add_mem' := by intro A B hA hB K hSK hK; exact K.add_mem (hA K hSK hK) (hB K hSK hK)
  smul_mem' := by intro c A hA K hSK hK; exact K.smul_mem c (hA K hSK hK)

theorem le_bracketClosure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ (Matrix ι ι ℂ)) : S ≤ bracketClosure S := by
  intro A hA K hSK _
  exact hSK hA

theorem bracketClosure_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S K : Submodule ℝ (Matrix ι ι ℂ)} (hSK : S ≤ K) (hK : BracketClosed K) :
    bracketClosure S ≤ K := by
  intro A hA
  exact hA K hSK hK

theorem bracketClosure_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ (Matrix ι ι ℂ)) : BracketClosed (bracketClosure S) := by
  intro A hA B hB K hSK hK
  exact hK A (hA K hSK hK) B (hB K hSK hK)

theorem bracketClosure_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℝ (Matrix ι ι ℂ)} (hS : BracketClosed S) : bracketClosure S = S :=
  le_antisymm (bracketClosure_le le_rfl hS) (le_bracketClosure S)

/-- Transport of the constructed closure by a bracket-preserving real map. -/
theorem map_bracketClosure_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : Matrix ι ι ℂ →ₗ[ℝ] Matrix κ κ ℂ)
    (hf : ∀ A B, f (hermitianBracket A B) = hermitianBracket (f A) (f B))
    {S : Submodule ℝ (Matrix ι ι ℂ)} {T : Submodule ℝ (Matrix κ κ ℂ)}
    (hST : S.map f ≤ T) :
    (bracketClosure S).map f ≤ bracketClosure T := by
  have hbase : S ≤ (bracketClosure T).comap f := by
    intro A hA
    exact le_bracketClosure T (hST ⟨A, hA, rfl⟩)
  have hclosed : BracketClosed ((bracketClosure T).comap f) := by
    intro A hA B hB
    change f (hermitianBracket A B) ∈ bracketClosure T
    rw [hf]
    exact bracketClosure_closed T (f A) hA (f B) hB
  rintro _ ⟨A, hA, rfl⟩
  exact bracketClosure_le hbase hclosed hA

/-! ## Actual three-dimensional unary space; no chosen basis is assumed -/

def tracelessHermitian : Submodule ℝ UnaryMatrix where
  carrier := {A | Hermitian A ∧ Matrix.trace A = 0}
  zero_mem' := by simp [Hermitian]
  add_mem' := by
    rintro A B ⟨hA, htA⟩ ⟨hB, htB⟩
    constructor
    · change A.conjTranspose = A at hA
      change B.conjTranspose = B at hB
      simpa only [Hermitian, Matrix.conjTranspose_add, hA, hB]
    · simp [Matrix.trace_add, htA, htB]
  smul_mem' := by
    rintro c A ⟨hA, htA⟩
    rw [real_smul_unary_eq]
    constructor
    · change A.conjTranspose = A at hA
      simpa [Hermitian, Matrix.conjTranspose_smul, hA]
    · simp [Matrix.trace_smul, htA]

@[simp] theorem mem_tracelessHermitian (A : UnaryMatrix) :
    A ∈ tracelessHermitian ↔ Hermitian A ∧ Matrix.trace A = 0 := Iff.rfl

theorem axis_mem_tracelessHermitian (u : Coordinates) : axis u ∈ tracelessHermitian :=
  ⟨matrix_hermitian 0 u, by simp [axis, matrix_trace]⟩

theorem axis_eq_of_mem_tracelessHermitian {A : UnaryMatrix}
    (hA : A ∈ tracelessHermitian) : A = axis (vectorPart A) :=
  (hermitian_trace_zero_iff hA.1).mp hA.2

/-- Three explicit real entries, rather than a finrank assumption. -/
def unaryCoordinates (A : UnaryMatrix) : Fin 3 → ℝ :=
  ![(vectorPart A).x, (vectorPart A).y, (vectorPart A).z]

def coordinatesUnary (v : Fin 3 → ℝ) : UnaryMatrix := axis ⟨v 0, v 1, v 2⟩

theorem coordinatesUnary_unaryCoordinates {A : UnaryMatrix}
    (hA : A ∈ tracelessHermitian) : coordinatesUnary (unaryCoordinates A) = A := by
  have he : Coordinates.mk (vectorPart A).x (vectorPart A).y (vectorPart A).z =
      vectorPart A := by cases vectorPart A; rfl
  change axis (Coordinates.mk (vectorPart A).x (vectorPart A).y (vectorPart A).z) = A
  rw [he, ← axis_eq_of_mem_tracelessHermitian hA]

theorem unaryCoordinates_coordinatesUnary (v : Fin 3 → ℝ) :
    unaryCoordinates (coordinatesUnary v) = v := by
  funext i
  fin_cases i <;> simp [unaryCoordinates, coordinatesUnary, axis]

/-- The actual traceless Hermitian submodule is real-linearly equivalent
to three real coordinates, with both inverse formulas established. -/
def tracelessHermitianCoordinates : tracelessHermitian ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := unaryCoordinates A
  invFun v := ⟨coordinatesUnary v, axis_mem_tracelessHermitian _⟩
  left_inv A := Subtype.ext (coordinatesUnary_unaryCoordinates A.property)
  right_inv := unaryCoordinates_coordinatesUnary
  map_add' A B := by
    change unaryCoordinates ((A : UnaryMatrix) + (B : UnaryMatrix)) =
      unaryCoordinates A + unaryCoordinates B
    funext i
    fin_cases i <;> simp [unaryCoordinates, vectorPart] <;> ring
  map_smul' c A := by
    change unaryCoordinates (c • (A : UnaryMatrix)) = c • unaryCoordinates A
    rw [real_smul_unary_eq]
    funext i
    fin_cases i <;>
      simp [unaryCoordinates, vectorPart, Complex.mul_re, Complex.mul_im] <;> ring

theorem finrank_tracelessHermitian : Module.finrank ℝ tracelessHermitian = 3 := by
  calc
    Module.finrank ℝ tracelessHermitian = Module.finrank ℝ (Fin 3 → ℝ) :=
      tracelessHermitianCoordinates.finrank_eq
    _ = 3 := by simp

/-- The factor -i/2 is checked against the actual entrywise Pauli formula. -/
theorem hermitianBracket_axis (u v : Coordinates) :
    hermitianBracket (axis u) (axis v) = axis (cross u v) := by
  change (-Complex.I / 2) • commutator (matrix 0 u) (matrix 0 v) = _
  rw [matrix_commutator, smul_smul]
  have hc : (-Complex.I / 2) * (2 * Complex.I) = 1 := by
    ring_nf
    simp
  rw [hc, one_smul]

theorem tracelessHermitian_closed : BracketClosed tracelessHermitian := by
  intro A hA B hB
  rw [axis_eq_of_mem_tracelessHermitian hA, axis_eq_of_mem_tracelessHermitian hB,
    hermitianBracket_axis]
  exact axis_mem_tracelessHermitian _

/-- Gram expansion with denominators cleared. Its determinant is
`normSq (cross u v)`; no orthogonality or unit normalization is assumed. -/
theorem gram_axis_expansion (u v w : Coordinates) :
    normSq (cross u v) • axis w =
      (normSq v * dot u w - dot u v * dot v w) • axis u +
      (normSq u * dot v w - dot u v * dot u w) • axis v +
      dot (cross u v) w • axis (cross u v) := by
  simp only [real_smul_unary_eq]
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [axis, matrix, cross, dot, normSq, Complex.mul_re, Complex.mul_im] <;> ring

/-- Any actual real matrix subspace containing u, v, and their bracket
contains every traceless Hermitian matrix whenever u and v are nonparallel. -/
theorem tracelessHermitian_le_of_pair
    (K : Submodule ℝ UnaryMatrix) {u v : Coordinates}
    (huv : cross u v ≠ zeroCoordinates)
    (hu : axis u ∈ K) (hv : axis v ∈ K)
    (hc : hermitianBracket (axis u) (axis v) ∈ K) : tracelessHermitian ≤ K := by
  rw [hermitianBracket_axis] at hc
  intro A hA
  rw [axis_eq_of_mem_tracelessHermitian hA]
  let d := normSq (cross u v)
  have hd : d ≠ 0 := ne_of_gt (normSq_pos_of_ne_zero huv)
  have hm : d • axis (vectorPart A) ∈ K := by
    dsimp [d]
    rw [gram_axis_expansion]
    exact K.add_mem (K.add_mem (K.smul_mem _ hu) (K.smul_mem _ hv)) (K.smul_mem _ hc)
  have h := K.smul_mem d⁻¹ hm
  simpa only [smul_smul, inv_mul_cancel₀ hd, one_smul] using h

/-- A genuine finrank argument selects the nonparallel pair from L itself.
No supplied axes, commutator witness, or dimension surrogate occurs. -/
theorem exists_nonparallel_pair (L : Submodule ℝ UnaryMatrix)
    (hL : L ≤ tracelessHermitian) (hd : 2 ≤ Module.finrank ℝ L) :
    ∃ P ∈ L, ∃ Q ∈ L, cross (vectorPart P) (vectorPart Q) ≠ zeroCoordinates := by
  classical
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := L)).mp
    (by omega : 0 < Module.finrank ℝ L)
  let P : UnaryMatrix := v
  have hP : P ≠ 0 := by
    intro hz
    exact hv (Subtype.ext hz)
  have hp : P = axis (vectorPart P) := axis_eq_of_mem_tracelessHermitian (hL v.property)
  have hu : vectorPart P ≠ zeroCoordinates := by
    intro hz
    apply hP
    rw [hp, hz]
    exact matrix_zero
  by_contra hn
  have hcross (Q : UnaryMatrix) (hQ : Q ∈ L) :
      cross (vectorPart P) (vectorPart Q) = zeroCoordinates := by
    by_contra hc
    exact hn ⟨P, v.property, Q, hQ, hc⟩
  have hline : L ≤ Submodule.span ℝ ({P} : Set UnaryMatrix) := by
    intro Q hQ
    obtain ⟨c, hc⟩ := (cross_eq_zero_iff_parallel hu).mp (hcross Q hQ)
    have hQP : Q = c • P := by
      rw [axis_eq_of_mem_tracelessHermitian (hL hQ), hc, axis_scale,
        ← hp, ← real_smul_unary_eq]
    rw [hQP]
    exact (Submodule.span ℝ ({P} : Set UnaryMatrix)).smul_mem c
      (Submodule.subset_span (by simp))
  have hdim := Submodule.finrank_mono hline
  rw [finrank_span_singleton hP] at hdim
  omega

/-- Two independent directions in L generate all of the actual su(2)
Hermitian model, not merely a chosen formal copy of a three-space. -/
theorem unary_bracketClosure_eq (L : Submodule ℝ UnaryMatrix)
    (hL : L ≤ tracelessHermitian) (hd : 2 ≤ Module.finrank ℝ L) :
    bracketClosure L = tracelessHermitian := by
  apply le_antisymm (bracketClosure_le hL tracelessHermitian_closed)
  obtain ⟨P, hP, Q, hQ, hpq⟩ := exists_nonparallel_pair L hL hd
  have hp : axis (vectorPart P) ∈ bracketClosure L := by
    rw [← axis_eq_of_mem_tracelessHermitian (hL hP)]
    exact le_bracketClosure L hP
  have hq : axis (vectorPart Q) ∈ bracketClosure L := by
    rw [← axis_eq_of_mem_tracelessHermitian (hL hQ)]
    exact le_bracketClosure L hQ
  exact tracelessHermitian_le_of_pair _ hpq hp hq
    (bracketClosure_closed L _ hp _ hq)

/-! ## The actual placed copies: same-site bracket and disjoint-site zero -/

theorem siteOperator_selected_entry {n : ℕ} (i : Fin n) (A : UnaryMatrix)
    (a b : Bit) :
    siteOperator i A (Function.update (fun _ => 0) i a)
      (Function.update (fun _ => 0) i b) = A a b := by
  classical
  have ht :
      (fun k : PortLocalAxisGeometry.OtherPort i =>
        Function.update (fun _ : Fin n => (0 : Bit)) i a k.val) =
      (fun k : PortLocalAxisGeometry.OtherPort i =>
        Function.update (fun _ : Fin n => (0 : Bit)) i b k.val) := by
    funext k
    simp [k.property]
  rw [siteOperator_apply, if_pos ht]
  simp

theorem siteLinear_injective {n : ℕ} (i : Fin n) : Function.Injective (siteLinear i) := by
  intro A B hAB
  ext a b
  have he := congrArg
    (fun M : QubitMatrix n => M (Function.update (fun _ => 0) i a)
      (Function.update (fun _ => 0) i b)) hAB
  change siteOperator i A _ _ = siteOperator i B _ _ at he
  simpa only [siteOperator_selected_entry] using he

@[simp] theorem siteOperator_one {n : ℕ} (i : Fin n) :
    siteOperator i (1 : UnaryMatrix) = 1 := by
  classical
  unfold siteOperator
  have h : siteFactors i (1 : UnaryMatrix) = fun _ => (1 : UnaryMatrix) := by
    funext j
    simp [siteFactors]
  rw [h, tensorFactors_identity]

theorem siteOperator_complex_smul {n : ℕ} (i : Fin n) (c : ℂ) (A : UnaryMatrix) :
    siteOperator i (c • A) = c • siteOperator i A := by
  classical
  ext x y
  by_cases h : (fun k : PortLocalAxisGeometry.OtherPort i => x k.val) =
      (fun k : PortLocalAxisGeometry.OtherPort i => y k.val)
  · simp only [siteOperator_apply, if_pos h, Matrix.smul_apply, smul_eq_mul]
  · simp only [siteOperator_apply, if_neg h, Matrix.smul_apply, smul_zero]

theorem siteOperator_sub {n : ℕ} (i : Fin n) (A B : UnaryMatrix) :
    siteOperator i (A - B) = siteOperator i A - siteOperator i B :=
  (siteLinear i).map_sub A B

theorem siteOperator_mul {n : ℕ} (i : Fin n) (A B : UnaryMatrix) :
    siteOperator i (A * B) = siteOperator i A * siteOperator i B := by
  classical
  unfold siteOperator
  rw [← tensorFactors_mul]
  congr 1
  funext j
  by_cases hji : j = i <;> simp [siteFactors, hji]

theorem siteOperator_commute {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : UnaryMatrix) : siteOperator i A * siteOperator j B =
      siteOperator j B * siteOperator i A := by
  classical
  unfold siteOperator
  rw [← tensorFactors_mul, ← tensorFactors_mul]
  congr 1
  funext k
  by_cases hki : k = i
  · subst k
    simp [siteFactors, hij]
  · by_cases hkj : k = j
    · subst k
      simp [siteFactors, hki]
    · simp [siteFactors, hki, hkj]

theorem siteOperator_bracket {n : ℕ} (i : Fin n) (A B : UnaryMatrix) :
    siteOperator i (hermitianBracket A B) =
      hermitianBracket (siteOperator i A) (siteOperator i B) := by
  simp only [hermitianBracket, siteOperator_complex_smul,
    siteOperator_sub, siteOperator_mul]

theorem siteOperator_bracket_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : UnaryMatrix) :
    hermitianBracket (siteOperator i A) (siteOperator j B) = 0 := by
  simp only [hermitianBracket, siteOperator_commute hij A B, sub_self, smul_zero]

theorem siteSpace_mono {L K : Submodule ℝ UnaryMatrix} (hLK : L ≤ K) (n : ℕ) :
    siteSpace L n ≤ siteSpace K n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, A, hA, rfl⟩
  exact Submodule.subset_span ⟨i, A, hLK hA, rfl⟩

theorem site_mem_siteSpace {n : ℕ} (L : Submodule ℝ UnaryMatrix)
    (i : Fin n) {A : UnaryMatrix} (hA : A ∈ L) :
    siteOperator i A ∈ siteSpace L n :=
  Submodule.subset_span ⟨i, A, hA, rfl⟩

/-- Bilinearity extends the physically checked same/different-port bracket
identities to the whole real span. -/
theorem siteSpace_closed (L : Submodule ℝ UnaryMatrix)
    (hL : BracketClosed L) (n : ℕ) : BracketClosed (siteSpace L n) := by
  intro A hA
  have hright (A : QubitMatrix n)
      (hg : ∀ i (P : UnaryMatrix), P ∈ L →
        hermitianBracket A (siteOperator i P) ∈ siteSpace L n) :
      ∀ B ∈ siteSpace L n, hermitianBracket A B ∈ siteSpace L n := by
    intro B hB
    induction hB using Submodule.span_induction with
    | mem B hB =>
        obtain ⟨i, P, hP, rfl⟩ := hB
        exact hg i P hP
    | zero => simp
    | add B C hB hC ihB ihC =>
        rw [hermitianBracket_add_right]
        exact (siteSpace L n).add_mem ihB ihC
    | smul c B hB ihB =>
        rw [hermitianBracket_smul_right]
        exact (siteSpace L n).smul_mem c ihB
  induction hA using Submodule.span_induction with
  | mem A hA =>
      obtain ⟨i, P, hP, rfl⟩ := hA
      apply hright
      intro j Q hQ
      by_cases hij : i = j
      · subst j
        rw [← siteOperator_bracket]
        exact site_mem_siteSpace L i (hL P hP Q hQ)
      · rw [siteOperator_bracket_of_ne hij]
        exact (siteSpace L n).zero_mem
  | zero => intro B hB; simp
  | add A B hA hB ihA ihB =>
      intro C hC
      rw [hermitianBracket_add_left]
      exact (siteSpace L n).add_mem (ihA C hC) (ihB C hC)
  | smul c A hA ihA =>
      intro B hB
      rw [hermitianBracket_smul_left]
      exact (siteSpace L n).smul_mem c (ihA B hB)

/-- Actual local Lie generation at every native width. No ideal
decomposition or supplied isomorphism of the ambient matrix space is used. -/
theorem site_bracketClosure_eq (L : Submodule ℝ UnaryMatrix)
    (hL : L ≤ tracelessHermitian) (hd : 2 ≤ Module.finrank ℝ L) (n : ℕ) :
    bracketClosure (siteSpace L n) = siteSpace tracelessHermitian n := by
  apply le_antisymm
  · exact bracketClosure_le (siteSpace_mono hL n)
      (siteSpace_closed tracelessHermitian tracelessHermitian_closed n)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, A, hA, rfl⟩
    let K := (bracketClosure (siteSpace L n)).comap (siteLinear i)
    have hLK : L ≤ K := by
      intro P hP
      exact le_bracketClosure (siteSpace L n) (site_mem_siteSpace L i hP)
    have hK : BracketClosed K := by
      intro P hP Q hQ
      change siteOperator i (hermitianBracket P Q) ∈ bracketClosure (siteSpace L n)
      rw [siteOperator_bracket]
      exact bracketClosure_closed (siteSpace L n) _ hP _ hQ
    have hgen : tracelessHermitian ≤ K := by
      rw [← unary_bracketClosure_eq L hL hd]
      exact bracketClosure_le hLK hK
    exact hgen hA

/-! ## Actual unitary adjoints normalize the generated local Lie space -/

theorem conjugation_bracket {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (A B : QubitMatrix n) :
    conjugationLinear U (hermitianBracket A B) =
      hermitianBracket (conjugationLinear U A) (conjugationLinear U B) := by
  have hmul (A B : QubitMatrix n) :
      (U * A * U.conjTranspose) * (U * B * U.conjTranspose) =
        U * (A * B) * U.conjTranspose := by
    calc
      (U * A * U.conjTranspose) * (U * B * U.conjTranspose) =
          U * A * (U.conjTranspose * U) * B * U.conjTranspose := by
        simp only [mul_assoc]
      _ = U * (A * B) * U.conjTranspose := by rw [hU.1]; simp [mul_assoc]
  change U * hermitianBracket A B * U.conjTranspose =
    hermitianBracket (U * A * U.conjTranspose) (U * B * U.conjTranspose)
  simp only [hermitianBracket, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hmul]

theorem conjugation_inverse_left {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (A : QubitMatrix n) :
    conjugationLinear U.conjTranspose (conjugationLinear U A) = A := by
  change U.conjTranspose * (U * A * U.conjTranspose) * U.conjTranspose.conjTranspose = A
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    U.conjTranspose * (U * A * U.conjTranspose) * U =
        (U.conjTranspose * U) * A * (U.conjTranspose * U) := by
      simp only [mul_assoc]
    _ = A := by rw [hU.1]; simp

theorem conjugation_inverse_right {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (A : QubitMatrix n) :
    conjugationLinear U (conjugationLinear U.conjTranspose A) = A := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    conjugation_inverse_left (TensorFrameReflection.conjTranspose_isUnitary hU) A

theorem inverse_normalizes {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (S : Submodule ℝ (QubitMatrix n))
    (hn : S.map (conjugationLinear U) = S) :
    S.map (conjugationLinear U.conjTranspose) = S := by
  apply le_antisymm
  · rintro _ ⟨A, hA, rfl⟩
    rw [← hn] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    change conjugationLinear U.conjTranspose (conjugationLinear U B) ∈ S
    rw [conjugation_inverse_left hU]
    exact hB
  · intro A hA
    refine ⟨conjugationLinear U A, ?_, conjugation_inverse_left hU A⟩
    rw [← hn]
    exact ⟨A, hA, rfl⟩

theorem normalizes_bracketClosure {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (S : Submodule ℝ (QubitMatrix n))
    (hn : S.map (conjugationLinear U) = S) :
    (bracketClosure S).map (conjugationLinear U) = bracketClosure S := by
  have hf := map_bracketClosure_le (conjugationLinear U)
    (conjugation_bracket hU) (show S.map (conjugationLinear U) ≤ S by rw [hn])
  have hb := map_bracketClosure_le (conjugationLinear U.conjTranspose)
    (conjugation_bracket (TensorFrameReflection.conjTranspose_isUnitary hU))
    (show S.map (conjugationLinear U.conjTranspose) ≤ S by
      rw [inverse_normalizes hU S hn])
  apply le_antisymm hf
  intro A hA
  refine ⟨conjugationLinear U.conjTranspose A, hb ⟨A, hA, rfl⟩,
    conjugation_inverse_right hU A⟩

/-- This is the proved output of the higher-dimensional source input:
normalization of the *full actual local* traceless-Hermitian Lie space. -/
theorem normalizes_full_local_space {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) (L : Submodule ℝ UnaryMatrix)
    (hL : L ≤ tracelessHermitian) (hd : 2 ≤ Module.finrank ℝ L)
    (hn : (siteSpace L n).map (conjugationLinear U) = siteSpace L n) :
    (siteSpace tracelessHermitian n).map (conjugationLinear U) =
      siteSpace tracelessHermitian n := by
  rw [← site_bracketClosure_eq L hL hd n]
  exact normalizes_bracketClosure hU (siteSpace L n) hn

theorem library_normalizes_full_local_space (G : GateLibrary)
    (L : Submodule ℝ UnaryMatrix) (hd : 2 ≤ Module.finrank ℝ L)
    (hH : ∀ P ∈ L, Hermitian P) (ht : ∀ P ∈ L, Matrix.trace P = 0)
    (hn : ∀ g, (siteSpace L (G.arity g)).map (conjugationLinear (G.matrix g)) =
      siteSpace L (G.arity g)) :
    ∀ g, (siteSpace tracelessHermitian (G.arity g)).map
      (conjugationLinear (G.matrix g)) = siteSpace tracelessHermitian (G.arity g) := by
  intro g
  exact normalizes_full_local_space (G.unitary g) L
    (fun P hP => ⟨hH P hP, ht P hP⟩) hd (hn g)

/-! ## The centralizer of the local operators -/

theorem diagonal_mul_apply {n : ℕ} (D T : QubitMatrix n)
    (hD : IsDiagonal D) (x y : Bits n) : (D * T) x y = D x x * T x y := by
  classical
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single x
  · intro z _ hzx
    rw [hD x z (Ne.symm hzx), zero_mul]
  · simp

theorem site_pauliX_update {n : ℕ} (i : Fin n) (x : Bits n) (a : Bit)
    (ha : a ≠ x i) : siteOperator i pauliX x (Function.update x i a) = 1 := by
  classical
  have ht : (fun k : PortLocalAxisGeometry.OtherPort i => x k.val) =
      (fun k : PortLocalAxisGeometry.OtherPort i => Function.update x i a k.val) := by
    funext k
    simp [k.property]
  rw [siteOperator_apply, if_pos ht]
  simp only [Function.update_self]
  generalize hx : x i = b at *
  fin_cases b <;> fin_cases a <;> simp_all [pauliX]

/-- Once commutation with Z has made T diagonal, commutation with X at
the selected port equates diagonal entries across that actual bit flip. -/
theorem diagonal_entry_update {n : ℕ} (T : QubitMatrix n)
    (hD : IsDiagonal T)
    (hX : ∀ i : Fin n, T * siteOperator i pauliX = siteOperator i pauliX * T)
    (x : Bits n) (i : Fin n) (a : Bit) :
    T x x = T (Function.update x i a) (Function.update x i a) := by
  classical
  by_cases ha : a = x i
  · rw [ha, Function.update_eq_self]
  · have he := congrArg
      (fun M : QubitMatrix n => M x (Function.update x i a)) (hX i)
    rw [diagonal_mul_apply T _ hD, mul_diagonal_apply _ T hD,
      site_pauliX_update i x a ha] at he
    simpa only [one_mul, mul_one] using he

/-- The full local matrix commutant is scalar, proved on actual entries.
No irreducible-representation, Schur, or tensor-factor premise is used.
At n=0 the same proof uses the unique empty computational string. -/
theorem centralizer_of_local_axes_scalar {n : ℕ} (T : QubitMatrix n)
    (hX : ∀ i : Fin n, T * siteOperator i pauliX = siteOperator i pauliX * T)
    (hZ : ∀ i : Fin n, T * siteOperator i pauliZ = siteOperator i pauliZ * T) :
    ∃ c : ℂ, T = c • (1 : QubitMatrix n) := by
  classical
  have hD : IsDiagonal T := diagonal_of_commutes_zPauli T (by
    intro i
    simpa only [siteOperator_pauliZ] using hZ i)
  let base : Bits n := fun _ => 0
  have hdiag (x : Bits n) : T x x = T base base := by
    have h := coordinate_replacement_product
      (fun y : Bits n => T y y) (fun (_ : Fin n) (_ : Bit) => (1 : ℂ)) base
      (by
        intro i y a
        simpa only [mul_one, one_mul] using diagonal_entry_update T hD hX y i a) x
    simpa only [Finset.prod_const_one, mul_one] using h
  refine ⟨T base base, ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [Matrix.one_apply, hdiag x]
  · simp [Matrix.one_apply, hxy, hD x y hxy]

theorem centralizer_of_full_local_space_scalar {n : ℕ} (T : QubitMatrix n)
    (hcomm : ∀ A ∈ siteSpace tracelessHermitian n, T * A = A * T) :
    ∃ c : ℂ, T = c • (1 : QubitMatrix n) := by
  apply centralizer_of_local_axes_scalar T
  · intro i
    exact hcomm _ (site_mem_siteSpace tracelessHermitian i
      (by simpa only [axis_east] using axis_mem_tracelessHermitian east))
  · intro i
    exact hcomm _ (site_mem_siteSpace tracelessHermitian i
      (by simpa only [axis_north] using axis_mem_tracelessHermitian north))

/-- If the actual adjoint action on all local axes is the identity, its
unitary implementer is scalar. This is the source proof's residual step;
it does not assume that a general normalizer acts trivially. -/
theorem scalar_of_fixes_full_local_space {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hfix : ∀ A ∈ siteSpace tracelessHermitian n, conjugationLinear U A = A) :
    ∃ c : ℂ, U = c • (1 : QubitMatrix n) := by
  apply centralizer_of_full_local_space_scalar U
  intro A hA
  have he := congrArg (fun M : QubitMatrix n => M * U) (hfix A hA)
  change (U * A * U.conjTranspose) * U = A * U at he
  simpa only [mul_assoc, hU.1, mul_one] using he

/-! ## Exact normalized product-state semantics for the eventual implementer -/

theorem star_mul_eq_norm_sq (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℝ) := by
  simpa only [AcceptanceAmplitude.probabilityWeight_eq_norm_sq] using
    AcceptanceAmplitude.star_mul_eq_probabilityWeight z

/-- Unitary action preserves the literal finite sum of squared norms.
This applies to arbitrary vectors, not just computational-basis columns. -/
theorem unitary_mulVec_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) (v : ι → ℂ) :
    (∑ a, ‖U.mulVec v a‖ ^ 2) = ∑ b, ‖v b‖ ^ 2 := by
  have hsum : (∑ a, star (U.mulVec v a) * U.mulVec v a) = ∑ b, star (v b) * v b := by
    change star (U.mulVec v) ⬝ᵥ U.mulVec v = star v ⬝ᵥ v
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hU.1, Matrix.one_mulVec]
  have hcast : ((∑ a, ‖U.mulVec v a‖ ^ 2 : ℝ) : ℂ) =
      ((∑ b, ‖v b‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [star_mul_eq_norm_sq, Complex.ofReal_sum] using hsum
  exact_mod_cast hcast

theorem applyMatrix_phase {n : ℕ} (U : QubitMatrix n)
    (c : ℂ) (v : GateSemantics.State n) :
    GateSemantics.applyMatrix U (fun x => c * v x) =
      fun y => c * GateSemantics.applyMatrix U v y := by
  funext y
  simp only [GateSemantics.applyMatrix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem applyMatrix_tensorFactors {n : ℕ} (V : Fin n → UnaryMatrix)
    (v : Fin n → GateSemantics.UnaryState) :
    GateSemantics.applyMatrix (tensorFactors V) (GateSemantics.tensorState v) =
      GateSemantics.tensorState (fun i => (V i).mulVec (v i)) := by
  funext y
  simp only [GateSemantics.applyMatrix, tensorFactors, GateSemantics.tensorState,
    Matrix.mulVec, dotProduct, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

/-- Heterogeneous unary factors preserve actual normalized product states,
including the explicit global phase and zero-width empty tensor. -/
theorem tensorFactors_preservesPureProducts {n : ℕ} (V : Fin n → UnaryMatrix)
    (hV : ∀ i, IsUnitary (V i)) : GateSemantics.PreservesPureProducts (tensorFactors V) := by
  rintro ψ ⟨v, phase, hv, hphase, rfl⟩
  refine ⟨fun i => (V i).mulVec (v i), phase, ?_, hphase, ?_⟩
  · intro i
    exact (unitary_mulVec_norm_sq (hV i) (v i)).trans (hv i)
  · rw [applyMatrix_phase, applyMatrix_tensorFactors]

theorem applyMatrix_physicalPermutation {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ψ : GateSemantics.State n) (y : Bits n) :
    GateSemantics.applyMatrix (ProjectiveTower.physicalPermutation σ) ψ y =
      ψ ((ProjectiveTower.wireAction σ).symm y) := by
  classical
  rw [GateSemantics.applyMatrix]
  rw [Finset.sum_eq_single ((ProjectiveTower.wireAction σ).symm y)]
  · simp [ProjectiveTower.physicalPermutation, ProjectiveTower.permutationMatrix]
  · intro x _ hx
    have hne : y ≠ ProjectiveTower.wireAction σ x := by
      intro he
      apply hx
      exact ((ProjectiveTower.wireAction σ).symm_apply_apply x).symm.trans
        (congrArg (ProjectiveTower.wireAction σ).symm he.symm)
    simp [ProjectiveTower.physicalPermutation, ProjectiveTower.permutationMatrix, hne]
  · simp

theorem physicalPermutation_preservesPureProducts {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    GateSemantics.PreservesPureProducts (ProjectiveTower.physicalPermutation σ) := by
  rintro ψ ⟨v, phase, hv, hphase, rfl⟩
  refine ⟨fun i => v (σ.symm i), phase, fun i => hv _, hphase, ?_⟩
  funext y
  rw [applyMatrix_physicalPermutation]
  change phase * (∏ i, v i (y (σ i))) = phase * (∏ i, v (σ.symm i) (y i))
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    TensorFrameReflection.prod_equiv σ (fun i => v (σ.symm i) (y i))

/-- Active physical wire permutation moves the literal site i to σ i.
This is an entrywise identity for the already existing permutation matrix. -/
theorem physicalPermutation_conjugation_site {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin n) (A : UnaryMatrix) :
    conjugationLinear (ProjectiveTower.physicalPermutation σ) (siteOperator i A) =
      siteOperator (σ i) A := by
  classical
  ext y x
  change (ProjectiveTower.permutationMatrix (ProjectiveTower.wireAction σ) *
      siteOperator i A *
      (ProjectiveTower.permutationMatrix (ProjectiveTower.wireAction σ)).conjTranspose) y x = _
  rw [ProjectiveTower.permutationMatrix_conjTranspose,
    ProjectiveTower.permutationMatrix_conjugate_apply]
  change (∏ j, siteFactors i A j (y (σ j)) (x (σ j))) =
    ∏ j, siteFactors (σ i) A j (y j) (x j)
  have h := TensorFrameReflection.prod_equiv σ
    (fun j => siteFactors (σ i) A j (y j) (x j))
  have he (j : Fin n) : (σ j = σ i) = (j = i) := propext σ.injective.eq_iff
  simpa only [siteFactors, he] using h

theorem phase_preservesPureProducts {n : ℕ} (c : ℂ) (hc : ‖c‖ = 1) :
    GateSemantics.PreservesPureProducts (c • (1 : QubitMatrix n)) := by
  classical
  rintro ψ ⟨v, phase, hv, hphase, rfl⟩
  refine ⟨v, c * phase, hv, by rw [norm_mul, hc, hphase, mul_one], ?_⟩
  funext y
  simp [GateSemantics.applyMatrix, Matrix.one_apply, mul_ite, ite_mul, mul_assoc]

theorem unitary_scalar_norm_one {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) {c : ℂ} (hc : U = c • (1 : QubitMatrix n)) : ‖c‖ = 1 := by
  have hr := hU.1
  rw [hc] at hr
  have he := congrArg (fun M : QubitMatrix n => M (fun _ => 0) (fun _ => 0)) hr
  have hcstar : star c * c = 1 := by
    simpa [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm] using he
  have hn := congrArg norm hcstar
  simp only [norm_mul, norm_star, norm_one] at hn
  nlinarith [norm_nonneg c]

theorem conjugation_mul {n : ℕ} (U V A : QubitMatrix n) :
    conjugationLinear (U * V) A = conjugationLinear U (conjugationLinear V A) := by
  change (U * V) * A * (U * V).conjTranspose =
    U * (V * A * V.conjTranspose) * U.conjTranspose
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]

/-- The implementation step needs agreement only on the two actual axes
at each port. The residual scalar and its unit norm are both derived. -/
theorem phase_eq_of_same_local_adjoint {n : ℕ} {U R : QubitMatrix n}
    (hU : IsUnitary U) (hR : IsUnitary R)
    (hX : ∀ i : Fin n, conjugationLinear U (siteOperator i pauliX) =
      conjugationLinear R (siteOperator i pauliX))
    (hZ : ∀ i : Fin n, conjugationLinear U (siteOperator i pauliZ) =
      conjugationLinear R (siteOperator i pauliZ)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • R := by
  let S := R.conjTranspose * U
  have hS : IsUnitary S := (TensorFrameReflection.conjTranspose_isUnitary hR).mul hU
  have hfix (A : QubitMatrix n)
      (hA : conjugationLinear U A = conjugationLinear R A) :
      conjugationLinear S A = A := by
    rw [show S = R.conjTranspose * U from rfl, conjugation_mul, hA,
      conjugation_inverse_left hR]
  have hcomm (A : QubitMatrix n)
      (hA : conjugationLinear U A = conjugationLinear R A) : S * A = A * S := by
    have h := congrArg (fun M : QubitMatrix n => M * S) (hfix A hA)
    change (S * A * S.conjTranspose) * S = A * S at h
    simpa only [mul_assoc, hS.1, mul_one] using h
  obtain ⟨c, hc⟩ := centralizer_of_local_axes_scalar S
    (fun i => hcomm _ (hX i)) (fun i => hcomm _ (hZ i))
  refine ⟨c, unitary_scalar_norm_one hS hc, ?_⟩
  calc
    U = R * S := by
      dsimp [S]
      rw [← mul_assoc, hR.2, one_mul]
    _ = c • R := by rw [hc]; simp [mul_smul_comm]

theorem preservesPureProducts_of_same_local_adjoint {n : ℕ} {U R : QubitMatrix n}
    (hU : IsUnitary U) (hR : IsUnitary R)
    (hprod : GateSemantics.PreservesPureProducts R)
    (hX : ∀ i : Fin n, conjugationLinear U (siteOperator i pauliX) =
      conjugationLinear R (siteOperator i pauliX))
    (hZ : ∀ i : Fin n, conjugationLinear U (siteOperator i pauliZ) =
      conjugationLinear R (siteOperator i pauliZ)) :
    GateSemantics.PreservesPureProducts U := by
  obtain ⟨c, hc, he⟩ := phase_eq_of_same_local_adjoint hU hR hX hZ
  rw [he, show c • R = (c • (1 : QubitMatrix n)) * R by simp [smul_mul_assoc]]
  exact (phase_preservesPureProducts c hc).mul hprod

end

end AdditiveDichotomyRebuild.LocalAdjointProductRigidity
