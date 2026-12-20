import AdditiveDichotomyRebuild.CommonUnaryFrame

/-!
# A common diagonal frame from local coefficients

Suppose every port coefficient lies in the span of the identity and
one fixed axis. Each operator then commutes with that axis on every
port. A single unary frame sends the axis to `GateSemantics.zPauli`
at every site. Distinct computational strings differ at some port,
so commutation with every such Z forces all off-diagonal entries
to vanish.

The family may be infinite and its operators may have different widths.
The argument includes width zero, zero matrices, scalar coefficients,
and the empty family. It requires no tensor factorization of the input
operators and makes no arithmetic or complexity claim about the frame.
-/

namespace AdditiveDichotomyRebuild.GlobalCommonDiagonal

open GateSemantics (Bit Bits QubitMatrix UnaryFrame inFrame identityFrame zPauli)
open OneSitePauliAlgebra OneSiteCoefficientExtraction HermitianSchmidtExpansion
open PortLocalAxisGeometry LocalPauliLineClassification PortTensorFactorization
open CommonUnaryFrame
open TensorFrameReflection (reindex_mul tensorPower_isUnitary)
open scoped BigOperators Matrix

noncomputable section

/-! ## Literal one-port matrices, with all other ports unchanged -/

def siteFactors {n : ℕ} (i : Fin n) (P : UnaryMatrix) : Fin n → UnaryMatrix :=
  fun j => if j = i then P else 1

def siteOperator {n : ℕ} (i : Fin n) (P : UnaryMatrix) : QubitMatrix n :=
  tensorFactors (siteFactors i P)

/-- This entry formula proves that the tensor product above acts only at i.
The tail equality is equality of all actual other native bits. -/
theorem siteOperator_apply {n : ℕ} (i : Fin n) (P : UnaryMatrix)
    (x y : Bits n) :
    siteOperator i P x y =
      if (fun k : OtherPort i => x k.val) = (fun k : OtherPort i => y k.val)
      then P (x i) (y i) else 0 := by
  classical
  by_cases ht : (fun k : OtherPort i => x k.val) =
      (fun k : OtherPort i => y k.val)
  · rw [if_pos ht]
    change (∏ j : Fin n, siteFactors i P j (x j) (y j)) = P (x i) (y i)
    calc
      (∏ j : Fin n, siteFactors i P j (x j) (y j)) =
          siteFactors i P i (x i) (y i) := by
        apply Finset.prod_eq_single i
        · intro j _ hji
          have he : x j = y j := congrFun ht ⟨j, hji⟩
          simp [siteFactors, hji, he, Matrix.one_apply]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      _ = P (x i) (y i) := by simp [siteFactors]
  · rw [if_neg ht]
    have hk : ∃ k : OtherPort i, x k.val ≠ y k.val := by
      by_contra h
      push_neg at h
      exact ht (funext h)
    obtain ⟨k, hk⟩ := hk
    change (∏ j : Fin n, siteFactors i P j (x j) (y j)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ k.val)
      (by simp [siteFactors, k.property, Matrix.one_apply, hk])

/-- The physical injection of a one-qubit gate at native port i. -/
def singlePort {n : ℕ} (i : Fin n) : GateSemantics.Placement 1 n where
  toFun _ := i
  inj' _ _ _ := Subsingleton.elim _ _

/-- Convert between the unary Bit indexing and the one-wire Bits 1 indexing. -/
def unaryQubitMatrix (P : UnaryMatrix) : QubitMatrix 1 :=
  fun x y => P (x 0) (y 0)

theorem agreeOff_singlePort_iff {n : ℕ} (i : Fin n) (x y : Bits n) :
    GateSemantics.AgreeOff (singlePort i) x y ↔
      (fun k : OtherPort i => x k.val) = (fun k : OtherPort i => y k.val) := by
  constructor
  · intro h
    funext k
    apply h k.val
    rintro ⟨a, ha⟩
    exact k.property (show k.val = i from ha.symm)
  · intro ht j hj
    have hji : j ≠ i := by
      intro hji
      apply hj
      exact ⟨0, show singlePort i 0 = j from hji.symm⟩
    exact congrFun ht ⟨j, hji⟩

/-- The site tensor is the existing actual ordered-placement semantics,
not a new abstract notion of a placed operator. -/
theorem siteOperator_eq_place {n : ℕ} (i : Fin n) (P : UnaryMatrix) :
    siteOperator i P = GateSemantics.place (singlePort i) (unaryQubitMatrix P) := by
  classical
  apply Matrix.ext
  intro x y
  rw [siteOperator_apply]
  have hp (a : Fin 1) : singlePort i a = i := rfl
  by_cases ht : (fun k : OtherPort i => x k.val) = (fun k : OtherPort i => y k.val) <;>
    simp only [GateSemantics.place, agreeOff_singlePort_iff,
      unaryQubitMatrix, GateSemantics.restrict, hp, ht, ite_true, ite_false]

/-- Splitting at the selected actual port gives exactly P tensor identity. -/
theorem portMatrix_siteOperator {n : ℕ} (i : Fin n) (P : UnaryMatrix) :
    portMatrix i (siteOperator i P) =
      tailTensor P (1 : Matrix (PortBits i) (PortBits i) ℂ) := by
  classical
  apply Matrix.ext
  intro p q
  have hp : (fun k : OtherPort i => joinPort i p.1 p.2 k.val) = p.2 := by
    funext k
    exact joinPort_other i p.1 p.2 k
  have hq : (fun k : OtherPort i => joinPort i q.1 q.2 k.val) = q.2 := by
    funext k
    exact joinPort_other i q.1 q.2 k
  rw [portMatrix_apply, siteOperator_apply, hp, hq]
  simp only [joinPort_selected, tailTensor, Matrix.one_apply]
  by_cases h : p.2 = q.2 <;> simp [h]

theorem portMatrix_mul {n : ℕ} (i : Fin n) (T U : QubitMatrix n) :
    portMatrix i (T * U) = portMatrix i T * portMatrix i U := by
  exact reindex_mul (portBitsEquiv i).symm (portBitsEquiv i).symm
    (portBitsEquiv i).symm T U

/-- Independent intermediate indices give the actual Kronecker product
multiplication law. No tensor-functor law is an assumption. -/
theorem tailTensor_mul {α β : Type*} [Fintype α] [Fintype β]
    (A C : Matrix α α ℂ) (B D : Matrix β β ℂ) :
    tailTensor (A * C) (B * D) = tailTensor A B * tailTensor C D := by
  classical
  apply Matrix.ext
  intro p q
  calc
    tailTensor (A * C) (B * D) p q =
        (∑ a : α, A p.1 a * C a q.1) *
          (∑ b : β, B p.2 b * D b q.2) := rfl
    _ = ∑ a : α, ∑ b : β,
        (A p.1 a * B p.2 b) * (C a q.1 * D b q.2) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ s : α × β,
        (A p.1 s.1 * B p.2 s.2) * (C s.1 q.1 * D s.2 q.2) := by
      rw [Fintype.sum_prod_type]
    _ = (tailTensor A B * tailTensor C D) p q := rfl

theorem expandedOperator_eq_sum {κ α : Type*} [Fintype κ]
    (A : κ → UnaryMatrix) (B : κ → Matrix α α ℂ) :
    expandedOperator A B = ∑ a, tailTensor (A a) (B a) := by
  apply Matrix.ext
  intro p q
  simp only [expandedOperator, tailTensor, Matrix.sum_apply]

/-! ## A coefficient plane gives commutation with the placed axis -/

theorem axis_plane_commutes {P M : UnaryMatrix}
    (hM : ∃ c d : ℝ, M = (c : ℂ) • (1 : UnaryMatrix) + (d : ℂ) • P) :
    M * P = P * M := by
  obtain ⟨c, d, rfl⟩ := hM
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- The real commutant is constructed from the actual matrix equation. -/
def axisCommutant (P : UnaryMatrix) : Submodule ℝ UnaryMatrix where
  carrier := {M | M * P = P * M}
  zero_mem' := by simp
  add_mem' := by
    intro M N hM hN
    change (M + N) * P = P * (M + N)
    rw [add_mul, mul_add, hM, hN]
  smul_mem' := by
    intro c M hM
    change (c • M) * P = P * (c • M)
    simpa only [smul_mul_assoc, mul_smul_comm] using
      congrArg (fun K : UnaryMatrix => c • K) hM

/-- This uses literal real-span containment alone, without assuming
coefficient coordinates or their individual affine decompositions. -/
theorem axis_span_le_commutant (P : UnaryMatrix) :
    Submodule.span ℝ ({(1 : UnaryMatrix), P} : Set UnaryMatrix) ≤ axisCommutant P := by
  apply Submodule.span_le.mpr
  intro M hM
  have hm : M = 1 ∨ M = P := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hM
  rcases hm with rfl | rfl
  · change (1 : UnaryMatrix) * P = P * 1
    simp
  · rfl

/-- An intermediate lemma accepts an expansion only to use its exact
matrix equation. The end-to-end physical-family theorems below construct
all such expansions internally. No tail independence is needed here. -/
theorem port_coefficients_commute_site {n r : ℕ}
    (i : Fin n) (T : QubitMatrix n) (P : UnaryMatrix)
    (A : Fin r → UnaryMatrix)
    (B : Fin r → Matrix (PortBits i) (PortBits i) ℂ)
    (hexp : portMatrix i T = expandedOperator A B)
    (hcomm : ∀ a, A a * P = P * A a) :
    T * siteOperator i P = siteOperator i P * T := by
  apply portMatrix_injective i
  rw [portMatrix_mul, portMatrix_mul, hexp, portMatrix_siteOperator,
    expandedOperator_eq_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← tailTensor_mul, ← tailTensor_mul, mul_one, one_mul, hcomm a]

theorem port_axis_plane_commutes_site {n r : ℕ}
    (i : Fin n) (T : QubitMatrix n) (P : UnaryMatrix)
    (A : Fin r → UnaryMatrix)
    (B : Fin r → Matrix (PortBits i) (PortBits i) ℂ)
    (hexp : portMatrix i T = expandedOperator A B)
    (hplane : ∀ a, ∃ c d : ℝ,
      A a = (c : ℂ) • (1 : UnaryMatrix) + (d : ℂ) • P) :
    T * siteOperator i P = siteOperator i P * T :=
  port_coefficients_commute_site i T P A B hexp
    (fun a => axis_plane_commutes (hplane a))

/-! ## The SAME unary frame conjugates every actual site -/

theorem inFrame_mul {n : ℕ} (V : UnaryFrame) (T U : QubitMatrix n) :
    inFrame V (T * U) = inFrame V T * inFrame V U := by
  have hV := tensorPower_isUnitary V.unitary n
  calc
    inFrame V (T * U) =
        (GateSemantics.tensorPower V.matrix n).conjTranspose * T *
          (GateSemantics.tensorPower V.matrix n *
            (GateSemantics.tensorPower V.matrix n).conjTranspose) * U *
          GateSemantics.tensorPower V.matrix n := by
      rw [hV.2]
      simp only [inFrame, mul_one, mul_assoc]
    _ = inFrame V T * inFrame V U := by simp only [inFrame, mul_assoc]

theorem inFrame_siteOperator {n : ℕ} (V : UnaryFrame) (i : Fin n)
    (P : UnaryMatrix) :
    inFrame V (siteOperator i P) = siteOperator i (unaryConj V P) := by
  rw [siteOperator, inFrame_tensorFactors]
  apply congrArg tensorFactors
  funext j
  by_cases hji : j = i <;> simp [siteFactors, hji, unaryConj_one]

private theorem bit_eq_zero_or_one (b : Bit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-- Identifies the lifted physical Z with the existing concrete Pauli
matrix, including its input-bit sign convention. -/
theorem siteOperator_pauliZ {n : ℕ} (i : Fin n) :
    siteOperator i pauliZ = zPauli i := by
  classical
  apply Matrix.ext
  intro x y
  by_cases hxy : x = y
  · subst y
    rw [siteOperator_apply]
    simp only [ite_true, zPauli]
    rcases bit_eq_zero_or_one (x i) with hx | hx <;> simp [pauliZ, hx]
  · have hz : zPauli i x y = 0 := by simp [zPauli, hxy]
    rw [hz, siteOperator_apply]
    by_cases ht : (fun k : OtherPort i => x k.val) =
        (fun k : OtherPort i => y k.val)
    · rw [if_pos ht]
      have hi : x i ≠ y i := by
        intro hi
        apply hxy
        funext j
        by_cases hji : j = i
        · simpa only [hji] using hi
        · exact congrFun ht ⟨j, hji⟩
      rcases bit_eq_zero_or_one (x i) with hx | hx <;>
        rcases bit_eq_zero_or_one (y i) with hy | hy <;> simp_all [pauliZ]
    · rw [if_neg ht]

theorem framed_commutes_zPauli {n : ℕ} (V : UnaryFrame)
    (P : UnaryMatrix) (hP : unaryConj V P = pauliZ)
    (T : QubitMatrix n) (i : Fin n)
    (hcomm : T * siteOperator i P = siteOperator i P * T) :
    inFrame V T * zPauli i = zPauli i * inFrame V T := by
  have h := congrArg (inFrame V) hcomm
  simpa only [inFrame_mul, inFrame_siteOperator, hP, siteOperator_pauliZ] using h

/-! ## Distinct computational strings are separated by some actual Z_i -/

theorem mul_zPauli_apply {n : ℕ} (T : QubitMatrix n) (i : Fin n)
    (x y : Bits n) :
    (T * zPauli i) x y = T x y * (if y i = 0 then 1 else -1) := by
  classical
  simp [Matrix.mul_apply, zPauli, mul_ite]

theorem zPauli_mul_apply {n : ℕ} (T : QubitMatrix n) (i : Fin n)
    (x y : Bits n) :
    (zPauli i * T) x y = (if x i = 0 then 1 else -1) * T x y := by
  classical
  simp [Matrix.mul_apply, zPauli, ite_mul]

/-- This is entrywise diagonality of the actual matrix, not simultaneous
diagonalizability in an unspecified basis. No unitarity of T is needed. -/
theorem diagonal_of_commutes_zPauli {n : ℕ} (T : QubitMatrix n)
    (hcomm : ∀ i : Fin n, T * zPauli i = zPauli i * T) :
    IsDiagonal T := by
  classical
  intro x y hxy
  have hi : ∃ i : Fin n, x i ≠ y i := by
    by_contra h
    push_neg at h
    exact hxy (funext h)
  obtain ⟨i, hi⟩ := hi
  have he := congrArg (fun M : QubitMatrix n => M x y) (hcomm i)
  rw [mul_zPauli_apply, zPauli_mul_apply] at he
  rcases bit_eq_zero_or_one (x i) with hx | hx <;>
    rcases bit_eq_zero_or_one (y i) with hy | hy
  · exact False.elim (hi (hx.trans hy.symm))
  · have hy0 : y i ≠ 0 := by rw [hy]; decide
    rw [if_neg hy0, if_pos hx] at he
    linear_combination (-1 / 2 : ℂ) * he
  · have hx0 : x i ≠ 0 := by rw [hx]; decide
    rw [if_pos hy, if_neg hx0] at he
    linear_combination (1 / 2 : ℂ) * he
  · exact False.elim (hi (hx.trans hy.symm))

/-- Once P is sent to Z, all widths use the literal tensor power of that
one V. At n=0 the all-port premise is empty and Bits 0 is a singleton. -/
theorem inFrame_diagonal_of_port_commutation {n : ℕ}
    (V : UnaryFrame) (P : UnaryMatrix) (hP : unaryConj V P = pauliZ)
    (T : QubitMatrix n)
    (hcomm : ∀ i : Fin n, T * siteOperator i P = siteOperator i P * T) :
    IsDiagonal (inFrame V T) :=
  diagonal_of_commutes_zPauli _ (fun i => framed_commutes_zPauli V P hP T i (hcomm i))

/-! ## The common-plane branch for an arbitrary family -/

/-- Literal containment of every actual port coefficient space in the
same real span {I,P} suffices. The proof does not ask for affine
coordinates, a global tensor factorization, or a diagonalization witness. -/
theorem family_port_spans_common_diagonal
    {ι : Type*} (width : ι → ℕ) (T : (t : ι) → QubitMatrix (width t))
    (r : FamilyPort width → ℕ)
    (A : (p : FamilyPort width) → Fin (r p) → UnaryMatrix)
    (B : (p : FamilyPort width) → Fin (r p) →
      Matrix (PortBits p.2) (PortBits p.2) ℂ)
    (hexp : ∀ p, portMatrix p.2 (T p.1) = expandedOperator (A p) (B p))
    (P : UnaryMatrix) (hP : IsUnaryAxis P)
    (hspan : ∀ p, Submodule.span ℝ (Set.range (A p)) ≤
      Submodule.span ℝ ({(1 : UnaryMatrix), P} : Set UnaryMatrix)) :
    ∃ V : UnaryFrame, ∀ t, IsDiagonal (inFrame V (T t)) := by
  obtain ⟨V, hV⟩ := exists_axis_frame hP
  refine ⟨V, ?_⟩
  intro t
  apply inFrame_diagonal_of_port_commutation V P hV
  intro i
  apply port_coefficients_commute_site i (T t) P
    (A ⟨t, i⟩) (B ⟨t, i⟩) (hexp ⟨t, i⟩)
  intro a
  exact axis_span_le_commutant P
    (hspan ⟨t, i⟩ (Submodule.subset_span ⟨a, rfl⟩))

/-- One unary frame is chosen OUTSIDE every operator/width/port index.
The hypotheses describe actual port expansions, not global factorization.
The source-level physical wrappers below construct these expansions. -/
theorem family_common_axis_plane_diagonal
    {ι : Type*} (width : ι → ℕ) (T : (t : ι) → QubitMatrix (width t))
    (r : FamilyPort width → ℕ)
    (A : (p : FamilyPort width) → Fin (r p) → UnaryMatrix)
    (B : (p : FamilyPort width) → Fin (r p) →
      Matrix (PortBits p.2) (PortBits p.2) ℂ)
    (hexp : ∀ p, portMatrix p.2 (T p.1) = expandedOperator (A p) (B p))
    (hplane : FamilyCommonAxisPlane r A) :
    ∃ V : UnaryFrame, ∀ t, IsDiagonal (inFrame V (T t)) := by
  obtain ⟨P, hP, _, hspan⟩ := hplane
  exact family_port_spans_common_diagonal width T r A B hexp P hP hspan

/-- The final assertion of `lem:pr-overlap`: every physical one-site
overlap commuting gives an actual common-diagonal frame. Only the actual
operators and their physical overlap equations are inputs. -/
theorem actual_family_commuting_common_diagonal
    {ι : Type*} (width : ι → ℕ) (T : (t : ι) → QubitMatrix (width t))
    (hT : ∀ t, TailHermitian (T t))
    (hoverlap : ∀ t u, PhysicalOverlapCommutes (T t) (T u)) :
    ∃ V : UnaryFrame, ∀ t, IsDiagonal (inFrame V (T t)) := by
  obtain ⟨r, A, B, P, hP, hexp, _, _, _, hAP, hspan⟩ :=
    family_common_axis_plane width T hT hoverlap
  exact family_common_axis_plane_diagonal width T r A B hexp
    ⟨P, hP, hAP, hspan⟩

/-- Replace precisely the common-plane branch of the actual local
dichotomy by global diagonality. The other branch is left as the concrete
local four-lines data, for the separate tensor-factorization proof. All
expansions and independence witnesses are constructed internally. -/
theorem actual_family_diagonal_or_four_lines
    {ι : Type*} (width : ι → ℕ) (T : (t : ι) → QubitMatrix (width t))
    (hT : ∀ t, TailHermitian (T t))
    (hoverlap : ∀ t u, PhysicalOverlapSigned (T t) (T u)) :
    (∃ V : UnaryFrame, ∀ t, IsDiagonal (inFrame V (T t))) ∨
      ∃ r : FamilyPort width → ℕ,
        ∃ A : (p : FamilyPort width) → Fin (r p) → UnaryMatrix,
        ∃ B : (p : FamilyPort width) → Fin (r p) →
          Matrix (PortBits p.2) (PortBits p.2) ℂ,
          (∀ p, portMatrix p.2 (T p.1) = expandedOperator (A p) (B p)) ∧
          (∀ p a, Hermitian (A p a)) ∧
          (∀ p a, TailHermitian (B p a)) ∧
          (∀ p, LinearIndependent ℝ (B p)) ∧ FamilyFourPauliLines r A := by
  obtain ⟨r, A, B, hexp, hAH, hBH, hBI, hlocal⟩ :=
    actual_family_local_dichotomy width T hT hoverlap
  rcases hlocal with hplane | hlines
  · exact Or.inl (family_common_axis_plane_diagonal width T r A B hexp hplane)
  · exact Or.inr ⟨r, A, B, hexp, hAH, hBH, hBI, hlines⟩

/-! ## The full physical-overlap conclusions -/

/-- The full common-frame conclusion of the original one-site overlap lemma.
Every port expansion, independence witness, local axis, and common frame is
constructed from the actual Hermitian operators and physical signed overlaps. -/
theorem actual_family_common_frame_rigidity
    {ι : Type*} (width : ι → ℕ) (T : (t : ι) → QubitMatrix (width t))
    (hT : ∀ t, TailHermitian (T t))
    (hoverlap : ∀ t u, PhysicalOverlapSigned (T t) (T u)) :
    (∃ V : UnaryFrame, ∀ t, IsDiagonal (inFrame V (T t))) ∨
      (∃ V : UnaryFrame, ∀ t, ∃ label : Fin (width t) → LineLabel, ∃ c : ℝ,
        inFrame V (T t) =
          (c : ℂ) • tensorFactors (fun i => standardLineGenerator (label i))) := by
  rcases actual_family_plane_or_pauli_tensor width T hT hoverlap with hplane | htensor
  · obtain ⟨r, A, B, hexp, hcommon⟩ := hplane
    exact Or.inl (family_common_axis_plane_diagonal width T r A B hexp hcommon)
  · exact Or.inr (family_pauli_tensors_have_frame width T htensor)

/-- For actual Hermitian unitaries, the common-frame Pauli-tensor coefficient
is a sign, as asserted in the original overlap lemma. -/
theorem actual_unitary_family_common_frame_rigidity
    {ι : Type*} (width : ι → ℕ) (T : (t : ι) → QubitMatrix (width t))
    (hTH : ∀ t, TailHermitian (T t)) (hTU : ∀ t, GateSemantics.IsUnitary (T t))
    (hoverlap : ∀ t u, PhysicalOverlapSigned (T t) (T u)) :
    (∃ V : UnaryFrame, ∀ t, IsDiagonal (inFrame V (T t))) ∨
      (∃ V : UnaryFrame, ∀ t, ∃ label : Fin (width t) → LineLabel, ∃ c : ℝ,
        (c = 1 ∨ c = -1) ∧ inFrame V (T t) =
          (c : ℂ) • tensorFactors (fun i => standardLineGenerator (label i))) := by
  rcases actual_family_plane_or_pauli_tensor width T hTH hoverlap with hplane | htensor
  · obtain ⟨r, A, B, hexp, hcommon⟩ := hplane
    exact Or.inl (family_common_axis_plane_diagonal width T r A B hexp hcommon)
  · exact Or.inr (unitary_family_pauli_tensors_have_frame width T hTH hTU htensor)

/-! ## Explicit boundary checks -/

/-- Scalar-only coefficient spaces can retain the identity frame. -/
theorem scalar_coefficients_diagonal_identity
    {ι : Type*} (width : ι → ℕ) (T : (t : ι) → QubitMatrix (width t))
    (r : FamilyPort width → ℕ)
    (A : (p : FamilyPort width) → Fin (r p) → UnaryMatrix)
    (B : (p : FamilyPort width) → Fin (r p) →
      Matrix (PortBits p.2) (PortBits p.2) ℂ)
    (hexp : ∀ p, portMatrix p.2 (T p.1) = expandedOperator (A p) (B p))
    (hscalar : ∀ p a, InRealLine (A p a) 1) :
    ∀ t, IsDiagonal (inFrame identityFrame (T t)) := by
  intro t
  apply inFrame_diagonal_of_port_commutation identityFrame pauliZ
    (unaryConj_identity pauliZ)
  intro i
  apply port_axis_plane_commutes_site i (T t) pauliZ
    (A ⟨t, i⟩) (B ⟨t, i⟩) (hexp ⟨t, i⟩)
  intro a
  obtain ⟨c, hc⟩ := hscalar ⟨t, i⟩ a
  exact ⟨c, 0, by simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hc⟩

/-- An empty operator family has an explicit witness and no selected
coefficient or nonscalar port. -/
theorem empty_family_diagonal_identity
    {ι : Type*} [IsEmpty ι] (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t)) :
    ∀ t, IsDiagonal (inFrame identityFrame (T t)) := by
  intro t
  exact isEmptyElim t

/-- There is one empty computational string, so every width-zero matrix is
scalar. The global frame acts trivially; Hermiticity is not needed here. -/
theorem width_zero_scalar (V : UnaryFrame) (T : QubitMatrix 0) :
    ∃ c : ℂ, inFrame V T = c • (1 : QubitMatrix 0) := by
  let e : Bits 0 := Fin.elim0
  refine ⟨T e e, ?_⟩
  rw [inFrame_width_zero]
  apply Matrix.ext
  intro x y
  have hx : x = e := Subsingleton.elim _ _
  have hy : y = e := Subsingleton.elim _ _
  simp [hx, hy, Matrix.one_apply]

/-- In the Hermitian width-zero case that scalar is real, in every frame. -/
theorem width_zero_hermitian_real_scalar (V : UnaryFrame) (T : QubitMatrix 0)
    (hT : TailHermitian T) :
    ∃ c : ℝ, inFrame V T = (c : ℂ) • (1 : QubitMatrix 0) := by
  rw [inFrame_width_zero]
  exact zero_width_hermitian_scalar T hT

end

end AdditiveDichotomyRebuild.GlobalCommonDiagonal
