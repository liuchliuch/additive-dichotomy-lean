import AdditiveDichotomyRebuild.TransverseControlReductionCoordinates
import AdditiveDichotomyRebuild.TensorMonomialReflection

namespace AdditiveDichotomyRebuild.TransverseControlReduction
open GateSemantics OneSitePauliAlgebra
open scoped BigOperators Matrix Kronecker
noncomputable section
set_option maxHeartbeats 600000

variable {α : Type*} [Fintype α] [DecidableEq α]

def antisymmetricTensor (B C : Matrix α α ℂ) : Matrix (α × α) (α × α) ℂ :=
  B ⊗ₖ C - C ⊗ₖ B

def tensorVector (v w : α → ℂ) : α × α → ℂ := fun p => v p.1 * w p.2

theorem kronecker_mul_tensorVector (B C : Matrix α α ℂ) (v w : α → ℂ) :
    (B ⊗ₖ C).mulVec (tensorVector v w) = tensorVector (B.mulVec v) (C.mulVec w) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    tensorVector, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem tensorVector_self_ne_zero {v : α → ℂ} (hv : v ≠ 0) : tensorVector v v ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  intro hz
  have h := congrFun hz (i, i)
  exact mul_ne_zero hi hi h

/-- Every complex matrix pencil has a nonzero vector whose two images
are dependent. This is only a singularity witness, never an ancillary state. -/
theorem exists_dependent_images [Nonempty α] (B C : Matrix α α ℂ) :
    ∃ v : α → ℂ, v ≠ 0 ∧ (B.mulVec v = 0 ∨ ∃ c : ℂ, C.mulVec v = c • B.mulVec v) := by
  by_cases hB : IsUnit B
  · obtain ⟨u, rfl⟩ := hB
    let F := ((↑u⁻¹ : Matrix α α ℂ) * C).mulVecLin
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue F
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    refine ⟨v, hv.2, Or.inr ⟨c, ?_⟩⟩
    have he : ((↑u⁻¹ : Matrix α α ℂ) * C).mulVec v = c • v := hv.apply_eq_smul
    have hh := congrArg (fun w => (↑u : Matrix α α ℂ).mulVec w) he
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul, ← mul_assoc, Units.mul_inv,
      one_mul] at hh
    exact hh
  · have hni : ¬ Function.Injective B.mulVec := fun h => hB (Matrix.mulVec_injective_iff_isUnit.mp h)
    simp only [Function.Injective] at hni
    push Not at hni
    obtain ⟨v, w, he, hne⟩ := hni
    exact ⟨v - w, sub_ne_zero.mpr hne, Or.inl (by rw [Matrix.mulVec_sub, he, sub_self])⟩

/-- The antisymmetric tensor is singular even without assuming commutation.
The exhibited kernel vector is a tensor square of a nonzero pencil vector. -/
theorem antisymmetricTensor_singular [Nonempty α] (B C : Matrix α α ℂ) :
    ¬ IsUnit (antisymmetricTensor B C) := by
  obtain ⟨v, hv, hdep⟩ := exists_dependent_images B C
  have hk : (antisymmetricTensor B C).mulVec (tensorVector v v) = 0 := by
    rw [antisymmetricTensor, Matrix.sub_mulVec, kronecker_mul_tensorVector,
      kronecker_mul_tensorVector]
    rcases hdep with hb | ⟨c, hc⟩
    · ext ⟨i, j⟩
      simp [tensorVector, hb]
    · ext ⟨i, j⟩
      simp only [Pi.sub_apply, tensorVector, hc, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
  intro hu
  apply tensorVector_self_ne_zero hv
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    (hk.trans (Matrix.mulVec_zero _).symm)

/-- A nonzero pivot extracts an actual proportionality scalar from a
vanishing antisymmetric tensor. -/
theorem antisymmetricTensor_eq_zero_proportional {B C : Matrix α α ℂ}
    (hB : B ≠ 0) (hz : antisymmetricTensor B C = 0) : ∃ c : ℂ, C = c • B := by
  obtain ⟨a, b, hab⟩ : ∃ a b, B a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hB (by ext a b; exact h a b)
  refine ⟨C a b / B a b, ?_⟩
  ext i j
  have h := congrArg (fun M => M (a, i) (b, j)) hz
  simp only [antisymmetricTensor, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.zero_apply] at h
  simp only [Matrix.smul_apply, smul_eq_mul]
  apply (mul_left_cancel₀ hab)
  field_simp
  linear_combination h

theorem antisymmetricTensor_hermitian {B C : Matrix α α ℂ}
    (hB : B.conjTranspose = B) (hC : C.conjTranspose = C) :
    (antisymmetricTensor B C).conjTranspose = antisymmetricTensor B C := by
  simp only [antisymmetricTensor, Matrix.conjTranspose_sub, Matrix.conjTranspose_kronecker,
    hB, hC]

/-- Actual two copies sharing their head and with disjoint tails. -/
def firstTail (B C : Matrix α α ℂ) : Matrix (Bit × (α × α)) (Bit × (α × α)) ℂ :=
  pauliX ⊗ₖ (B ⊗ₖ 1) + pauliY ⊗ₖ (C ⊗ₖ 1)

def secondTail (B C : Matrix α α ℂ) : Matrix (Bit × (α × α)) (Bit × (α × α)) ℂ :=
  pauliX ⊗ₖ (1 ⊗ₖ B) + pauliY ⊗ₖ (1 ⊗ₖ C)

/-- The head computational pin produces the antisymmetric tensor. -/
theorem common_head_bracket (B C : Matrix α α ℂ) :
    hermitianBracket (firstTail B C) (secondTail B C) =
      (-2 : ℂ) • (pauliZ ⊗ₖ antisymmetricTensor B C) := by
  simp only [hermitianBracket, firstTail, secondTail, antisymmetricTensor,
    add_mul, mul_add, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    DualRailHopping.XX, DualRailHopping.YY, DualRailHopping.XY, DualRailHopping.YX]
  ext ⟨b, ⟨i,j⟩⟩ ⟨c, ⟨k,l⟩⟩
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.kronecker_apply, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]

def pinHead (A : Matrix (Bit × (α × α)) (Bit × (α × α)) ℂ) (b : Bit) :
    Matrix (α × α) (α × α) ℂ := fun y x => A (b, y) (b, x)

theorem pin_common_head_bracket (B C : Matrix α α ℂ) :
    pinHead (hermitianBracket (firstTail B C) (secondTail B C)) 0 =
      (-2 : ℂ) • antisymmetricTensor B C := by
  rw [common_head_bracket]
  ext y x
  simp [pinHead, Matrix.kronecker_apply, pauliZ]

theorem hermitian_complex_proportional_real {B C : Matrix α α ℂ}
    (hB : B ≠ 0) (hBH : B.conjTranspose = B) (hCH : C.conjTranspose = C)
    {c : ℂ} (hc : C = c • B) : ∃ r : ℝ, C = (r : ℂ) • B := by
  have hs := congrArg Matrix.conjTranspose hc
  rw [hCH, Matrix.conjTranspose_smul, hBH, hc] at hs
  have hr : c = star c := (smul_left_injective ℂ hB) hs
  have hi := congrArg Complex.im hr
  simp only [Complex.star_def, Complex.conj_im] at hi
  have hcim : c.im = 0 := by linarith
  have hcre : c = (c.re : ℂ) := by apply Complex.ext <;> simp [hcim]
  exact ⟨c.re, hc.trans (congrArg (fun z : ℂ => z • B) hcre)⟩

theorem antisymmetricTensor_nonzero_of_real_independent {B C : Matrix α α ℂ}
    (hB : B ≠ 0) (hBH : B.conjTranspose = B) (hCH : C.conjTranspose = C)
    (hind : ¬ ∃ r : ℝ, C = (r : ℂ) • B) : antisymmetricTensor B C ≠ 0 := by
  intro hz
  obtain ⟨c, hc⟩ := antisymmetricTensor_eq_zero_proportional hB hz
  exact hind (hermitian_complex_proportional_real hB hBH hCH hc)

/-- Consecutive ordered computational wire blocks, with no change of frame. -/
def antisymmetricQubits {n : ℕ} (B C : QubitMatrix n) : QubitMatrix (n + n) :=
  (antisymmetricTensor B C).submatrix (TensorMonomialReflection.bitsBlockEquiv n n)
    (TensorMonomialReflection.bitsBlockEquiv n n)

theorem antisymmetricQubits_singular {n : ℕ} (B C : QubitMatrix n) :
    ¬ IsUnit (antisymmetricQubits B C) := by
  rw [antisymmetricQubits, Matrix.isUnit_submatrix_equiv]
  exact antisymmetricTensor_singular B C

theorem antisymmetricQubits_hermitian {n : ℕ} {B C : QubitMatrix n}
    (hB : B.conjTranspose = B) (hC : C.conjTranspose = C) :
    (antisymmetricQubits B C).conjTranspose = antisymmetricQubits B C := by
  rw [antisymmetricQubits, Matrix.conjTranspose_submatrix, antisymmetricTensor_hermitian hB hC]

theorem antisymmetricQubits_ne_zero {n : ℕ} {B C : QubitMatrix n}
    (h : antisymmetricTensor B C ≠ 0) : antisymmetricQubits B C ≠ 0 := by
  intro hz
  apply h
  ext y x
  have he := congrArg (fun M => M
    ((TensorMonomialReflection.bitsBlockEquiv n n).symm y)
    ((TensorMonomialReflection.bitsBlockEquiv n n).symm x)) hz
  simpa only [antisymmetricQubits, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Matrix.zero_apply] using he

theorem supported_transverse {n : ℕ} {B : QubitMatrix n}
    (hB : SupportedOnFlip flipAll B) : ComputationalSlicing.IsTransverse B := by
  rintro y x ⟨i, hi⟩
  apply hB y x
  intro h
  have hh := congrFun h i
  change y i = flipBit (x i) at hh
  rw [hi] at hh
  generalize x i = a at hh
  fin_cases a <;> simp [flipBit] at hh

theorem antisymmetricQubits_transverse {n : ℕ} {B C : QubitMatrix n}
    (hB : ComputationalSlicing.IsTransverse B) (hC : ComputationalSlicing.IsTransverse C) :
    ComputationalSlicing.IsTransverse (antisymmetricQubits B C) := by
  rintro y x ⟨i, hi⟩
  change B (fun j => y (TensorMonomialReflection.leftIndex j))
      (fun j => x (TensorMonomialReflection.leftIndex j)) *
      C (fun j => y (TensorMonomialReflection.rightIndex j))
        (fun j => x (TensorMonomialReflection.rightIndex j)) -
    C (fun j => y (TensorMonomialReflection.leftIndex j))
      (fun j => x (TensorMonomialReflection.leftIndex j)) *
      B (fun j => y (TensorMonomialReflection.rightIndex j))
        (fun j => x (TensorMonomialReflection.rightIndex j)) = 0
  by_cases h : i.val < n
  · let j : Fin n := ⟨i.val, h⟩
    have he : TensorMonomialReflection.leftIndex (m := n) j = i := by ext; rfl
    have hb := hB (fun k => y (TensorMonomialReflection.leftIndex k))
      (fun k => x (TensorMonomialReflection.leftIndex k)) ⟨j, by simpa only [he] using hi⟩
    have hc := hC (fun k => y (TensorMonomialReflection.leftIndex k))
      (fun k => x (TensorMonomialReflection.leftIndex k)) ⟨j, by simpa only [he] using hi⟩
    simp only [hb, hc, zero_mul, sub_self]
  · let j : Fin n := ⟨i.val - n, by omega⟩
    have he : TensorMonomialReflection.rightIndex (n := n) j = i := by
      apply Fin.ext
      change n + (i.val - n) = i.val
      omega
    have hb := hB (fun k => y (TensorMonomialReflection.rightIndex k))
      (fun k => x (TensorMonomialReflection.rightIndex k)) ⟨j, by simpa only [he] using hi⟩
    have hc := hC (fun k => y (TensorMonomialReflection.rightIndex k))
      (fun k => x (TensorMonomialReflection.rightIndex k)) ⟨j, by simpa only [he] using hi⟩
    simp only [hb, hc, mul_zero, sub_self]

/-- Any port with two real-independent slices gives the nonzero singular
transverse matrix used for the second stage of the original reduction. -/
theorem independent_port_gives_singular_transverse {n : ℕ} {A : QubitMatrix (n + 1)}
    (hT : ComputationalSlicing.IsTransverse A) (hH : A.conjTranspose = A)
    (i : Fin (n + 1)) (hX : portX A i ≠ 0)
    (hind : ¬ ∃ r : ℝ, portY A i = (r : ℂ) • portX A i) :
    ComputationalSlicing.IsTransverse (antisymmetricQubits (portX A i) (portY A i)) ∧
    (antisymmetricQubits (portX A i) (portY A i)).conjTranspose =
      antisymmetricQubits (portX A i) (portY A i) ∧
    antisymmetricQubits (portX A i) (portY A i) ≠ 0 ∧
    ¬ IsUnit (antisymmetricQubits (portX A i) (portY A i)) := by
  refine ⟨antisymmetricQubits_transverse (supported_transverse (portX_supported hT i))
    (supported_transverse (portY_supported hT i)),
    antisymmetricQubits_hermitian (portX_hermitian hH i) (portY_hermitian hH i), ?_,
    antisymmetricQubits_singular _ _⟩
  exact antisymmetricQubits_ne_zero (antisymmetricTensor_nonzero_of_real_independent hX
    (portX_hermitian hH i) (portY_hermitian hH i) hind)

/-- The second singular reduction is applied to the explicitly produced
antisymmetric tensor, for any original width at least two. -/
theorem independent_port_second_stage_hopping {n : ℕ} {A : QubitMatrix (n + 2)}
    (hT : ComputationalSlicing.IsTransverse A) (hH : A.conjTranspose = A)
    (i : Fin (n + 2)) (hX : portX A i ≠ 0)
    (hind : ¬ ∃ r : ℝ, portY A i = (r : ℂ) • portX A i) :
    ∃ j : Fin ((n + 1) + (n + 1)), ∃ s : Bits ((n + 1) + n), ∃ c : ℝ, c ≠ 0 ∧
      (c⁻¹ : ℂ) • pinTail (hermitianBracket
        (firstOverlap (n := (n + 1) + n) (antisymmetricQubits (portX (n := n + 1) A i) (portY (n := n + 1) A i)) j)
        (secondOverlap (n := (n + 1) + n) (antisymmetricQubits (portX (n := n + 1) A i) (portY (n := n + 1) A i)) j)) s =
        DualRailHopping.hopping := by
  obtain ⟨ht, hh, hz, hs⟩ := independent_port_gives_singular_transverse hT hH i hX hind
  exact singular_transverse_actual_overlap_hopping ht hh hz hs

/-- The original A on the common head and the first tail block. -/
def firstTailOverlap {n : ℕ} (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) :
    Matrix (Bit × (Bits n × Bits n)) (Bit × (Bits n × Bits n)) ℂ :=
  fun y x => if y.2.2 = x.2.2 then
    A (Fin.insertNth i y.1 y.2.1) (Fin.insertNth i x.1 x.2.1) else 0

/-- The other original copy on the same head and the second tail block. -/
def secondTailOverlap {n : ℕ} (A : QubitMatrix (n + 1)) (i : Fin (n + 1)) :
    Matrix (Bit × (Bits n × Bits n)) (Bit × (Bits n × Bits n)) ℂ :=
  fun y x => if y.2.1 = x.2.1 then
    A (Fin.insertNth i y.1 y.2.2) (Fin.insertNth i x.1 x.2.2) else 0

theorem firstTailOverlap_eq {n : ℕ} {A : QubitMatrix (n + 1)}
    (hT : ComputationalSlicing.IsTransverse A) (i : Fin (n + 1)) :
    firstTailOverlap A i = firstTail (portX A i) (portY A i) := by
  ext ⟨a, ⟨y,z⟩⟩ ⟨b, ⟨x,w⟩⟩
  have he := congrArg (fun M => M (a, y) (b, x)) (transverse_port_decomposition hT i)
  change A (Fin.insertNth i a y) (Fin.insertNth i b x) = _ at he
  by_cases h : z = w
  · subst w
    simpa [firstTailOverlap, firstTail, headTail, Matrix.kronecker_apply] using he
  · simp [firstTailOverlap, firstTail, Matrix.kronecker_apply, Matrix.one_apply, h]

theorem secondTailOverlap_eq {n : ℕ} {A : QubitMatrix (n + 1)}
    (hT : ComputationalSlicing.IsTransverse A) (i : Fin (n + 1)) :
    secondTailOverlap A i = secondTail (portX A i) (portY A i) := by
  ext ⟨a, ⟨y,z⟩⟩ ⟨b, ⟨x,w⟩⟩
  have he := congrArg (fun M => M (a, z) (b, w)) (transverse_port_decomposition hT i)
  change A (Fin.insertNth i a z) (Fin.insertNth i b w) = _ at he
  by_cases h : y = x
  · subst x
    simpa [secondTailOverlap, secondTail, headTail, Matrix.kronecker_apply] using he
  · simp [secondTailOverlap, secondTail, Matrix.kronecker_apply, Matrix.one_apply, h]

def pinHeadQubits {n : ℕ}
    (A : Matrix (Bit × (Bits n × Bits n)) (Bit × (Bits n × Bits n)) ℂ) (b : Bit) :
    QubitMatrix (n + n) := (pinHead A b).submatrix
      (TensorMonomialReflection.bitsBlockEquiv n n) (TensorMonomialReflection.bitsBlockEquiv n n)

/-- The first stage is a computational pin of two original copies. Its
fixed real rescaling equals the explicitly constructed antisymmetric tensor. -/
theorem actual_common_head_extracts_antisymmetric {n : ℕ} {A : QubitMatrix (n + 1)}
    (hT : ComputationalSlicing.IsTransverse A) (i : Fin (n + 1)) :
    (-1 / 2 : ℂ) • pinHeadQubits
      (hermitianBracket (firstTailOverlap A i) (secondTailOverlap A i)) 0 =
        antisymmetricQubits (portX A i) (portY A i) := by
  rw [firstTailOverlap_eq hT, secondTailOverlap_eq hT]
  change (-1 / 2 : ℂ) • (pinHead (hermitianBracket
    (firstTail (portX A i) (portY A i)) (secondTail (portX A i) (portY A i))) 0).submatrix _ _ = _
  rw [pin_common_head_bracket]
  ext y x
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, antisymmetricQubits, smul_eq_mul]
  ring

/-- A two-stage finite-depth recipe from a selected independent port.
Both stages use literal copies of their input matrix; X/Y slices are
coordinates only. No independent availability of either slice is assumed. -/
theorem independent_port_actual_two_stage_hopping {n : ℕ} {A : QubitMatrix (n + 2)}
    (hT : ComputationalSlicing.IsTransverse A) (hH : A.conjTranspose = A)
    (i : Fin (n + 2)) (hX : portX (n := n + 1) A i ≠ 0)
    (hind : ¬ ∃ r : ℝ, portY (n := n + 1) A i = (r : ℂ) • portX (n := n + 1) A i) :
    ∃ W : QubitMatrix ((n + 1) + (n + 1)),
      W = (-1 / 2 : ℂ) • pinHeadQubits
        (hermitianBracket (firstTailOverlap A i) (secondTailOverlap A i)) 0 ∧
      ComputationalSlicing.IsTransverse W ∧ W.conjTranspose = W ∧ W ≠ 0 ∧ ¬ IsUnit W ∧
      ∃ j : Fin ((n + 1) + (n + 1)), ∃ s : Bits ((n + 1) + n), ∃ c : ℝ, c ≠ 0 ∧
        (c⁻¹ : ℂ) • pinTail (hermitianBracket (firstOverlap (n := (n + 1) + n) W j)
          (secondOverlap (n := (n + 1) + n) W j)) s = DualRailHopping.hopping := by
  obtain ⟨ht, hh, hz, hs⟩ := independent_port_gives_singular_transverse hT hH i hX hind
  refine ⟨antisymmetricQubits (portX A i) (portY A i),
    (actual_common_head_extracts_antisymmetric hT i).symm, ht, hh, hz, hs, ?_⟩
  exact singular_transverse_actual_overlap_hopping ht hh hz hs

/-- Standard real linear independence supplies the two concrete nonzero
and nonproportional slice conditions used by the recipe. -/
theorem real_independent_slice_conditions {n : ℕ} {B C : QubitMatrix n}
    (h : LinearIndependent ℝ ![B, C]) : B ≠ 0 ∧ ¬ ∃ r : ℝ, C = (r : ℂ) • B := by
  refine ⟨by simpa using h.ne_zero 0, ?_⟩
  rintro ⟨r, hr⟩
  change C = r • B at hr
  have hh := h.eq_of_pair (s := r) (t := 0) (s' := 0) (t' := 1)
    (by simpa using hr.symm)
  exact zero_ne_one hh.2

end
end AdditiveDichotomyRebuild.TransverseControlReduction
