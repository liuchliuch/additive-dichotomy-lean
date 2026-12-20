import AdditiveDichotomyRebuild.LocalPauliLineClassification

/-!
# Tensor factorization from local coefficient lines

Replacing one coordinate at a time gives a factorization criterion
for finite arrays. The `portMatrix` expansions supply the replacement
equations when the local coefficients at each port lie on a single line.
This yields equality of matrices on `Bits n` with the port labels intact.

For Hermitian Pauli factors, Hermiticity of the full matrix makes the
scalar real and unitarity makes it a sign. The results include the empty
register, zero operators and identity factors.
-/

namespace AdditiveDichotomyRebuild.PortTensorFactorization

open GateSemantics (Bit Bits QubitMatrix IsUnitary)
open OneSitePauliAlgebra OneSiteCoefficientExtraction HermitianSchmidtExpansion
open PortLocalAxisGeometry LocalPauliLineClassification
open scoped BigOperators Matrix

noncomputable section

/-! ## Coordinate replacement, proved rather than assumed -/

/-- Insert the target coordinates in `s`, retaining the base coordinates
outside `s`. The proof below works for any finite coordinate type. -/
def patched {ι α : Type*} [DecidableEq ι]
    (s : Finset ι) (base target : ι → α) : ι → α :=
  fun i => if i ∈ s then target i else base i

/-- Multiplying the local replacement equations avoids dividing by target
entries, which may be zero. Only the chosen base entries must be nonzero
when a scalar is finally extracted. -/
theorem coordinate_replacement_product
    {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → α) → ℂ) (g : ι → α → ℂ) (base : ι → α)
    (hlocal : ∀ i x a,
      f x * g i a = g i (x i) * f (Function.update x i a))
    (target : ι → α) :
    f target * (∏ i, g i (base i)) = f base * (∏ i, g i (target i)) := by
  classical
  have hfinite (s : Finset ι) :
      f (patched s base target) * (∏ i ∈ s, g i (base i)) =
        f base * (∏ i ∈ s, g i (target i)) := by
    induction s using Finset.induction_on with
    | empty =>
      have hempty : patched ∅ base target = base := by
        funext j
        simp [patched]
      simp [hempty]
    | @insert i s hi ih =>
      have hup : Function.update (patched (insert i s) base target) i (base i) =
          patched s base target := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [patched, hi]
        · simp [patched, Function.update, hji, Ne.symm hji]
      have hstep := hlocal i (patched (insert i s) base target) (base i)
      have hselected : patched (insert i s) base target i = target i := by
        simp [patched]
      rw [hselected, hup] at hstep
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      calc
        f (patched (insert i s) base target) *
            (g i (base i) * ∏ j ∈ s, g j (base j)) =
          (f (patched (insert i s) base target) * g i (base i)) *
            (∏ j ∈ s, g j (base j)) := by ring
        _ = (g i (target i) * f (patched s base target)) *
            (∏ j ∈ s, g j (base j)) := by rw [hstep]
        _ = g i (target i) *
            (f (patched s base target) * ∏ j ∈ s, g j (base j)) := by ring
        _ = g i (target i) * (f base * ∏ j ∈ s, g j (target j)) := by rw [ih]
        _ = f base * (g i (target i) * ∏ j ∈ s, g j (target j)) := by ring
  have huniv : patched Finset.univ base target = target := by
    funext j
    simp [patched]
  simpa only [huniv] using hfinite Finset.univ

/-- A fully proved scalar factorization criterion, including an empty
coordinate type and identically zero `f`. Each local factor supplies an
actual nonzero entry, rather than a rank assumption. -/
theorem exists_scalar_of_coordinate_replacement
    {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → α) → ℂ) (g : ι → α → ℂ)
    (hne : ∀ i, ∃ a, g i a ≠ 0)
    (hlocal : ∀ i x a,
      f x * g i a = g i (x i) * f (Function.update x i a)) :
    ∃ c : ℂ, ∀ x, f x = c * ∏ i, g i (x i) := by
  classical
  choose base hbase using hne
  let d : ℂ := ∏ i, g i (base i)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hbase i)
  refine ⟨f base / d, ?_⟩
  intro x
  apply (mul_right_cancel₀ hd)
  calc
    f x * d = f base * ∏ i, g i (x i) :=
      coordinate_replacement_product f g base hlocal x
    _ = ((f base / d) * ∏ i, g i (x i)) * d := by
      field_simp [hd]
      <;> ring

/-! ## Literal heterogeneous tensor products on computational strings -/

/-- The actual tensor product with one possibly different unary matrix per
native port. It is not an abstract tensor-product surrogate. -/
def tensorFactors {n : ℕ} (G : Fin n → UnaryMatrix) : QubitMatrix n :=
  fun x y => ∏ i : Fin n, G i (x i) (y i)

@[simp] theorem tensorFactors_apply {n : ℕ} (G : Fin n → UnaryMatrix)
    (x y : Bits n) : tensorFactors G x y = ∏ i, G i (x i) (y i) := rfl

@[simp] theorem tensorFactors_identity (n : ℕ) :
    tensorFactors (fun _ : Fin n => (1 : UnaryMatrix)) = 1 :=
  GateSemantics.tensorPower_one n

/-- At width zero there is one empty bitstring, and the empty product is
the 1×1 identity, not a zero-dimensional matrix. -/
@[simp] theorem tensorFactors_zero_width (G : Fin 0 → UnaryMatrix) :
    tensorFactors G = 1 := by
  apply Matrix.ext
  intro x y
  have hxy : x = y := Subsingleton.elim _ _
  simp [tensorFactors, Matrix.one_apply, hxy]

/-- Distributivity of the actual finite sums proves the tensor product
multiplication law, also at width zero. -/
theorem tensorFactors_mul {n : ℕ} (G H : Fin n → UnaryMatrix) :
    tensorFactors (fun i => G i * H i) = tensorFactors G * tensorFactors H := by
  classical
  apply Matrix.ext
  intro x y
  calc
    tensorFactors (fun i => G i * H i) x y =
        ∏ i : Fin n, ∑ b : Bit, G i (x i) b * H i b (y i) := rfl
    _ = ∑ z : Bits n, ∏ i : Fin n, G i (x i) (z i) * H i (z i) (y i) := by
      rw [Fintype.prod_sum]
    _ = (tensorFactors G * tensorFactors H) x y := by
      simp only [tensorFactors, Matrix.mul_apply, Finset.prod_mul_distrib]

@[simp] theorem tensorFactors_conjTranspose {n : ℕ} (G : Fin n → UnaryMatrix) :
    (tensorFactors G).conjTranspose = tensorFactors (fun i => (G i).conjTranspose) := by
  apply Matrix.ext
  intro x y
  simp [tensorFactors, Matrix.conjTranspose_apply]

theorem tensorFactors_hermitian {n : ℕ} (G : Fin n → UnaryMatrix)
    (hG : ∀ i, Hermitian (G i)) : TailHermitian (tensorFactors G) := by
  unfold TailHermitian
  rw [tensorFactors_conjTranspose]
  congr 1
  funext i
  exact hG i

theorem tensorFactors_square_one {n : ℕ} (G : Fin n → UnaryMatrix)
    (hG : ∀ i, G i * G i = 1) : tensorFactors G * tensorFactors G = 1 := by
  rw [← tensorFactors_mul]
  have hg : (fun i => G i * G i) = fun _ => (1 : UnaryMatrix) := funext hG
  rw [hg, tensorFactors_identity]

theorem tensorFactors_isUnitary {n : ℕ} (G : Fin n → UnaryMatrix)
    (hG : ∀ i, IsUnitary (G i)) : IsUnitary (tensorFactors G) := by
  constructor
  · rw [tensorFactors_conjTranspose, ← tensorFactors_mul]
    have hg : (fun i => (G i).conjTranspose * G i) = fun _ => (1 : UnaryMatrix) :=
      funext (fun i => (hG i).1)
    rw [hg, tensorFactors_identity]
  · rw [tensorFactors_conjTranspose, ← tensorFactors_mul]
    have hg : (fun i => G i * (G i).conjTranspose) = fun _ => (1 : UnaryMatrix) :=
      funext (fun i => (hG i).2)
    rw [hg, tensorFactors_identity]

private theorem nonzero_matrix_entry {α β : Type*} (M : Matrix α β ℂ)
    (hM : M ≠ 0) : ∃ a b, M a b ≠ 0 := by
  classical
  by_contra hn
  push_neg at hn
  exact hM (Matrix.ext hn)

theorem tensorFactors_ne_zero {n : ℕ} (G : Fin n → UnaryMatrix)
    (hG : ∀ i, G i ≠ 0) : tensorFactors G ≠ 0 := by
  classical
  choose a b hab using fun i => nonzero_matrix_entry (G i) (hG i)
  intro hz
  have he := congrArg (fun M : QubitMatrix n => M a b) hz
  have hp : (∏ i : Fin n, G i (a i) (b i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hab i)
  exact hp (by simpa only [tensorFactors, Matrix.zero_apply] using he)

/-! ## Deriving the replacement law from actual port expansions -/

/-- Collapse a local real coefficient line to its literal unary tensor
factor. The tail is constructed from the given expansion. No independence
or nonzero assertion about this newly constructed tail is required. -/
theorem port_factor_of_coefficients_in_line {n r : ℕ}
    (i : Fin n) (T : QubitMatrix n) (G : UnaryMatrix)
    (A : Fin r → UnaryMatrix)
    (B : Fin r → Matrix (PortBits i) (PortBits i) ℂ)
    (hexp : portMatrix i T = expandedOperator A B)
    (hline : ∀ a, InRealLine (A a) G) :
    ∃ D : Matrix (PortBits i) (PortBits i) ℂ,
      ∀ x y : Bits n,
        T x y = G (x i) (y i) * D (fun k => x k.val) (fun k => y k.val) := by
  classical
  choose c hc using hline
  let D : Matrix (PortBits i) (PortBits i) ℂ :=
    fun x y => ∑ a, (c a : ℂ) * B a x y
  refine ⟨D, ?_⟩
  intro x y
  have he := congrArg
    (fun M => M (portBitsEquiv i x) (portBitsEquiv i y)) hexp
  have he' : T x y = ∑ a, A a (x i) (y i) * B a
      (fun k => x k.val) (fun k => y k.val) := by
    simp only [portMatrix, TensorMonomialReflection.reindex,
      Equiv.symm_apply_apply, expandedOperator] at he
    have hcoordinates (z : Bits n) :
        portBitsEquiv i z = (z i, fun k : OtherPort i => z k.val) := rfl
    simpa only [hcoordinates] using he
  rw [he']
  change (∑ a, A a (x i) (y i) * B a (fun k => x k.val) (fun k => y k.val)) =
    G (x i) (y i) * ∑ a, (c a : ℂ) * B a (fun k => x k.val) (fun k => y k.val)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [hc a]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- Updating a selected bit leaves the actual complementary port labels
unchanged. This is the concrete bridge to the finite-coordinate proof. -/
theorem port_replacement_of_factor {n : ℕ}
    (i : Fin n) (T : QubitMatrix n) (G : UnaryMatrix)
    (D : Matrix (PortBits i) (PortBits i) ℂ)
    (hfactor : ∀ x y : Bits n,
      T x y = G (x i) (y i) * D (fun k => x k.val) (fun k => y k.val))
    (x y : Bits n) (a b : Bit) :
    T x y * G a b = G (x i) (y i) *
      T (Function.update x i a) (Function.update y i b) := by
  have hxt : (fun k : OtherPort i => Function.update x i a k.val) =
      (fun k : OtherPort i => x k.val) := by
    funext k
    simp [Function.update, k.property, Ne.symm k.property]
  have hyt : (fun k : OtherPort i => Function.update y i b k.val) =
      (fun k : OtherPort i => y k.val) := by
    funext k
    simp [Function.update, k.property, Ne.symm k.property]
  rw [hfactor x y, hfactor (Function.update x i a) (Function.update y i b), hxt, hyt]
  simp only [Function.update_self]
  ring

/-- Global factorization from local factors, proved using nonzero entries
of the unary matrices. The operator itself may be zero. -/
theorem exists_complex_scalar_of_port_factors {n : ℕ}
    (T : QubitMatrix n) (G : Fin n → UnaryMatrix)
    (hG : ∀ i, G i ≠ 0)
    (hport : ∀ i, ∃ D : Matrix (PortBits i) (PortBits i) ℂ,
      ∀ x y : Bits n,
        T x y = G i (x i) (y i) * D (fun k => x k.val) (fun k => y k.val)) :
    ∃ c : ℂ, T = c • tensorFactors G := by
  classical
  let f : (Fin n → Bit × Bit) → ℂ :=
    fun z => T (fun i => (z i).1) (fun i => (z i).2)
  let g : Fin n → (Bit × Bit) → ℂ := fun i a => G i a.1 a.2
  have hg : ∀ i, ∃ a, g i a ≠ 0 := by
    intro i
    obtain ⟨a, b, hab⟩ := nonzero_matrix_entry (G i) (hG i)
    exact ⟨(a, b), hab⟩
  have hlocal : ∀ i z a,
      f z * g i a = g i (z i) * f (Function.update z i a) := by
    intro i z a
    obtain ⟨D, hD⟩ := hport i
    have hfst : (fun j => (Function.update z i a j).1) =
        Function.update (fun j => (z j).1) i a.1 := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [Function.update, hji, Ne.symm hji]
    have hsnd : (fun j => (Function.update z i a j).2) =
        Function.update (fun j => (z j).2) i a.2 := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [Function.update, hji, Ne.symm hji]
    change T (fun j => (z j).1) (fun j => (z j).2) * G i a.1 a.2 =
      G i (z i).1 (z i).2 * T
        (fun j => (Function.update z i a j).1)
        (fun j => (Function.update z i a j).2)
    rw [hfst, hsnd]
    exact port_replacement_of_factor i T (G i) D hD _ _ a.1 a.2
  obtain ⟨c, hc⟩ := exists_scalar_of_coordinate_replacement f g hg hlocal
  refine ⟨c, ?_⟩
  apply Matrix.ext
  intro x y
  simpa only [f, g, tensorFactors, Matrix.smul_apply, smul_eq_mul] using
    hc (fun i => (x i, y i))

/-- The global theorem consumes actual finite expansions whose local
coefficients lie in one chosen real line per port. It does NOT consume an
assumed product factorization or a rank-one oracle. -/
theorem exists_complex_scalar_of_port_lines {n : ℕ}
    (T : QubitMatrix n) (G : Fin n → UnaryMatrix) (hG : ∀ i, G i ≠ 0)
    (r : Fin n → ℕ) (A : (i : Fin n) → Fin (r i) → UnaryMatrix)
    (B : (i : Fin n) → Fin (r i) → Matrix (PortBits i) (PortBits i) ℂ)
    (hexp : ∀ i, portMatrix i T = expandedOperator (A i) (B i))
    (hline : ∀ i a, InRealLine (A i a) (G i)) :
    ∃ c : ℂ, T = c • tensorFactors G := by
  apply exists_complex_scalar_of_port_factors T G hG
  intro i
  exact port_factor_of_coefficients_in_line i T (G i) (A i) (B i) (hexp i) (hline i)

/-! ## Hermitian real scalars and unitary signs -/

/-- Two Hermitian matrices with a nonzero proportionality target have a
real proportionality scalar. Zero source matrices are included. -/
theorem scalar_real_of_hermitian {α : Type*}
    (T K : Matrix α α ℂ) (hT : TailHermitian T) (hK : TailHermitian K)
    (hKne : K ≠ 0) (c : ℂ) (hfactor : T = c • K) : ∃ r : ℝ, c = (r : ℂ) := by
  obtain ⟨i, j, hij⟩ := nonzero_matrix_entry K hKne
  have hkentry : star (K j i) = K i j := by
    have h := congrArg (fun M : Matrix α α ℂ => M i j) hK
    simpa only [Matrix.conjTranspose_apply] using h
  have hentry : star c * K i j = c * K i j := by
    have h := congrArg (fun M : Matrix α α ℂ => M i j) hT
    rw [hfactor] at h
    simpa only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      star_mul, hkentry, mul_comm] using h
  have hstar : star c = c := mul_right_cancel₀ hij hentry
  have him : c.im = 0 := by
    have h := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  refine ⟨c.re, ?_⟩
  apply Complex.ext <;> simp [him]

theorem exists_real_scalar_of_port_lines {n : ℕ}
    (T : QubitMatrix n) (hT : TailHermitian T)
    (G : Fin n → UnaryMatrix) (hGH : ∀ i, Hermitian (G i)) (hGne : ∀ i, G i ≠ 0)
    (r : Fin n → ℕ) (A : (i : Fin n) → Fin (r i) → UnaryMatrix)
    (B : (i : Fin n) → Fin (r i) → Matrix (PortBits i) (PortBits i) ℂ)
    (hexp : ∀ i, portMatrix i T = expandedOperator (A i) (B i))
    (hline : ∀ i a, InRealLine (A i a) (G i)) :
    ∃ c : ℝ, T = (c : ℂ) • tensorFactors G := by
  obtain ⟨z, hz⟩ := exists_complex_scalar_of_port_lines T G hGne r A B hexp hline
  obtain ⟨c, hc⟩ := scalar_real_of_hermitian T (tensorFactors G) hT
    (tensorFactors_hermitian G hGH) (tensorFactors_ne_zero G hGne) z hz
  exact ⟨c, by simpa only [hc] using hz⟩

/-- Actual unitarity and actual involutivity make a real scalar a sign.
The diagonal entry used here exists even when `n = 0`. -/
theorem real_scalar_sign_of_unitary {n : ℕ}
    (T K : QubitMatrix n) (hTH : TailHermitian T) (hTU : IsUnitary T)
    (hK : K * K = 1) (c : ℝ) (hfactor : T = (c : ℂ) • K) :
    c = 1 ∨ c = -1 := by
  have hHerm : T.conjTranspose = T := hTH
  have hTT : T * T = 1 := by simpa only [hHerm] using hTU.1
  rw [hfactor, smul_mul_assoc, mul_smul_comm, smul_smul, hK] at hTT
  let x : Bits n := fun _ => 0
  have hentry := congrArg (fun M : QubitMatrix n => M x x) hTT
  have hcC : (c : ℂ) * (c : ℂ) = 1 := by
    simpa [Matrix.one_apply] using hentry
  have hcR : c * c = 1 := by exact_mod_cast hcC
  have hz : (c - 1) * (c + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with hp | hn
  · left; linarith
  · right; linarith

/-- The complete local-to-global Pauli-tensor consequence, retaining the
literal third generator `i P Q` and identity-only ports. -/
theorem pauli_port_lines_factor {n : ℕ}
    (T : QubitMatrix n) (hT : TailHermitian T)
    (u v : Coordinates) (hu : normSq u = 1) (hv : normSq v = 1) (horth : dot u v = 0)
    (label : Fin n → LineLabel)
    (r : Fin n → ℕ) (A : (i : Fin n) → Fin (r i) → UnaryMatrix)
    (B : (i : Fin n) → Fin (r i) → Matrix (PortBits i) (PortBits i) ℂ)
    (hexp : ∀ i, portMatrix i T = expandedOperator (A i) (B i))
    (hline : ∀ i a, InRealLine (A i a) (lineGenerator u v (label i))) :
    ∃ c : ℝ, T = (c : ℂ) • tensorFactors (fun i => lineGenerator u v (label i)) :=
  exists_real_scalar_of_port_lines T hT (fun i => lineGenerator u v (label i))
    (fun i => lineGenerator_hermitian hu hv horth (label i))
    (fun i => lineGenerator_ne_zero hu hv horth (label i)) r A B hexp hline

theorem unitary_pauli_port_lines_factor {n : ℕ}
    (T : QubitMatrix n) (hTH : TailHermitian T) (hTU : IsUnitary T)
    (u v : Coordinates) (hu : normSq u = 1) (hv : normSq v = 1) (horth : dot u v = 0)
    (label : Fin n → LineLabel)
    (r : Fin n → ℕ) (A : (i : Fin n) → Fin (r i) → UnaryMatrix)
    (B : (i : Fin n) → Fin (r i) → Matrix (PortBits i) (PortBits i) ℂ)
    (hexp : ∀ i, portMatrix i T = expandedOperator (A i) (B i))
    (hline : ∀ i a, InRealLine (A i a) (lineGenerator u v (label i))) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      T = (c : ℂ) • tensorFactors (fun i => lineGenerator u v (label i)) := by
  obtain ⟨c, hc⟩ := pauli_port_lines_factor T hTH u v hu hv horth label r A B hexp hline
  exact ⟨c, real_scalar_sign_of_unitary T _ hTH hTU
    (tensorFactors_square_one _ (fun i => lineGenerator_square_one hu hv horth (label i)))
    c hc, hc⟩

/-! ## Upgrade the actual-family theorem; no chosen expansions are inputs -/

/-- Every family member uses the SAME two reference axes and its own port
labels. There is no finiteness assumption on the operator indexing type. -/
def FamilyPauliTensors {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t)) : Prop :=
  ∃ u v : Coordinates, normSq u = 1 ∧ normSq v = 1 ∧ dot u v = 0 ∧
    ∀ t, ∃ label : Fin (width t) → LineLabel, ∃ c : ℝ,
      T t = (c : ℂ) • tensorFactors (fun i => lineGenerator u v (label i))

theorem family_four_lines_factor {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t)) (hT : ∀ t, TailHermitian (T t))
    (r : FamilyPort width → ℕ)
    (A : (p : FamilyPort width) → Fin (r p) → UnaryMatrix)
    (B : (p : FamilyPort width) → Fin (r p) → Matrix (PortBits p.2) (PortBits p.2) ℂ)
    (hexp : ∀ p, portMatrix p.2 (T p.1) = expandedOperator (A p) (B p))
    (hlines : FamilyFourPauliLines r A) : FamilyPauliTensors width T := by
  classical
  obtain ⟨u, v, hu, hv, horth, hlines⟩ := hlines
  choose label hlabel hspan using hlines
  refine ⟨u, v, hu, hv, horth, ?_⟩
  intro t
  refine ⟨fun i => label ⟨t, i⟩, ?_⟩
  exact pauli_port_lines_factor (T t) (hT t) u v hu hv horth
    (fun i => label ⟨t, i⟩) (fun i => r ⟨t, i⟩)
    (fun i => A ⟨t, i⟩) (fun i => B ⟨t, i⟩)
    (fun i => hexp ⟨t, i⟩) (fun i => hlabel ⟨t, i⟩)

/-- Physical signed overlaps now give either a common local identity/axis
plane, or actual real Pauli tensors in a common triad. The first branch is
left as a plane statement for the separate common-frame theorem. -/
theorem actual_family_plane_or_pauli_tensor {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t)) (hT : ∀ t, TailHermitian (T t))
    (hoverlap : ∀ t u, PhysicalOverlapSigned (T t) (T u)) :
    (∃ r : FamilyPort width → ℕ,
      ∃ A : (p : FamilyPort width) → Fin (r p) → UnaryMatrix,
      ∃ B : (p : FamilyPort width) → Fin (r p) → Matrix (PortBits p.2) (PortBits p.2) ℂ,
        (∀ p, portMatrix p.2 (T p.1) = expandedOperator (A p) (B p)) ∧
        FamilyCommonAxisPlane r A) ∨ FamilyPauliTensors width T := by
  obtain ⟨r, A, B, hexp, hAH, hBH, hBI, hdich⟩ :=
    actual_family_local_dichotomy width T hT hoverlap
  rcases hdich with hplane | hlines
  · exact Or.inl ⟨r, A, B, hexp, hplane⟩
  · exact Or.inr (family_four_lines_factor width T hT r A B hexp hlines)

/-- A proved sign upgrade of the global family conclusion, with no local
coefficient hypotheses left. -/
theorem family_pauli_tensors_signs {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t))
    (hTH : ∀ t, TailHermitian (T t)) (hTU : ∀ t, IsUnitary (T t))
    (hfamily : FamilyPauliTensors width T) :
    ∃ u v : Coordinates, normSq u = 1 ∧ normSq v = 1 ∧ dot u v = 0 ∧
      ∀ t, ∃ label : Fin (width t) → LineLabel, ∃ c : ℝ,
        (c = 1 ∨ c = -1) ∧
        T t = (c : ℂ) • tensorFactors (fun i => lineGenerator u v (label i)) := by
  obtain ⟨u, v, hu, hv, horth, hfactor⟩ := hfamily
  refine ⟨u, v, hu, hv, horth, ?_⟩
  intro t
  obtain ⟨label, c, hc⟩ := hfactor t
  exact ⟨label, c, real_scalar_sign_of_unitary (T t) _ (hTH t) (hTU t)
    (tensorFactors_square_one _ (fun i => lineGenerator_square_one hu hv horth (label i)))
    c hc, hc⟩

/-! ## Explicit boundary cases -/

/-- A zero operator uses scalar zero with any chosen local generators. -/
theorem zero_is_real_tensor {n : ℕ} (G : Fin n → UnaryMatrix) :
    (0 : QubitMatrix n) = ((0 : ℝ) : ℂ) • tensorFactors G := by simp

/-- Scalar-only ports really produce a scalar identity matrix. -/
theorem identity_port_lines_scalar {n : ℕ}
    (T : QubitMatrix n) (hT : TailHermitian T)
    (r : Fin n → ℕ) (A : (i : Fin n) → Fin (r i) → UnaryMatrix)
    (B : (i : Fin n) → Fin (r i) → Matrix (PortBits i) (PortBits i) ℂ)
    (hexp : ∀ i, portMatrix i T = expandedOperator (A i) (B i))
    (hline : ∀ i a, InRealLine (A i a) 1) :
    ∃ c : ℝ, T = (c : ℂ) • (1 : QubitMatrix n) := by
  have hH : ∀ _i : Fin n, Hermitian (1 : UnaryMatrix) := by
    intro i
    simp [Hermitian]
  have hne : ∀ _i : Fin n, (1 : UnaryMatrix) ≠ 0 := fun _ => one_ne_zero
  obtain ⟨c, hc⟩ := exists_real_scalar_of_port_lines T hT (fun _ => 1)
    hH hne r A B hexp hline
  exact ⟨c, by simpa only [tensorFactors_identity] using hc⟩

/-- Width zero is handled directly, without inventing a selected port. -/
theorem zero_width_hermitian_scalar (T : QubitMatrix 0) (hT : TailHermitian T) :
    ∃ c : ℝ, T = (c : ℂ) • (1 : QubitMatrix 0) := by
  let x : Bits 0 := Fin.elim0
  have hfactor : T = T x x • (1 : QubitMatrix 0) := by
    apply Matrix.ext
    intro a b
    have ha : a = x := Subsingleton.elim _ _
    have hb : b = x := Subsingleton.elim _ _
    subst a; subst b
    simp
  have hH : TailHermitian (1 : QubitMatrix 0) := by simp [TailHermitian]
  have hne : (1 : QubitMatrix 0) ≠ 0 := one_ne_zero
  obtain ⟨c, hc⟩ := scalar_real_of_hermitian T 1 hT hH hne (T x x) hfactor
  exact ⟨c, by simpa only [hc] using hfactor⟩

theorem zero_width_hermitian_unitary_sign (T : QubitMatrix 0)
    (hTH : TailHermitian T) (hTU : IsUnitary T) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ T = (c : ℂ) • (1 : QubitMatrix 0) := by
  obtain ⟨c, hc⟩ := zero_width_hermitian_scalar T hTH
  exact ⟨c, real_scalar_sign_of_unitary T 1 hTH hTU (by simp) c hc, hc⟩

end

end AdditiveDichotomyRebuild.PortTensorFactorization
