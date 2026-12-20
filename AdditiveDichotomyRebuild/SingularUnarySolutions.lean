import AdditiveDichotomyRebuild.ReplicaTensorEquations
import AdditiveDichotomyRebuild.UnaryCharacterExactification
import AdditiveDichotomyRebuild.HomogeneousRayReflection

/-!
# Nonzero singular unary tensor solutions

A nonzero entry and the vanishing `2 × 2` determinant give a rank-one
factorization. Such a matrix solves the unary equations exactly when the
two factors are common homogeneous eigenvectors with matching phases for
each native gate. The phases need not be trivial.

The coordinate change `encodeUnaryMatrix` between `Bit` and `Bits 1`
expresses this characterization in terms of `NativeTensorEquations G 1`.
-/

namespace AdditiveDichotomyRebuild.SingularUnarySolutions

open GateSemantics TensorMonomialReflection TensorFrameReflection
open HomogeneousRayReflection ReplicaTensorEquations UnaryCharacterExactification
open scoped BigOperators

open scoped Matrix.Norms.Elementwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ## The literal one-replica coordinate bridge -/

def bitsOneEquiv : Bits 1 ≃ Bit where
  toFun x := x 0
  invFun b := fun _ => b
  left_inv x := by
    funext i
    exact congrArg x (Subsingleton.elim (0 : Fin 1) i)
  right_inv b := rfl

def siteOneEquiv (r : ℕ) : SiteBits r 1 ≃ Bits r where
  toFun x := fun i => x i 0
  invFun x := fun i _ => x i
  left_inv x := by
    funext i a
    exact congrArg (x i) (Subsingleton.elim (0 : Fin 1) a)
  right_inv x := rfl

/-- The same actual 2-by-2 matrix, indexed by length-one bitstrings. -/
def encodeUnaryMatrix (A : UnaryMatrix) : LocalMatrix 1 :=
  reindex bitsOneEquiv bitsOneEquiv A

def decodeUnaryMatrix (A : LocalMatrix 1) : UnaryMatrix :=
  reindex bitsOneEquiv.symm bitsOneEquiv.symm A

@[simp] theorem decode_encodeUnaryMatrix (A : UnaryMatrix) :
    decodeUnaryMatrix (encodeUnaryMatrix A) = A := by
  ext i j
  rfl

@[simp] theorem encode_decodeUnaryMatrix (A : LocalMatrix 1) :
    encodeUnaryMatrix (decodeUnaryMatrix A) = A := by
  ext y x
  change A (bitsOneEquiv.symm (bitsOneEquiv y))
    (bitsOneEquiv.symm (bitsOneEquiv x)) = A y x
  simp only [Equiv.symm_apply_apply]

theorem reindex_injective {ι κ α β : Type*} (e : α ≃ ι) (f : β ≃ κ) :
    Function.Injective (reindex e f : Matrix ι κ ℂ → Matrix α β ℂ) := by
  intro A B h
  ext i j
  have he := congrFun (congrFun h (e.symm i)) (f.symm j)
  simpa only [reindex, Equiv.apply_symm_apply] using he

@[simp] theorem encodeUnaryMatrix_eq_zero_iff (A : UnaryMatrix) :
    encodeUnaryMatrix A = 0 ↔ A = 0 := by
  constructor
  · intro h
    exact reindex_injective bitsOneEquiv bitsOneEquiv h
  · rintro rfl
    rfl

@[simp] theorem decodeUnaryMatrix_eq_zero_iff (A : LocalMatrix 1) :
    decodeUnaryMatrix A = 0 ↔ A = 0 := by
  constructor
  · intro h
    exact reindex_injective bitsOneEquiv.symm bitsOneEquiv.symm h
  · rintro rfl
    rfl

theorem replicated_one_bridge {r : ℕ} (U : QubitMatrix r) :
    replicated 1 U = reindex (siteOneEquiv r) (siteOneEquiv r) U := by
  ext y x
  simp only [replicated_apply, Fin.prod_univ_one, reindex, siteOneEquiv, Equiv.coe_fn_mk]

theorem homogeneous_one_bridge (A : UnaryMatrix) (r : ℕ) :
    homogeneous (encodeUnaryMatrix A) r =
      reindex (siteOneEquiv r) (siteOneEquiv r) (tensorPower A r) := by
  ext y x
  rfl

/-- No abstract tensor-solution predicate replaces the t=1 equation. -/
theorem nativeTensorEquations_encode_iff (G : GateLibrary) (A : UnaryMatrix) :
    NativeTensorEquations G 1 (encodeUnaryMatrix A) ↔
      ∀ g, G.matrix g * tensorPower A (G.arity g) =
        tensorPower A (G.arity g) * G.matrix g := by
  constructor
  · intro h g
    have he := h g
    rw [replicated_one_bridge, homogeneous_one_bridge,
      ← reindex_mul, ← reindex_mul] at he
    exact reindex_injective (siteOneEquiv _) (siteOneEquiv _) he
  · intro h g
    rw [replicated_one_bridge, homogeneous_one_bridge,
      ← reindex_mul, ← reindex_mul, h g]

theorem nativeTensorEquations_decode_iff (G : GateLibrary) (A : LocalMatrix 1) :
    NativeTensorEquations G 1 A ↔
      ∀ g, G.matrix g * tensorPower (decodeUnaryMatrix A) (G.arity g) =
        tensorPower (decodeUnaryMatrix A) (G.arity g) * G.matrix g := by
  simpa only [encode_decodeUnaryMatrix] using
    nativeTensorEquations_encode_iff G (decodeUnaryMatrix A)

/-- A change of matrix labels maps genuine matrix units to genuine units. -/
def reindexMonoidHom {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (e : α ≃ ι) :
    Matrix ι ι ℂ →* Matrix α α ℂ where
  toFun := reindex e e
  map_one' := reindex_one e
  map_mul' := reindex_mul e e e

theorem reindex_isUnit_iff {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (e : α ≃ ι) (A : Matrix ι ι ℂ) :
    IsUnit (reindex e e A) ↔ IsUnit A := by
  constructor
  · intro h
    have hh := h.map (reindexMonoidHom e.symm)
    have he : reindexMonoidHom e.symm (reindex e e A) = A := by
      ext i j
      change A (e (e.symm i)) (e (e.symm j)) = A i j
      simp only [Equiv.apply_symm_apply]
    rwa [he] at hh
  · intro h
    exact h.map (reindexMonoidHom e)

/-! ## Actual outer products and their actual ranges -/

/-- `|v><w|`, without normalizing either vector. -/
def outer {ι : Type*} (v w : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => v i * star (w j)

@[simp] theorem outer_conjTranspose {ι : Type*} (v w : ι → ℂ) :
    (outer v w).conjTranspose = outer w v := by
  ext i j
  simp [outer, Matrix.conjTranspose_apply, mul_comm]

theorem outer_ne_zero {ι : Type*} {v w : ι → ℂ}
    (hv : v ≠ 0) (hw : w ≠ 0) : outer v w ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_nonzero_coordinate hv
  obtain ⟨j, hj⟩ := exists_nonzero_coordinate hw
  intro he
  have hz : v i * star (w j) = 0 := congrFun (congrFun he i) j
  have hj' : star (w j) ≠ 0 := by simpa using hj
  exact mul_ne_zero hi hj' hz

def hermitianPair {ι : Type*} [Fintype ι] (v w : ι → ℂ) : ℂ :=
  ∑ i, star (v i) * w i

theorem hermitianPair_self_ne_zero {ι : Type*} [Fintype ι]
    {v : ι → ℂ} (hv : v ≠ 0) : hermitianPair v v ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := exists_nonzero_coordinate hv
  have hpos : 0 < ∑ j : ι, ‖v j‖ ^ 2 :=
    (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))
  have he : hermitianPair v v = ((∑ j : ι, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hermitianPair, Complex.star_def, Complex.conj_mul']
    push_cast <;> rfl
  rw [he]
  exact_mod_cast (ne_of_gt hpos)

theorem hermitianPair_smul_right {ι : Type*} [Fintype ι]
    (v w : ι → ℂ) (c : ℂ) :
    hermitianPair v (c • w) = c * hermitianPair v w := by
  simp [hermitianPair, Finset.mul_sum, mul_left_comm, mul_assoc]

theorem hermitianPair_smul_both {ι : Type*} [Fintype ι]
    (v w : ι → ℂ) (c d : ℂ) :
    hermitianPair (c • v) (d • w) = (star c * d) * hermitianPair v w := by
  simp [hermitianPair, Finset.mul_sum, mul_left_comm, mul_assoc, mul_comm]

theorem outer_mulVec {ι : Type*} [Fintype ι] (v w x : ι → ℂ) :
    (outer v w).mulVec x = hermitianPair w x • v := by
  funext i
  simp only [outer, Matrix.mulVec, dotProduct, hermitianPair, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The actual range, not an assumed rank-one subspace. -/
theorem range_outer {ι : Type*} [Fintype ι] (v : ι → ℂ)
    {w : ι → ℂ} (hw : w ≠ 0) :
    Set.range (outer v w).mulVec = Set.range (fun c : ℂ => c • v) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨hermitianPair w y, (outer_mulVec v w y).symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨(c / hermitianPair w w) • w, ?_⟩
    rw [outer_mulVec, hermitianPair_smul_right,
      div_mul_cancel₀ c (hermitianPair_self_ne_zero hw)]

theorem range_outer_adjoint {ι : Type*} [Fintype ι]
    {v : ι → ℂ} (hv : v ≠ 0) (w : ι → ℂ) :
    Set.range (outer v w).conjTranspose.mulVec =
      Set.range (fun c : ℂ => c • w) := by
  rw [outer_conjTranspose]
  exact range_outer w hv

theorem mul_outer {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (v w : ι → ℂ) :
    U * outer v w = outer (U.mulVec v) w := by
  ext i j
  simp only [Matrix.mul_apply, outer, Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem outer_mul {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (v w : ι → ℂ) :
    outer v w * U = outer v (U.conjTranspose.mulVec w) := by
  ext i j
  simp only [Matrix.mul_apply, outer, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, star_sum, star_mul, star_star, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Commutation preserves the literal image of the matrix action. -/
theorem range_invariant_of_commute {ι : Type*} [Fintype ι]
    (U P : Matrix ι ι ℂ) (h : U * P = P * U)
    {x : ι → ℂ} (hx : x ∈ Set.range P.mulVec) :
    U.mulVec x ∈ Set.range P.mulVec := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨U.mulVec y, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

/-- Unitarity, rather than normality of P, yields adjoint commutation. -/
theorem unitary_commutes_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U P : Matrix ι ι ℂ} (hU : IsUnitary U) (h : U * P = P * U) :
    U * P.conjTranspose = P.conjTranspose * U := by
  have hs : P.conjTranspose * U.conjTranspose =
      U.conjTranspose * P.conjTranspose := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h
  calc
    U * P.conjTranspose =
        U * (P.conjTranspose * U.conjTranspose) * U := by
          simp only [mul_assoc, hU.1, mul_one]
    _ = U * (U.conjTranspose * P.conjTranspose) * U := by rw [hs]
    _ = P.conjTranspose * U := by rw [← mul_assoc U, hU.2, one_mul]

theorem range_adjoint_invariant_of_unitary_commute
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U P : Matrix ι ι ℂ} (hU : IsUnitary U) (h : U * P = P * U)
    {x : ι → ℂ} (hx : x ∈ Set.range P.conjTranspose.mulVec) :
    U.mulVec x ∈ Set.range P.conjTranspose.mulVec :=
  range_invariant_of_commute U P.conjTranspose (unitary_commutes_adjoint hU h) hx

/-! ## A commuting unitary has the same eigenphase on both ranges -/

theorem hermitianPair_adjoint {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (v w : ι → ℂ) :
    hermitianPair v (U.conjTranspose.mulVec w) = hermitianPair (U.mulVec v) w := by
  simp only [hermitianPair, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Finset.mul_sum, star_sum, star_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem hermitianPair_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) (v w : ι → ℂ) :
    hermitianPair (U.mulVec v) (U.mulVec w) = hermitianPair v w := by
  rw [← hermitianPair_adjoint, Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec]

theorem unitary_eigenphase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) {v : ι → ℂ} (hv : v ≠ 0)
    {z : ℂ} (he : U.mulVec v = z • v) : star z * z = 1 := by
  have hp := hermitianPair_unitary hU v v
  rw [he, hermitianPair_smul_both] at hp
  exact mul_right_cancel₀ (hermitianPair_self_ne_zero hv)
    (by simpa only [one_mul] using hp)

theorem unitary_eigen_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) {v : ι → ℂ} (hv : v ≠ 0)
    {z : ℂ} (he : U.mulVec v = z • v) :
    U.conjTranspose.mulVec v = star z • v := by
  have hp := unitary_eigenphase hU hv he
  have hh : z • U.conjTranspose.mulVec v = v := by
    rw [← Matrix.mulVec_smul, ← he, Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec]
  calc
    U.conjTranspose.mulVec v = (star z * z) • U.conjTranspose.mulVec v := by
      rw [hp, one_smul]
    _ = star z • (z • U.conjTranspose.mulVec v) := (smul_smul _ _ _).symm
    _ = star z • v := by rw [hh]

/-- A completely entrywise rank-one argument. The right eigenvector and
its *same* phase are conclusions, not extra premises. -/
theorem unitary_commutes_outer_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U)
    {v w : ι → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    U * outer v w = outer v w * U ↔
      ∃ z : ℂ, star z * z = 1 ∧ U.mulVec v = z • v ∧ U.mulVec w = z • w := by
  constructor
  · intro h
    rw [mul_outer, outer_mul] at h
    obtain ⟨j₀, hj₀⟩ := exists_nonzero_coordinate hw
    have hsj : star (w j₀) ≠ 0 := by simpa using hj₀
    let z : ℂ := star (U.conjTranspose.mulVec w j₀) / star (w j₀)
    have hvz : U.mulVec v = z • v := by
      funext i
      apply mul_right_cancel₀ hsj
      calc
        U.mulVec v i * star (w j₀) = v i * star (U.conjTranspose.mulVec w j₀) :=
          congrFun (congrFun h i) j₀
        _ = (z • v) i * star (w j₀) := by
          change v i * star (U.conjTranspose.mulVec w j₀) =
            (star (U.conjTranspose.mulVec w j₀) / star (w j₀) * v i) * star (w j₀)
          rw [mul_comm (star (U.conjTranspose.mulVec w j₀) / star (w j₀)) (v i),
            mul_assoc, div_mul_cancel₀ _ hsj]
    have hp := unitary_eigenphase hU hv hvz
    obtain ⟨i₀, hi₀⟩ := exists_nonzero_coordinate hv
    have hwa : U.conjTranspose.mulVec w = star z • w := by
      funext j
      have he := congrFun (congrFun h i₀) j
      simp only [outer] at he
      have hei := congrFun hvz i₀
      have hs : star (U.conjTranspose.mulVec w j) = z * star (w j) := by
        apply mul_left_cancel₀ hi₀
        change v i₀ * star (U.conjTranspose.mulVec w j) = v i₀ * (z * star (w j))
        rw [← he, hei]
        change (z * v i₀) * star (w j) = v i₀ * (z * star (w j))
        ring
      simpa only [star_star, star_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
        using congrArg star hs
    have hback : w = star z • U.mulVec w := by
      calc
        w = U.mulVec (U.conjTranspose.mulVec w) := by
          rw [Matrix.mulVec_mulVec, hU.2, Matrix.one_mulVec]
        _ = star z • U.mulVec w := by rw [hwa, Matrix.mulVec_smul]
    have hwz : U.mulVec w = z • w := by
      calc
        U.mulVec w = (z * star z) • U.mulVec w := by
          rw [mul_comm z, hp, one_smul]
        _ = z • (star z • U.mulVec w) := (smul_smul _ _ _).symm
        _ = z • w := by rw [← hback]
    exact ⟨z, hp, hvz, hwz⟩
  · rintro ⟨z, hp, hvz, hwz⟩
    rw [mul_outer, outer_mul, hvz, unitary_eigen_adjoint hU hw hwz]
    ext i j
    simp only [outer, Pi.smul_apply, smul_eq_mul, star_mul, star_star]
    ring

/-! ## Deriving the factorization from a nonzero singular 2-by-2 matrix -/

theorem minors_vanish_of_det_zero {A : UnaryMatrix} (hdet : A.det = 0)
    (i j k l : Bit) : A i j * A k l = A i l * A k j := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
    simpa only [Matrix.det_fin_two] using hdet
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    dsimp <;> first | (solve | ring) | (solve | linear_combination hd) | linear_combination -hd

/-- A nonzero pivot constructs both vectors. The scalar may be taken as
one because no normalization of the representatives is imposed. -/
theorem exists_outer_of_det_zero {A : UnaryMatrix} (hA : A ≠ 0)
    (hdet : A.det = 0) :
    ∃ v w : UnaryState, v ≠ 0 ∧ w ≠ 0 ∧ A = outer v w := by
  classical
  obtain ⟨i₀, j₀, hp⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hA (Matrix.ext hn)
  let v : UnaryState := fun i => A i j₀
  let w : UnaryState := fun j => star (A i₀ j / A i₀ j₀)
  refine ⟨v, w, ?_, ?_, ?_⟩
  · intro hz
    exact hp (congrFun hz i₀)
  · intro hz
    have he := congrFun hz j₀
    have hone : w j₀ = 1 := by simp [w, hp]
    rw [hone] at he
    exact one_ne_zero he
  · ext i j
    change A i j = A i j₀ * star (star (A i₀ j / A i₀ j₀))
    rw [star_star, ← mul_div_assoc]
    exact (eq_div_iff hp).mpr (minors_vanish_of_det_zero hdet i j i₀ j₀)

@[simp] theorem det_smul_outer (c : ℂ) (v w : UnaryState) :
    (c • outer v w).det = 0 := by
  simp only [Matrix.det_fin_two, Matrix.smul_apply, outer, Pi.smul_apply, smul_eq_mul]
  ring

theorem nonzero_singular_iff_scaled_outer (A : UnaryMatrix) :
    A ≠ 0 ∧ A.det = 0 ↔
      ∃ (c : ℂ) (v w : UnaryState),
        c ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ A = c • outer v w := by
  constructor
  · rintro ⟨hA, hdet⟩
    obtain ⟨v, w, hv, hw, h⟩ := exists_outer_of_det_zero hA hdet
    exact ⟨1, v, w, one_ne_zero, hv, hw, by simpa using h⟩
  · rintro ⟨c, v, w, hc, hv, hw, rfl⟩
    exact ⟨fun h => (smul_eq_zero.mp h).elim hc (outer_ne_zero hv hw),
      det_smul_outer c v w⟩

/-- The 2-by-2 inverse is constructed explicitly when the determinant
is nonzero; no inverse certificate is supplied as a hypothesis. -/
theorem unary_isUnit_iff_det_ne_zero (A : UnaryMatrix) :
    IsUnit A ↔ A.det ≠ 0 := by
  classical
  constructor
  · rintro ⟨u, rfl⟩ hz
    have he := congrArg (fun M : UnaryMatrix => M.det) u.val_inv
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at he
    exact zero_ne_one he
  · intro hd
    let B : UnaryMatrix := !![A 1 1, -A 0 1; -A 1 0, A 0 0]
    have hleft : A * B = A.det • (1 : UnaryMatrix) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
          Matrix.one_apply] <;> ring
    have hright : B * A = A.det • (1 : UnaryMatrix) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
          Matrix.one_apply] <;> ring
    refine ⟨⟨A, A.det⁻¹ • B, ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, hleft, smul_smul, inv_mul_cancel₀ hd, one_smul]
    · rw [smul_mul_assoc, hright, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Singularity of the existing Bits 1 matrix is equivalent to vanishing
of the explicit ordinary 2-by-2 determinant, not an extra rank assumption. -/
theorem decode_det_zero_iff_not_isUnit (A : LocalMatrix 1) :
    (decodeUnaryMatrix A).det = 0 ↔ ¬ IsUnit A := by
  have he : IsUnit (decodeUnaryMatrix A) ↔ IsUnit A :=
    reindex_isUnit_iff bitsOneEquiv.symm A
  constructor
  · intro hd hu
    exact (unary_isUnit_iff_det_ne_zero _).mp (he.mpr hu) hd
  · intro hn
    by_contra hd
    exact hn (he.mp ((unary_isUnit_iff_det_ne_zero _).mpr hd))

/-! ## Tensor powers and the native same-phase condition -/

theorem tensorPower_outer (v w : UnaryState) (r : ℕ) :
    tensorPower (outer v w) r = outer (homogeneousState v r) (homogeneousState w r) := by
  ext y x
  simp [tensorPower, outer, homogeneousState, tensorState, Finset.prod_mul_distrib]

theorem tensorPower_scaled_outer (c : ℂ) (v w : UnaryState) (r : ℕ) :
    tensorPower (c • outer v w) r =
      (c ^ r) • outer (homogeneousState v r) (homogeneousState w r) := by
  rw [tensorPower_smul, tensorPower_outer]

theorem range_smul_matrix {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) :
    Set.range (c • P).mulVec = Set.range P.mulVec := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨c • y, ?_⟩
    rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
  · rintro ⟨y, rfl⟩
    refine ⟨c⁻¹ • y, ?_⟩
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      mul_inv_cancel₀ hc, one_smul]

/-- The range of the literal rank-one tensor power is exactly the actual
homogeneous v-line, also for the singleton zero-arity space. -/
theorem range_tensorPower_scaled_outer {c : ℂ} (hc : c ≠ 0)
    (v : UnaryState) {w : UnaryState} (hw : w ≠ 0) (r : ℕ) :
    Set.range (tensorPower (c • outer v w) r).mulVec =
      Set.range (fun z : ℂ => z • homogeneousState v r) := by
  rw [tensorPower_scaled_outer, range_smul_matrix _ (pow_ne_zero r hc)]
  exact range_outer _ (homogeneousState_ne_zero hw r)

/-- The adjoint range is independently identified with the homogeneous
w-line; no self-adjointness or equality of the two rays is assumed. -/
theorem range_adjoint_tensorPower_scaled_outer {c : ℂ} (hc : c ≠ 0)
    {v : UnaryState} (hv : v ≠ 0) (w : UnaryState) (r : ℕ) :
    Set.range (tensorPower (c • outer v w) r).conjTranspose.mulVec =
      Set.range (fun z : ℂ => z • homogeneousState w r) := by
  have hsc : star (c ^ r) ≠ 0 := by simpa using pow_ne_zero r hc
  rw [tensorPower_scaled_outer, Matrix.conjTranspose_smul,
    range_smul_matrix _ hsc, outer_conjTranspose]
  exact range_outer _ (homogeneousState_ne_zero hv r)

theorem commutes_smul_iff {ι : Type*} [Fintype ι]
    (U P : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) :
    U * (c • P) = (c • P) * U ↔ U * P = P * U := by
  rw [mul_smul_comm, smul_mul_assoc]
  constructor
  · intro h
    ext i j
    exact mul_left_cancel₀ hc (congrFun (congrFun h i) j)
  · intro h
    rw [h]

/-- Includes the unit-modulus conclusion, with the empty homogeneous
state equal to one when r=0. -/
theorem native_commutes_scaled_outer_iff {r : ℕ} {U : QubitMatrix r}
    (hU : IsUnitary U) {c : ℂ} (hc : c ≠ 0)
    {v w : UnaryState} (hv : v ≠ 0) (hw : w ≠ 0) :
    U * tensorPower (c • outer v w) r = tensorPower (c • outer v w) r * U ↔
      ∃ z : ℂ, star z * z = 1 ∧
        NativeHomogeneousEigenvector U v z ∧ NativeHomogeneousEigenvector U w z := by
  rw [tensorPower_scaled_outer, commutes_smul_iff _ _ (pow_ne_zero r hc)]
  exact unitary_commutes_outer_iff hU
    (homogeneousState_ne_zero hv r) (homogeneousState_ne_zero hw r)

/-- Each gate has its own actual phase; both unary rays use that same
phase for that gate. It need not be 1, and phases need not agree across gates. -/
def SameNativeEigenphases (G : GateLibrary) (v w : UnaryState) : Prop :=
  v ≠ 0 ∧ w ≠ 0 ∧ ∀ g, ∃ z : ℂ, z ≠ 0 ∧
    NativeHomogeneousEigenvector (G.matrix g) v z ∧
    NativeHomogeneousEigenvector (G.matrix g) w z

theorem sameNativeEigenphases_common {G : GateLibrary} {v w : UnaryState}
    (h : SameNativeEigenphases G v w) :
    CommonHomogeneousEigenray G v ∧ CommonHomogeneousEigenray G w := by
  refine ⟨⟨h.1, ?_⟩, ⟨h.2.1, ?_⟩⟩
  · intro g
    obtain ⟨z, hz, hv, hw⟩ := h.2.2 g
    exact ⟨z, hz, hv⟩
  · intro g
    obtain ⟨z, hz, hv, hw⟩ := h.2.2 g
    exact ⟨z, hz, hw⟩

/-- Equivalently: both are the existing common homogeneous eigenrays,
and uniqueness of nonzero-vector eigenvalues matches their native phases. -/
theorem sameNativeEigenphases_iff_common_and_matching
    (G : GateLibrary) (v w : UnaryState) :
    SameNativeEigenphases G v w ↔
      CommonHomogeneousEigenray G v ∧ CommonHomogeneousEigenray G w ∧
        ∀ g z q, NativeHomogeneousEigenvector (G.matrix g) v z →
          NativeHomogeneousEigenvector (G.matrix g) w q → z = q := by
  constructor
  · intro h
    obtain ⟨hv, hw⟩ := sameNativeEigenphases_common h
    refine ⟨hv, hw, ?_⟩
    intro g z q hz hq
    obtain ⟨a, ha, hva, hwa⟩ := h.2.2 g
    exact (nativeHomogeneousEigenvector_unique (G.matrix g) hv.1 hz hva).trans
      (nativeHomogeneousEigenvector_unique (G.matrix g) hw.1 hq hwa).symm
  · rintro ⟨hv, hw, hmatch⟩
    refine ⟨hv.1, hw.1, ?_⟩
    intro g
    obtain ⟨z, hz, hvz⟩ := hv.2 g
    obtain ⟨q, hq, hwq⟩ := hw.2 g
    have he : z = q := hmatch g z q hvz hwq
    exact ⟨z, hz, hvz, he.symm ▸ hwq⟩

theorem nativeTensorEquations_scaled_outer_iff (G : GateLibrary)
    {c : ℂ} (hc : c ≠ 0) {v w : UnaryState} (hv : v ≠ 0) (hw : w ≠ 0) :
    NativeTensorEquations G 1 (encodeUnaryMatrix (c • outer v w)) ↔
      SameNativeEigenphases G v w := by
  rw [nativeTensorEquations_encode_iff]
  constructor
  · intro h
    refine ⟨hv, hw, ?_⟩
    intro g
    obtain ⟨z, hp, hvz, hwz⟩ :=
      (native_commutes_scaled_outer_iff (G.unitary g) hc hv hw).mp (h g)
    refine ⟨z, ?_, hvz, hwz⟩
    intro hz
    simp only [hz, star_zero, mul_zero] at hp
    exact zero_ne_one hp
  · intro h g
    obtain ⟨z, hz, hvz, hwz⟩ := h.2.2 g
    apply (native_commutes_scaled_outer_iff (G.unitary g) hc hv hw).mpr
    exact ⟨z, unitary_eigenphase (G.unitary g)
      (homogeneousState_ne_zero hv _) hvz, hvz, hwz⟩

/-- The singular half of `tensor:unary-solutions`, for an arbitrary actual
2-by-2 matrix, with factorization derived in the forward direction. -/
theorem nonzero_singular_unary_tensor_solution_iff (G : GateLibrary) (A : UnaryMatrix) :
    (A ≠ 0 ∧ A.det = 0 ∧ NativeTensorEquations G 1 (encodeUnaryMatrix A)) ↔
      ∃ (c : ℂ) (v w : UnaryState), c ≠ 0 ∧
        A = c • outer v w ∧ SameNativeEigenphases G v w := by
  constructor
  · rintro ⟨hA, hdet, hsol⟩
    obtain ⟨v, w, hv, hw, hfactor⟩ := exists_outer_of_det_zero hA hdet
    refine ⟨1, v, w, one_ne_zero, by simpa using hfactor, ?_⟩
    apply (nativeTensorEquations_scaled_outer_iff G one_ne_zero hv hw).mp
    simpa only [one_smul, ← hfactor] using hsol
  · rintro ⟨c, v, w, hc, rfl, hphase⟩
    refine ⟨?_, det_smul_outer c v w, ?_⟩
    · exact fun h => (smul_eq_zero.mp h).elim hc (outer_ne_zero hphase.1 hphase.2.1)
    · exact (nativeTensorEquations_scaled_outer_iff G hc hphase.1 hphase.2.1).mpr hphase

/-- Direct version for an arbitrary matrix of the existing replica module.
The determinant is evaluated after the explicit Bits 1 ≃ Fin 2 relabeling,
so it is the ordinary determinant of that same 2-by-2 matrix. -/
theorem nonzero_singular_native_tensor_solution_iff (G : GateLibrary) (A : LocalMatrix 1) :
    (A ≠ 0 ∧ (decodeUnaryMatrix A).det = 0 ∧ NativeTensorEquations G 1 A) ↔
      ∃ (c : ℂ) (v w : UnaryState), c ≠ 0 ∧
        A = encodeUnaryMatrix (c • outer v w) ∧ SameNativeEigenphases G v w := by
  constructor
  · rintro ⟨hA, hdet, hsol⟩
    obtain ⟨c, v, w, hc, hfactor, hphase⟩ :=
      (nonzero_singular_unary_tensor_solution_iff G (decodeUnaryMatrix A)).mp
        ⟨fun h => hA ((decodeUnaryMatrix_eq_zero_iff A).mp h), hdet,
          by simpa only [encode_decodeUnaryMatrix] using hsol⟩
    refine ⟨c, v, w, hc, ?_, hphase⟩
    simpa only [encode_decodeUnaryMatrix] using congrArg encodeUnaryMatrix hfactor
  · rintro ⟨c, v, w, hc, rfl, hphase⟩
    have h := (nonzero_singular_unary_tensor_solution_iff G (c • outer v w)).mpr
      ⟨c, v, w, hc, rfl, hphase⟩
    exact ⟨fun hz => h.1 ((encodeUnaryMatrix_eq_zero_iff _).mp hz),
      by simpa only [decode_encodeUnaryMatrix] using h.2.1, h.2.2⟩

/-- The same classification using singularity of A itself in the actual
matrix ring, with no coordinate-convention qualification in the premise. -/
theorem nonzero_nonunit_native_tensor_solution_iff (G : GateLibrary) (A : LocalMatrix 1) :
    (A ≠ 0 ∧ ¬ IsUnit A ∧ NativeTensorEquations G 1 A) ↔
      ∃ (c : ℂ) (v w : UnaryState), c ≠ 0 ∧
        A = encodeUnaryMatrix (c • outer v w) ∧ SameNativeEigenphases G v w := by
  rw [← decode_det_zero_iff_not_isUnit]
  exact nonzero_singular_native_tensor_solution_iff G A

/-! ## Exact unary symmetries preserve every native eigenphase -/

theorem applyMatrix_tensorPower_homogeneousState (B : UnaryMatrix)
    (v : UnaryState) (r : ℕ) :
    applyMatrix (tensorPower B r) (homogeneousState v r) =
      homogeneousState (B.mulVec v) r := by
  funext y
  simp only [applyMatrix, tensorPower, homogeneousState, tensorState,
    Matrix.mulVec, dotProduct]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem mulVec_ne_zero_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) {v : ι → ℂ} (hv : v ≠ 0) :
    U.mulVec v ≠ 0 := by
  intro hzero
  apply hv
  calc
    v = U.conjTranspose.mulVec (U.mulVec v) := by
      rw [Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec]
    _ = 0 := by rw [hzero, Matrix.mulVec_zero]

theorem exactUnarySymmetry_commutes {G : GateLibrary} {B : UnaryFrame}
    (hB : ExactUnarySymmetry G B) (g : Fin G.size) :
    G.matrix g * tensorPower B.matrix (G.arity g) =
      tensorPower B.matrix (G.arity g) * G.matrix g := by
  have he : G.matrix g * tensorPower B.matrix (G.arity g) *
      (G.matrix g).conjTranspose = tensorPower B.matrix (G.arity g) := by
    simpa only [NativeCharacter, conjugate, one_smul] using hB g
  calc
    G.matrix g * tensorPower B.matrix (G.arity g) =
        (G.matrix g * tensorPower B.matrix (G.arity g) *
          (G.matrix g).conjTranspose) * G.matrix g := by
            simp only [mul_assoc, (G.unitary g).1, mul_one]
    _ = tensorPower B.matrix (G.arity g) * G.matrix g := by rw [he]

/-- No eigenvalue is replaced by one or by a new phase after acting by K. -/
theorem exactUnarySymmetry_preserves_native_phase {G : GateLibrary} {B : UnaryFrame}
    (hB : ExactUnarySymmetry G B) (g : Fin G.size) {v : UnaryState} {z : ℂ}
    (hv : NativeHomogeneousEigenvector (G.matrix g) v z) :
    NativeHomogeneousEigenvector (G.matrix g) (B.matrix.mulVec v) z := by
  unfold NativeHomogeneousEigenvector at hv ⊢
  rw [← applyMatrix_tensorPower_homogeneousState,
    ← applyMatrix_mul, exactUnarySymmetry_commutes hB g,
    applyMatrix_mul, hv, applyMatrix_smul_state,
    applyMatrix_tensorPower_homogeneousState]

theorem exactUnarySymmetry_preserves_common_ray {G : GateLibrary} {B : UnaryFrame}
    (hB : ExactUnarySymmetry G B) {v : UnaryState}
    (hv : CommonHomogeneousEigenray G v) :
    CommonHomogeneousEigenray G (B.matrix.mulVec v) := by
  refine ⟨mulVec_ne_zero_of_unitary B.unitary hv.1, ?_⟩
  intro g
  obtain ⟨z, hz, he⟩ := hv.2 g
  exact ⟨z, hz, exactUnarySymmetry_preserves_native_phase hB g he⟩

/-! ## The zero-arity gate retains its actual scalar phase -/

def emptyBits : Bits 0 := fun i => Fin.elim0 i

theorem nativeHomogeneousEigenvector_zero_iff (U : QubitMatrix 0)
    (v : UnaryState) (z : ℂ) :
    NativeHomogeneousEigenvector U v z ↔ U emptyBits emptyBits = z := by
  have hentry (x : Bits 0) : x = emptyBits := Subsingleton.elim _ _
  constructor
  · intro h
    have he := congrFun h emptyBits
    simpa [NativeHomogeneousEigenvector, applyMatrix, homogeneousState_zero,
      hentry, Fintype.card_unique] using he
  · intro h
    unfold NativeHomogeneousEigenvector
    funext x
    simpa [applyMatrix, homogeneousState_zero, hentry, Fintype.card_unique] using h

end

end AdditiveDichotomyRebuild.SingularUnarySolutions
