import AdditiveDichotomyRebuild.ProjectiveTower

/-!
# Scalar kernels and determinant-one ordered placements

In dimension N > 0, a scalar matrix zI with determinant ±1 satisfies
`z^(2*N) = 1`. Its scalar therefore lies in a finite set of roots of
unity. A matrix group with this determinant restriction and finite
projective image is finite.

For `widthGroup`, reindexing the computational basis puts an ordered
placement in block diagonal form with one native block for each string
on unused wires. Native gates of determinant one and wire permutations
of determinant ±1 thus give the required determinant restriction.
Width zero is included since `Bits 0` has cardinality one.
-/

namespace AdditiveDichotomyRebuild.FiniteScalarKernel

open GateSemantics ProjectiveTower
open scoped BigOperators
open scoped Classical

noncomputable section

/-! ## Nonzero dimension and a finite polynomial root set -/

/-- No assumption about a root-of-unity group or its cardinality is used. -/
theorem finite_setOf_pow_eq_one (m : ℕ) (hm : 0 < m) :
    Set.Finite {z : ℂ | z ^ m = 1} := by
  have hp : (Polynomial.X ^ m - 1 : Polynomial ℂ) ≠ 0 := by
    intro hzero
    have h := congrArg (Polynomial.eval (0 : ℂ)) hzero
    simp [Nat.ne_of_gt hm] at h
  simpa [Polynomial.IsRoot, sub_eq_zero] using Polynomial.finite_setOfPred_isRoot hp

/-- The determinant restriction is a concrete statement about matrix entries. -/
def HasSignedDeterminant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : Prop :=
  Matrix.det M = 1 ∨ Matrix.det M = -1

theorem scalar_pow_two_card_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {z : ℂ}
    (hscalar : M = z • (1 : Matrix ι ι ℂ)) (hdet : HasSignedDeterminant M) :
    z ^ (2 * Fintype.card ι) = 1 := by
  have hd : z ^ Fintype.card ι = 1 ∨ z ^ Fintype.card ι = -1 := by
    simpa [HasSignedDeterminant, hscalar, Matrix.det_smul] using hdet
  calc
    z ^ (2 * Fintype.card ι) = (z ^ Fintype.card ι) ^ 2 := by
      rw [Nat.mul_comm 2 (Fintype.card ι), pow_mul]
    _ = 1 := by
      rcases hd with hd | hd <;> rw [hd] <;> norm_num

/-- The ACTUAL scalar matrices in a subgroup are finite. The positivity
assumption is explicit: it supplies a diagonal entry that recovers the scalar.
Neither finiteness of a scalar kernel nor finite order is assumed. -/
theorem scalarElements_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : 0 < Fintype.card ι) (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (hdet : ∀ u ∈ H, HasSignedDeterminant (u : Matrix ι ι ℂ)) :
    Finite {u : H // ∃ z : ℂ,
      ((u : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = z • (1 : Matrix ι ι ℂ)} := by
  classical
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hN
  let roots : Set ℂ := {z | z ^ (2 * Fintype.card ι) = 1}
  have hroots : roots.Finite :=
    finite_setOf_pow_eq_one _ (Nat.mul_pos (by omega) hN)
  letI : Finite roots := hroots.to_subtype
  let f : {u : H // ∃ z : ℂ,
      ((u : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = z • (1 : Matrix ι ι ℂ)} → roots :=
    fun u => ⟨(((u.1 : H) : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) i i, by
      rcases u.2 with ⟨z, hz⟩
      change (((u.1 : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) i i) ^
        (2 * Fintype.card ι) = 1
      simpa [hz] using scalar_pow_two_card_eq_one hz (hdet u.1.1 u.1.2)⟩
  apply Finite.of_injective f
  intro u v huv
  have hdiag := congrArg (fun r : roots => r.1) huv
  change (((u.1 : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) i i) =
    (((v.1 : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) i i) at hdiag
  rcases u.2 with ⟨zu, hzu⟩
  rcases v.2 with ⟨zv, hzv⟩
  have hz : zu = zv := by simpa [hzu, hzv] using hdiag
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  rw [hzu, hzv, hz]

/-! ## Finite image plus the proved finite scalar kernel -/

/-- Restrict a group homomorphism to a subgroup and its actual image. -/
def subgroupImageHom {A Q : Type*} [Group A] [Group Q]
    (H : Subgroup A) (f : A →* Q) : H →* H.map f where
  toFun u := ⟨f u.1, ⟨u.1, u.2, rfl⟩⟩
  map_one' := by apply Subtype.ext; exact map_one f
  map_mul' u v := by apply Subtype.ext; exact map_mul f u.1 v.1

/-- A reusable finite-dimensional matrix theorem. The map may kill only
scalar matrices: the hypothesis identifies each of its kernel elements as a
literal scalar matrix, rather than assuming that its kernel is finite. The
actual ambient-scalar quotient is instantiated below. -/
theorem matrixSubgroup_finite_of_scalar_kernel {ι Q : Type*}
    [Fintype ι] [DecidableEq ι] [Group Q]
    (hN : 0 < Fintype.card ι) (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (f : (Matrix ι ι ℂ)ˣ →* Q)
    (hscalar : ∀ u, f u = 1 → ∃ z : ℂ,
      (u : Matrix ι ι ℂ) = z • (1 : Matrix ι ι ℂ))
    (hdet : ∀ u ∈ H, HasSignedDeterminant (u : Matrix ι ι ℂ))
    (hfinite : Finite (H.map f)) : Finite H := by
  classical
  let q := subgroupImageHom H f
  letI : Finite {u : H // ∃ z : ℂ,
      ((u : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = z • (1 : Matrix ι ι ℂ)} :=
    scalarElements_finite hN H hdet
  have hker : Finite q.ker := by
    let j : q.ker → {u : H // ∃ z : ℂ,
        ((u : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = z • (1 : Matrix ι ι ℂ)} :=
      fun u => ⟨u.1, hscalar u.1.1 (by
        have hu : q u.1 = 1 := u.2
        exact congrArg Subtype.val hu)⟩
    apply Finite.of_injective j
    intro u v huv
    apply Subtype.ext
    have h := congrArg Subtype.val huv
    exact h
  letI : Finite q.ker := hker
  letI : Finite (H.map f) := hfinite
  letI : Fintype q.ker := Fintype.ofFinite q.ker
  letI : Fintype (H.map f) := Fintype.ofFinite (H.map f)
  letI : Fintype H := Group.fintypeOfKerOfCodom q
  infer_instance

/-! ## The literal ambient-scalar quotient in any positive dimension -/

/-- General finite-index version of `ProjectiveTower.scalarUnit`. -/
def matrixScalarUnit (ι : Type*) [Fintype ι] [DecidableEq ι]
    (z : ℂˣ) : (Matrix ι ι ℂ)ˣ where
  val := (z : ℂ) • (1 : Matrix ι ι ℂ)
  inv := ((z⁻¹ : ℂˣ) : ℂ) • (1 : Matrix ι ι ℂ)
  val_inv := by simp [smul_mul_assoc, mul_smul_comm, smul_smul]
  inv_val := by simp [smul_mul_assoc, mul_smul_comm, smul_smul]

def matrixScalarHom (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ℂˣ →* (Matrix ι ι ℂ)ˣ where
  toFun := matrixScalarUnit ι
  map_one' := by
    apply Units.ext
    simp [matrixScalarUnit]
  map_mul' z w := by
    apply Units.ext
    simp [matrixScalarUnit, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

def matrixScalarSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix ι ι ℂ)ˣ := (matrixScalarHom ι).range

theorem matrixScalarUnit_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℂˣ) (u : (Matrix ι ι ℂ)ˣ) :
    matrixScalarUnit ι z * u = u * matrixScalarUnit ι z := by
  apply Units.ext
  change ((z : ℂ) • (1 : Matrix ι ι ℂ)) * (u : Matrix ι ι ℂ) =
    (u : Matrix ι ι ℂ) * ((z : ℂ) • (1 : Matrix ι ι ℂ))
  simp [smul_mul_assoc, mul_smul_comm]

instance matrixScalarSubgroup_normal (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (matrixScalarSubgroup ι).Normal where
  conj_mem := by
    intro u hu g
    rcases hu with ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    change matrixScalarUnit ι z = g * matrixScalarUnit ι z * g⁻¹
    rw [← matrixScalarUnit_commute z g]
    simp [mul_assoc]

/-- An arbitrary actual matrix-unit subgroup with finite ambient-scalar
projective image and determinant image in {1,-1} is finite. The ambient
quotient is constructed here; no condition about an abstract quotient or
the center of the generated subgroup is an input. -/
theorem matrixSubgroup_finite_of_finite_projectiveImage
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : 0 < Fintype.card ι) (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (hdet : ∀ u ∈ H, HasSignedDeterminant (u : Matrix ι ι ℂ))
    (hfinite : Finite (H.map (QuotientGroup.mk' (matrixScalarSubgroup ι)))) :
    Finite H := by
  apply matrixSubgroup_finite_of_scalar_kernel hN H
    (QuotientGroup.mk' (matrixScalarSubgroup ι)) ?_ hdet hfinite
  intro u hu
  have hu' : u ∈ matrixScalarSubgroup ι := (QuotientGroup.eq_one_iff u).mp hu
  rcases hu' with ⟨z, hz⟩
  refine ⟨(z : ℂ), ?_⟩
  exact congrArg (fun v : (Matrix ι ι ℂ)ˣ => (v : Matrix ι ι ℂ)) hz.symm

/-- Every bit basis is nonempty, even at width zero. -/
theorem bits_card_pos (n : ℕ) : 0 < Fintype.card (Bits n) := by
  exact Fintype.card_pos_iff.mpr ⟨fun _ => (0 : Bit)⟩

/-- The scalar bound uses dimension 2^n, not the number n of physical wires. -/
theorem bits_card (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits, Bit]

@[simp] theorem bits_zero_card : Fintype.card (Bits 0) = 1 := by
  simpa using bits_card 0

theorem widthScalarKernel_scalar_pow {G : GateLibrary} {n : ℕ}
    (hdet : ∀ u ∈ widthGroup G n, HasSignedDeterminant (u : QubitMatrix n))
    (u : widthScalarKernel G n) :
    ∃ z : ℂˣ,
      (((u.1 : widthGroup G n) : AmbientGroup n) : QubitMatrix n) =
        (z : ℂ) • (1 : QubitMatrix n) ∧
      (z : ℂ) ^ (2 * 2 ^ n) = 1 := by
  rcases (mem_widthScalarKernel_iff u.1).mp u.2 with ⟨z, hz⟩
  refine ⟨z, hz, ?_⟩
  simpa only [bits_card] using
    scalar_pow_two_card_eq_one hz (hdet u.1.1 u.1.2)

/-- A finite projective image under the established ambient scalar quotient
and signed determinant imply an actually finite ordinary matrix-unit group. -/
theorem widthGroup_finite_of_signed_determinant (G : GateLibrary) (n : ℕ)
    (hdet : ∀ u ∈ widthGroup G n, HasSignedDeterminant (u : QubitMatrix n))
    (hfinite : Finite (projectiveWidthGroup G n)) : Finite (widthGroup G n) := by
  apply matrixSubgroup_finite_of_scalar_kernel (bits_card_pos n)
    (widthGroup G n) (projectivize n) ?_ hdet hfinite
  intro u hu
  rcases (projectivize_eq_one_iff u).mp hu with ⟨z, hz⟩
  exact ⟨(z : ℂ), hz⟩

/-- The actual scalar subgroup inside the width group is finite before any
projective-finiteness assumption is used. -/
theorem widthScalarKernel_finite (G : GateLibrary) (n : ℕ)
    (hdet : ∀ u ∈ widthGroup G n, HasSignedDeterminant (u : QubitMatrix n)) :
    Finite (widthScalarKernel G n) := by
  letI : Finite {u : widthGroup G n // ∃ z : ℂ,
      ((u : AmbientGroup n) : QubitMatrix n) = z • (1 : QubitMatrix n)} :=
    scalarElements_finite (bits_card_pos n) (widthGroup G n) hdet
  let j : widthScalarKernel G n → {u : widthGroup G n // ∃ z : ℂ,
      ((u : AmbientGroup n) : QubitMatrix n) = z • (1 : QubitMatrix n)} :=
    fun u => ⟨u.1, by
      rcases (mem_widthScalarKernel_iff u.1).mp u.2 with ⟨z, hz⟩
      exact ⟨(z : ℂ), hz⟩⟩
  apply Finite.of_injective j
  intro u v huv
  apply Subtype.ext
  have h := congrArg Subtype.val huv
  exact h

/-! ## Ordered placement is a literal repeated block matrix -/

abbrev UnusedWire {k n : ℕ} (p : Placement k n) :=
  {w : Fin n // w ∉ Set.range p}

abbrev UnusedBits {k n : ℕ} (p : Placement k n) := UnusedWire p → Bit

/-- Combine local port values and values on the complement of the injection. -/
def joinPlacement {k n : ℕ} (p : Placement k n) (u : Bits k)
    (c : UnusedBits p) : Bits n := by
  classical
  exact fun w => if hw : w ∈ Set.range p then u (Classical.choose hw) else c ⟨w, hw⟩

@[simp] theorem restrict_joinPlacement {k n : ℕ} (p : Placement k n)
    (u : Bits k) (c : UnusedBits p) : restrict p (joinPlacement p u c) = u := by
  classical
  funext i
  have hi : p i ∈ Set.range p := ⟨i, rfl⟩
  have hpre : Classical.choose hi = i := p.injective (Classical.choose_spec hi)
  simp only [restrict, joinPlacement, dif_pos hi, hpre]

@[simp] theorem joinPlacement_unused {k n : ℕ} (p : Placement k n)
    (u : Bits k) (c : UnusedBits p) (w : UnusedWire p) :
    joinPlacement p u c w.1 = c w := by
  classical
  simp only [joinPlacement, dif_neg w.2]

/-- The full bitstring splits into ordered native ports and unused wires.
This is valid for zero arity, zero width, and non-monotone injections. -/
def placementSplitEquiv {k n : ℕ} (p : Placement k n) :
    Bits n ≃ Bits k × UnusedBits p where
  toFun x := (restrict p x, fun w => x w.1)
  invFun q := joinPlacement p q.1 q.2
  left_inv x := by
    apply eq_of_restrict_eq_of_agreeOff
    · exact restrict_joinPlacement p _ _
    · intro w hw
      exact joinPlacement_unused p _ _ ⟨w, hw⟩
  right_inv q := by
    apply Prod.ext
    · exact restrict_joinPlacement p q.1 q.2
    · funext w
      exact joinPlacement_unused p q.1 q.2 w

theorem agreeOff_iff_unused_eq {k n : ℕ} (p : Placement k n) (y x : Bits n) :
    AgreeOff p y x ↔ (fun w : UnusedWire p => y w.1) =
      (fun w : UnusedWire p => x w.1) := by
  constructor
  · intro h
    funext w
    exact h w.1 w.2
  · intro h w hw
    exact congrFun h ⟨w, hw⟩

/-- A simultaneous reindexing, not an assumed tensor/determinant interface. -/
theorem place_eq_blockDiagonal_submatrix {k n : ℕ} (p : Placement k n)
    (U : QubitMatrix k) :
    place p U = (Matrix.blockDiagonal (fun _ : UnusedBits p => U)).submatrix
      (placementSplitEquiv p) (placementSplitEquiv p) := by
  classical
  ext y x
  change (if AgreeOff p y x then U (restrict p y) (restrict p x) else 0) =
    (if (fun w : UnusedWire p => y w.1) = (fun w : UnusedWire p => x w.1)
      then U (restrict p y) (restrict p x) else 0)
  rw [agreeOff_iff_unused_eq]
  split_ifs <;> rfl

theorem card_unusedWire {k n : ℕ} (p : Placement k n) :
    Fintype.card (UnusedWire p) = n - k := by
  classical
  change Fintype.card {w : Fin n // ¬w ∈ Set.range p} = n - k
  rw [Fintype.card_subtype_compl]
  rw [Fintype.card_range p]
  simp

theorem card_unusedBits {k n : ℕ} (p : Placement k n) :
    Fintype.card (UnusedBits p) = 2 ^ (n - k) := by
  classical
  change Fintype.card (UnusedWire p → Bit) = 2 ^ (n - k)
  rw [Fintype.card_fun, card_unusedWire]
  simp [Bit]

/-- The exact manuscript exponent, proved for every ordered injection. -/
theorem place_det {k n : ℕ} (p : Placement k n) (U : QubitMatrix k) :
    Matrix.det (place p U) = (Matrix.det U) ^ (2 ^ (n - k)) := by
  classical
  rw [place_eq_blockDiagonal_submatrix, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]
  simp only [Finset.prod_const, Finset.card_univ, card_unusedBits]

theorem place_det_one {k n : ℕ} (p : Placement k n) (U : QubitMatrix k)
    (hdet : Matrix.det U = 1) : Matrix.det (place p U) = 1 := by
  rw [place_det, hdet, one_pow]

/-! ## Physical permutations and closure preserve signed determinant -/

/-- Real permutation entries make adjoint and transpose agree. The ordinary
unitarity identity then implies determinant squared equals one. -/
theorem permutationMatrix_signed_determinant {n : ℕ}
    (e : Equiv.Perm (Bits n)) : HasSignedDeterminant (permutationMatrix e) := by
  classical
  have htranspose : (permutationMatrix e).conjTranspose =
      (permutationMatrix e).transpose := by
    ext y x
    simp [permutationMatrix, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hsq := congrArg Matrix.det (permutationMatrix_isUnitary e).1
  rw [htranspose, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hsq
  have hzero : (Matrix.det (permutationMatrix e) - 1) *
      (Matrix.det (permutationMatrix e) + 1) = 0 := by
    calc
      _ = Matrix.det (permutationMatrix e) * Matrix.det (permutationMatrix e) - 1 := by ring
      _ = 0 := by rw [hsq]; ring
  rcases mul_eq_zero.mp hzero with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    simpa using congrArg (fun z : ℂ => z - 1) h

theorem physicalPermutation_signed_determinant {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : HasSignedDeterminant (physicalPermutation σ) :=
  permutationMatrix_signed_determinant (wireAction σ)

/-- The subgroup of invertible matrices with determinant ±1. Closure
under inversion follows by taking determinants in the identity A A⁻¹ = I. -/
def signedDeterminantSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix ι ι ℂ)ˣ where
  carrier := {u | HasSignedDeterminant (u : Matrix ι ι ℂ)}
  one_mem' := Or.inl (by simp)
  mul_mem' := by
    intro u v hu hv
    change Matrix.det ((u * v : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = 1 ∨
      Matrix.det ((u * v : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = -1
    simp only [Units.val_mul, Matrix.det_mul]
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv]
  inv_mem' := by
    intro u hu
    have hmul : Matrix.det (u : Matrix ι ι ℂ) *
        Matrix.det ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = 1 := by
      rw [← Matrix.det_mul]
      simp
    rcases hu with hu | hu
    · left
      simpa [hu] using hmul
    · right
      have hneg : -Matrix.det ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = 1 := by
        simpa [hu] using hmul
      simpa using congrArg (fun z : ℂ => -z) hneg

/-- The native determinant normalization is the only input here; determinant
one after placement and determinant signs throughout the closure are proved. -/
theorem widthGroup_le_signedDeterminantSubgroup (G : GateLibrary) (n : ℕ)
    (hdet : ∀ g, Matrix.det (G.matrix g) = 1) :
    widthGroup G n ≤ signedDeterminantSubgroup (Bits n) := by
  apply (Subgroup.closure_le _).mpr
  rintro u (⟨a, rfl⟩ | ⟨σ, rfl⟩)
  · exact Or.inl (place_det_one a.placement (G.matrix a.gate) (hdet a.gate))
  · exact physicalPermutation_signed_determinant σ

theorem widthGroup_signed_determinant (G : GateLibrary) (n : ℕ)
    (hdet : ∀ g, Matrix.det (G.matrix g) = 1)
    {u : AmbientGroup n} (hu : u ∈ widthGroup G n) :
    HasSignedDeterminant (u : QubitMatrix n) :=
  widthGroup_le_signedDeterminantSubgroup G n hdet hu

/-- Concrete finite-lift theorem for determinant-normalized native gates.
There is NO finite-kernel, placed-determinant, or finite-ordinary-group premise.
It applies at every n, including n = 0. Native normalization and the fixed
number field are supplied by separate modules. -/
theorem widthGroup_finite_of_native_det_one (G : GateLibrary) (n : ℕ)
    (hdet : ∀ g, Matrix.det (G.matrix g) = 1)
    (hfinite : Finite (projectiveWidthGroup G n)) : Finite (widthGroup G n) := by
  apply widthGroup_finite_of_signed_determinant G n ?_ hfinite
  intro u hu
  exact widthGroup_signed_determinant G n hdet hu

theorem widthScalarKernel_finite_of_native_det_one (G : GateLibrary) (n : ℕ)
    (hdet : ∀ g, Matrix.det (G.matrix g) = 1) :
    Finite (widthScalarKernel G n) := by
  apply widthScalarKernel_finite G n
  intro u hu
  exact widthGroup_signed_determinant G n hdet hu

end

end AdditiveDichotomyRebuild.FiniteScalarKernel
