import AdditiveDichotomyRebuild.PlacementUnitary
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Width groups and their projective images

The subgroup `widthGroup` of the invertible complex matrices is generated
by ordered placements of native gates and physical wire permutations.
Its projective image lies in the ambient group modulo scalar matrices.
The center of the generated group may also contain nonscalar gates.

`FiniteTowerRigidityTarget` states that projective finiteness at every
width implies membership in the structural union. The predicate
`InfiniteResidualHypothesis` describes libraries outside the product
and monomial classes with an infinite projective group at some width.
-/

namespace AdditiveDichotomyRebuild.ProjectiveTower

open GateSemantics
open scoped BigOperators

noncomputable section

/-- Invertible, literal complex matrices on the complete n-bit basis. -/
abbrev AmbientGroup (n : ℕ) := (QubitMatrix n)ˣ

/-! ## Actual unitaries inside the matrix-unit group -/

theorem matrixUnit_inv_eq_conjTranspose {n : ℕ} (u : AmbientGroup n)
    (hu : IsUnitary (u : QubitMatrix n)) :
    ((u⁻¹ : AmbientGroup n) : QubitMatrix n) =
      (u : QubitMatrix n).conjTranspose := by
  calc
    ((u⁻¹ : AmbientGroup n) : QubitMatrix n) =
        ((u⁻¹ : AmbientGroup n) : QubitMatrix n) * 1 := by simp
    _ = ((u⁻¹ : AmbientGroup n) : QubitMatrix n) *
        ((u : QubitMatrix n) * (u : QubitMatrix n).conjTranspose) := by
          rw [hu.2]
    _ = (u : QubitMatrix n).conjTranspose := by
          rw [← mul_assoc]
          simp

def unitarySubgroup (n : ℕ) : Subgroup (AmbientGroup n) where
  carrier := {u | IsUnitary (u : QubitMatrix n)}
  one_mem' := isUnitary_one
  mul_mem' := by
    intro u v hu hv
    exact hu.mul hv
  inv_mem' := by
    intro u hu
    change IsUnitary ((u⁻¹ : AmbientGroup n) : QubitMatrix n)
    rw [matrixUnit_inv_eq_conjTranspose u hu]
    constructor
    · simpa only [Matrix.conjTranspose_conjTranspose] using hu.2
    · simpa only [Matrix.conjTranspose_conjTranspose] using hu.1

/-- This is the actual unitary group, realized as a subgroup of matrix units. -/
abbrev UnitaryGroup (n : ℕ) := unitarySubgroup n

/-! ## Basis permutation matrices and physical wire permutations -/

/-- A permutation of basis vectors, with output index first. -/
def permutationMatrix {n : ℕ} (e : Equiv.Perm (Bits n)) : QubitMatrix n := by
  classical
  exact fun y x => if y = e x then 1 else 0

@[simp] theorem permutationMatrix_one (n : ℕ) :
    permutationMatrix (1 : Equiv.Perm (Bits n)) = 1 := by
  classical
  ext y x
  by_cases h : y = x <;> simp [permutationMatrix, Matrix.one_apply, h]

theorem permutationMatrix_left_apply {n : ℕ} (e : Equiv.Perm (Bits n))
    (U : QubitMatrix n) (y x : Bits n) :
    (permutationMatrix e * U) y x = U (e.symm y) x := by
  classical
  have heq (z : Bits n) : y = e z ↔ z = e.symm y := by
    constructor
    · intro h
      simpa using (congrArg e.symm h).symm
    · intro h
      simpa using (congrArg e h).symm
  simp only [Matrix.mul_apply, permutationMatrix]
  simp_rw [heq]
  simp

theorem permutationMatrix_right_apply {n : ℕ} (e : Equiv.Perm (Bits n))
    (U : QubitMatrix n) (y x : Bits n) :
    (U * permutationMatrix e) y x = U y (e x) := by
  classical
  simp [Matrix.mul_apply, permutationMatrix, mul_ite]

/-- Multiplication follows the usual active permutation convention. -/
theorem permutationMatrix_mul {n : ℕ} (e f : Equiv.Perm (Bits n)) :
    permutationMatrix (e * f) = permutationMatrix e * permutationMatrix f := by
  classical
  ext y x
  rw [permutationMatrix_right_apply]
  rfl

@[simp] theorem permutationMatrix_conjTranspose {n : ℕ}
    (e : Equiv.Perm (Bits n)) :
    (permutationMatrix e).conjTranspose = permutationMatrix e⁻¹ := by
  classical
  ext y x
  have heq : x = e y ↔ y = e.symm x := by
    constructor
    · intro h
      simpa using (congrArg e.symm h).symm
    · intro h
      simpa using (congrArg e h).symm
  change star (if x = e y then (1 : ℂ) else 0) =
    (if y = e.symm x then (1 : ℂ) else 0)
  by_cases h : x = e y
  · simp only [if_pos h, if_pos (heq.mp h), star_one]
  · have h' : ¬ y = e.symm x := fun hy => h (heq.mpr hy)
    simp [h, h']

theorem permutationMatrix_isUnitary {n : ℕ} (e : Equiv.Perm (Bits n)) :
    IsUnitary (permutationMatrix e) := by
  constructor
  · rw [permutationMatrix_conjTranspose, ← permutationMatrix_mul,
      inv_mul_cancel, permutationMatrix_one]
  · rw [permutationMatrix_conjTranspose, ← permutationMatrix_mul,
      mul_inv_cancel, permutationMatrix_one]

/-- Every displayed permutation matrix supplies a genuine matrix unit. -/
def permutationUnitHom (n : ℕ) : Equiv.Perm (Bits n) →* AmbientGroup n where
  toFun e := toMatrixUnit (permutationMatrix e) (permutationMatrix_isUnitary e)
  map_one' := by
    apply Units.ext
    exact permutationMatrix_one n
  map_mul' e f := by
    apply Units.ext
    exact permutationMatrix_mul e f

/-- Active physical wire permutation: the bit at wire i moves to σ i.
This is a very special basis permutation, not a free arbitrary classical
permutation of the 2^n basis states. -/
def wireAction {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) where
  toFun x := fun w => x (σ.symm w)
  invFun x := fun w => x (σ w)
  left_inv x := by
    funext w
    simp
  right_inv x := by
    funext w
    simp

@[simp] theorem wireAction_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Bits n) (w : Fin n) : wireAction σ x w = x (σ.symm w) := rfl

@[simp] theorem wireAction_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Bits n) (w : Fin n) : (wireAction σ).symm x w = x (σ w) := rfl

def wireActionHom (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Bits n) where
  toFun := wireAction
  map_one' := by
    ext x w
    rfl
  map_mul' σ τ := by
    ext x w
    rfl

def physicalPermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) : QubitMatrix n :=
  permutationMatrix (wireAction σ)

def physicalPermutationHom (n : ℕ) : Equiv.Perm (Fin n) →* AmbientGroup n :=
  (permutationUnitHom n).comp (wireActionHom n)

@[simp] theorem physicalPermutationHom_val {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (physicalPermutationHom n σ : QubitMatrix n) = physicalPermutation σ := rfl

theorem physicalPermutation_isUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsUnitary (physicalPermutation σ) := permutationMatrix_isUnitary _

/-- The proof-level wire permutations form a finite set at each width. -/
theorem physicalPermutation_range_finite (n : ℕ) :
    (Set.range (physicalPermutationHom n)).Finite := Set.finite_range _

/-- Conjugation is literal simultaneous reindexing of the two endpoints. -/
theorem permutationMatrix_conjugate_apply {n : ℕ}
    (e : Equiv.Perm (Bits n)) (U : QubitMatrix n) (y x : Bits n) :
    (permutationMatrix e * U * permutationMatrix e⁻¹) y x =
      U (e.symm y) (e.symm x) := by
  rw [permutationMatrix_right_apply, permutationMatrix_left_apply]
  rfl

/-- A final physical permutation changes only the selected output string.
It introduces neither normalization nor a sum over endpoints. -/
theorem physicalPermutation_left_apply {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (U : QubitMatrix n) (y x : Bits n) :
    (physicalPermutation σ * U) y x = U ((wireAction σ).symm y) x :=
  permutationMatrix_left_apply _ U y x

/-! ## Relabeling preserves the ordered native ports -/

def relabelPlacement {k n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : Placement k n) : Placement k n := p.trans σ.toEmbedding

@[simp] theorem restrict_relabelPlacement {k n : ℕ}
    (σ : Equiv.Perm (Fin n)) (p : Placement k n) (x : Bits n) :
    restrict (relabelPlacement σ p) x = restrict p ((wireAction σ).symm x) := rfl

theorem agreeOff_relabelPlacement {k n : ℕ}
    (σ : Equiv.Perm (Fin n)) (p : Placement k n) (y x : Bits n) :
    AgreeOff (relabelPlacement σ p) y x ↔
      AgreeOff p ((wireAction σ).symm y) ((wireAction σ).symm x) := by
  constructor
  · intro h w hw
    change y (σ w) = x (σ w)
    apply h (σ w)
    rintro ⟨i, hi⟩
    apply hw
    refine ⟨i, ?_⟩
    exact σ.injective hi
  · intro h w hw
    have hnot : σ.symm w ∉ Set.range p := by
      rintro ⟨i, hi⟩
      apply hw
      refine ⟨i, ?_⟩
      change σ (p i) = w
      rw [hi]
      exact σ.apply_symm_apply w
    have h' := h (σ.symm w) hnot
    change y (σ (σ.symm w)) = x (σ (σ.symm w)) at h'
    simpa using h'

/-- Physical conjugation relabels the injection, including its port order. -/
theorem place_relabelPlacement {k n : ℕ}
    (σ : Equiv.Perm (Fin n)) (p : Placement k n) (U : QubitMatrix k) :
    physicalPermutation σ * place p U * (physicalPermutation σ).conjTranspose =
      place (relabelPlacement σ p) U := by
  classical
  ext y x
  change (permutationMatrix (wireAction σ) * place p U *
    (permutationMatrix (wireAction σ)).conjTranspose) y x = _
  rw [permutationMatrix_conjTranspose, permutationMatrix_conjugate_apply]
  simp only [place, restrict_relabelPlacement, agreeOff_relabelPlacement]

/-! ## Native and permutation-augmented width groups -/

def nativeGateUnit {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) : AmbientGroup n :=
  toMatrixUnit a.matrix a.isUnitary

@[simp] theorem nativeGateUnit_val {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) :
    (nativeGateUnit a : QubitMatrix n) = a.matrix := rfl

def nativeGenerators (G : GateLibrary) (n : ℕ) : Set (AmbientGroup n) :=
  Set.range (nativeGateUnit (G := G) (n := n))

def nativeWidthGroup (G : GateLibrary) (n : ℕ) : Subgroup (AmbientGroup n) :=
  Subgroup.closure (nativeGenerators G n)

/-- Exactly the generators in the manuscript's definition of Γ_n. -/
def widthGenerators (G : GateLibrary) (n : ℕ) : Set (AmbientGroup n) :=
  nativeGenerators G n ∪ Set.range (physicalPermutationHom n)

/-- Γ_n is an ordinary subgroup: inverses are allowed in this structural
object, even though a native circuit itself is a positive gate word. -/
def widthGroup (G : GateLibrary) (n : ℕ) : Subgroup (AmbientGroup n) :=
  Subgroup.closure (widthGenerators G n)

theorem nativeGateUnit_mem_nativeWidthGroup {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) : nativeGateUnit a ∈ nativeWidthGroup G n :=
  Subgroup.subset_closure ⟨a, rfl⟩

theorem nativeWidthGroup_le_widthGroup (G : GateLibrary) (n : ℕ) :
    nativeWidthGroup G n ≤ widthGroup G n := by
  apply (Subgroup.closure_le _).mpr
  intro u hu
  exact Subgroup.subset_closure (Or.inl hu)

theorem nativeGateUnit_mem_widthGroup {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) : nativeGateUnit a ∈ widthGroup G n :=
  nativeWidthGroup_le_widthGroup G n (nativeGateUnit_mem_nativeWidthGroup a)

theorem physicalPermutation_mem_widthGroup (G : GateLibrary) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : physicalPermutationHom n σ ∈ widthGroup G n :=
  Subgroup.subset_closure (Or.inr ⟨σ, rfl⟩)

/-- The generated group lies in the literal unitary subgroup. This uses the
proved placement theorem, not an assumed unitary-placement interface. -/
theorem widthGroup_le_unitarySubgroup (G : GateLibrary) (n : ℕ) :
    widthGroup G n ≤ unitarySubgroup n := by
  apply (Subgroup.closure_le _).mpr
  intro u hu
  rcases hu with ⟨a, rfl⟩ | ⟨σ, rfl⟩
  · exact a.isUnitary
  · exact physicalPermutation_isUnitary σ

theorem widthGroup_isUnitary {G : GateLibrary} {n : ℕ}
    {u : AmbientGroup n} (hu : u ∈ widthGroup G n) :
    IsUnitary (u : QubitMatrix n) := widthGroup_le_unitarySubgroup G n hu

def circuitUnit {G : GateLibrary} {n : ℕ} (c : Circuit G n) : AmbientGroup n :=
  toMatrixUnit (evaluate c) (evaluate_isUnitary c)

@[simp] theorem circuitUnit_nil (G : GateLibrary) (n : ℕ) :
    circuitUnit ([] : Circuit G n) = 1 := by
  apply Units.ext
  rfl

@[simp] theorem circuitUnit_cons {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) (c : Circuit G n) :
    circuitUnit (a :: c) = circuitUnit c * nativeGateUnit a := by
  apply Units.ext
  rfl

theorem circuitUnit_mem_nativeWidthGroup {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) : circuitUnit c ∈ nativeWidthGroup G n := by
  induction c with
  | nil =>
      rw [circuitUnit_nil]
      exact (nativeWidthGroup G n).one_mem
  | cons a c ih =>
      rw [circuitUnit_cons]
      exact (nativeWidthGroup G n).mul_mem ih (nativeGateUnit_mem_nativeWidthGroup a)

theorem circuitUnit_mem_widthGroup {G : GateLibrary} {n : ℕ}
    (c : Circuit G n) : circuitUnit c ∈ widthGroup G n :=
  nativeWidthGroup_le_widthGroup G n (circuitUnit_mem_nativeWidthGroup c)

def relabelApplication {G : GateLibrary} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (a : GateApplication G n) : GateApplication G n where
  gate := a.gate
  placement := relabelPlacement σ a.placement

theorem nativeGateUnit_conjugate {G : GateLibrary} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (a : GateApplication G n) :
    physicalPermutationHom n σ * nativeGateUnit a * (physicalPermutationHom n σ)⁻¹ =
      nativeGateUnit (relabelApplication σ a) := by
  apply Units.ext
  change physicalPermutation σ * place a.placement (G.matrix a.gate) *
      (physicalPermutation σ).conjTranspose =
    place (relabelPlacement σ a.placement) (G.matrix a.gate)
  exact place_relabelPlacement σ a.placement (G.matrix a.gate)

def conjugationHom {n : ℕ} (s : AmbientGroup n) : AmbientGroup n →* AmbientGroup n where
  toFun u := s * u * s⁻¹
  map_one' := by simp
  map_mul' u v := by simp [mul_assoc]

/-- Every physical wire permutation normalizes the subgroup generated
by the ordered placements of native gates. -/
theorem conjugate_nativeWidthGroup_mem {G : GateLibrary} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) {u : AmbientGroup n}
    (hu : u ∈ nativeWidthGroup G n) :
    physicalPermutationHom n σ * u * (physicalPermutationHom n σ)⁻¹ ∈
      nativeWidthGroup G n := by
  have hle : nativeWidthGroup G n ≤
      (nativeWidthGroup G n).comap (conjugationHom (physicalPermutationHom n σ)) := by
    apply (Subgroup.closure_le _).mpr
    rintro v ⟨a, rfl⟩
    change physicalPermutationHom n σ * nativeGateUnit a *
      (physicalPermutationHom n σ)⁻¹ ∈ nativeWidthGroup G n
    rw [nativeGateUnit_conjugate]
    exact nativeGateUnit_mem_nativeWidthGroup _
  exact hle hu

/-! ## Projectivization by actual ambient scalar matrices -/

/-- A nonzero complex scalar times the full identity, with its actual inverse.
There is no root-of-unity condition on native global phases. -/
def scalarUnit (n : ℕ) (z : ℂˣ) : AmbientGroup n where
  val := (z : ℂ) • (1 : QubitMatrix n)
  inv := ((z⁻¹ : ℂˣ) : ℂ) • (1 : QubitMatrix n)
  val_inv := by simp [smul_mul_assoc, mul_smul_comm, smul_smul]
  inv_val := by simp [smul_mul_assoc, mul_smul_comm, smul_smul]

@[simp] theorem scalarUnit_val (n : ℕ) (z : ℂˣ) :
    (scalarUnit n z : QubitMatrix n) = (z : ℂ) • (1 : QubitMatrix n) := rfl

def scalarUnitHom (n : ℕ) : ℂˣ →* AmbientGroup n where
  toFun := scalarUnit n
  map_one' := by
    apply Units.ext
    simp [scalarUnit]
  map_mul' z w := by
    apply Units.ext
    simp [scalarUnit, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

/-- The ambient scalar subgroup, NOT the center of `widthGroup G n`. -/
def scalarSubgroup (n : ℕ) : Subgroup (AmbientGroup n) := (scalarUnitHom n).range

theorem mem_scalarSubgroup_iff {n : ℕ} (u : AmbientGroup n) :
    u ∈ scalarSubgroup n ↔
      ∃ z : ℂˣ, (u : QubitMatrix n) = (z : ℂ) • (1 : QubitMatrix n) := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply Units.ext
    exact hz.symm

theorem scalarUnit_commute {n : ℕ} (z : ℂˣ) (u : AmbientGroup n) :
    scalarUnit n z * u = u * scalarUnit n z := by
  apply Units.ext
  change ((z : ℂ) • (1 : QubitMatrix n)) * (u : QubitMatrix n) =
    (u : QubitMatrix n) * ((z : ℂ) • (1 : QubitMatrix n))
  simp [smul_mul_assoc, mul_smul_comm]

instance scalarSubgroup_normal (n : ℕ) : (scalarSubgroup n).Normal where
  conj_mem := by
    intro u hu g
    rcases hu with ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    change scalarUnit n z = g * scalarUnit n z * g⁻¹
    rw [← scalarUnit_commute z g]
    simp [mul_assoc]

abbrev ProjectiveAmbientGroup (n : ℕ) := AmbientGroup n ⧸ scalarSubgroup n

def projectivize (n : ℕ) : AmbientGroup n →* ProjectiveAmbientGroup n :=
  QuotientGroup.mk' (scalarSubgroup n)

/-- Precisely scalar matrices are killed. A nonscalar central element of
Γ_n is therefore not silently identified with the identity. -/
theorem projectivize_eq_one_iff {n : ℕ} (u : AmbientGroup n) :
    projectivize n u = 1 ↔
      ∃ z : ℂˣ, (u : QubitMatrix n) = (z : ℂ) • (1 : QubitMatrix n) := by
  change (QuotientGroup.mk u : ProjectiveAmbientGroup n) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff, mem_scalarSubgroup_iff]

@[simp] theorem projectivize_scalarUnit (n : ℕ) (z : ℂˣ) :
    projectivize n (scalarUnit n z) = 1 :=
  (projectivize_eq_one_iff _).mpr ⟨z, rfl⟩

/-- Multiplying any invertible matrix by a global phase, or by any nonzero
scalar in the ambient GL group, does not change its projective image. -/
@[simp] theorem projectivize_scalar_mul {n : ℕ} (z : ℂˣ) (u : AmbientGroup n) :
    projectivize n (scalarUnit n z * u) = projectivize n u := by
  rw [map_mul, projectivize_scalarUnit, one_mul]

/-- The native projective group, before proof-level wire permutations. -/
def nativeProjectiveWidthGroup (G : GateLibrary) (n : ℕ) :
    Subgroup (ProjectiveAmbientGroup n) :=
  (nativeWidthGroup G n).map (projectivize n)

/-- The manuscript's projective image Γ̄_n. The quotient is taken in the
ambient group first, then the image of the actual generated group is used. -/
def projectiveWidthGroup (G : GateLibrary) (n : ℕ) :
    Subgroup (ProjectiveAmbientGroup n) :=
  (widthGroup G n).map (projectivize n)

/-- The scalar kernel inside Γ_n, also described without using its center. -/
def widthScalarKernel (G : GateLibrary) (n : ℕ) :
    Subgroup (widthGroup G n) :=
  (scalarSubgroup n).comap (widthGroup G n).subtype

theorem mem_widthScalarKernel_iff {G : GateLibrary} {n : ℕ}
    (u : widthGroup G n) :
    u ∈ widthScalarKernel G n ↔
      ∃ z : ℂˣ, ((u : AmbientGroup n) : QubitMatrix n) =
        (z : ℂ) • (1 : QubitMatrix n) :=
  mem_scalarSubgroup_iff (u : AmbientGroup n)

theorem projectivize_mem_widthGroup {G : GateLibrary} {n : ℕ}
    {u : AmbientGroup n} (hu : u ∈ widthGroup G n) :
    projectivize n u ∈ projectiveWidthGroup G n := ⟨u, hu, rfl⟩

/-! ## Projective finiteness at all widths and the structural alternatives -/

/-- Projective finiteness at every width, including width zero. This does
NOT assert finiteness of the ordinary group with its native scalar phases. -/
def AllWidthsProjectivelyFinite (G : GateLibrary) : Prop :=
  ∀ n : ℕ, Finite (projectiveWidthGroup G n)

/-- Literal infinitude at a single fixed width. `¬ Finite` is used as a
proposition, with no finite-lift or topological-closure assumption hidden. -/
def HasInfiniteProjectiveWidth (G : GateLibrary) : Prop :=
  ∃ n : ℕ, ¬ Finite (projectiveWidthGroup G n)

theorem not_allWidthsProjectivelyFinite_iff (G : GateLibrary) :
    ¬ AllWidthsProjectivelyFinite G ↔ HasInfiniteProjectiveWidth G := by
  classical
  simp only [AllWidthsProjectivelyFinite, HasInfiniteProjectiveWidth, not_forall]

theorem finiteTower_or_infiniteWidth (G : GateLibrary) :
    AllWidthsProjectivelyFinite G ∨ HasInfiniteProjectiveWidth G := by
  classical
  by_cases h : AllWidthsProjectivelyFinite G
  · exact Or.inl h
  · exact Or.inr ((not_allWidthsProjectivelyFinite_iff G).mp h)

/-- The assertion that projective finiteness at every width implies membership
in `InStructuralUnion`. The monomial and Pauli-normalizer conditions each
require one unary frame for all gates, regardless of arity. -/
def FiniteTowerRigidityTarget : Prop :=
  ∀ G : GateLibrary, AllWidthsProjectivelyFinite G → InStructuralUnion G

/-- The projective width group is infinite at some width, and the library
satisfies neither the product-preserving condition nor the common-frame
monomial condition. -/
def InfiniteResidualHypothesis (G : GateLibrary) : Prop :=
  HasInfiniteProjectiveWidth G ∧
    ¬ SatisfiesProductCondition G ∧ ¬ SatisfiesMonomialCondition G

end

end AdditiveDichotomyRebuild.ProjectiveTower
