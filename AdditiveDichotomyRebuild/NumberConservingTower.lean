import AdditiveDichotomyRebuild.NativePhaseReflection
import AdditiveDichotomyRebuild.FixedNumberField

/-!
# Vacuum normalization of a number-conserving tower

The sum of the one-wire excitation projectors is diagonal with entries
given by Hamming weight. Each number-conserving native unitary acts on
the vacuum by a unit phase. Dividing by this phase preserves the gate
labels, arities and projective width groups.

The normalized placements and wire permutations fix the vacuum vector.
The scalar kernel is therefore trivial, so projective finiteness implies
finiteness of the normalized width group. Restrictions to weight sectors
give representations over a common coefficient field and require no
postselection or additional gates. The construction includes width zero,
arity zero and empty libraries.
-/

namespace AdditiveDichotomyRebuild.NumberConservingTower

open GateSemantics ProjectiveTower
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## The literal excitation matrix and its computational eigenspaces -/

def weight {n : ℕ} (x : Bits n) : ℕ := ∑ i : Fin n, (x i).val

def vacuum (n : ℕ) : Bits n := fun _ => 0

@[simp] theorem weight_vacuum (n : ℕ) : weight (vacuum n) = 0 := by
  simp [weight, vacuum]

theorem weight_eq_zero_iff {n : ℕ} (x : Bits n) :
    weight x = 0 ↔ x = vacuum n := by
  constructor
  · intro hx
    funext i
    apply Fin.ext
    have hle : (x i).val ≤ ∑ j : Fin n, (x j).val :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((x j).val)) (Finset.mem_univ i)
    change (x i).val = 0
    change (x i).val ≤ weight x at hle
    omega
  · rintro rfl
    exact weight_vacuum n

/-- An actual injection selecting one physical wire. -/
def oneWirePlacement {n : ℕ} (i : Fin n) : Placement 1 n where
  toFun _ := i
  inj' a b _ := Subsingleton.elim a b

/-- On a single qubit this diagonal is exactly `|1⟩⟨1|`. -/
def excitationProjector : QubitMatrix 1 :=
  Matrix.diagonal (fun x : Bits 1 => ((x 0).val : ℂ))

theorem excitationProjector_apply (y x : Bits 1) :
    excitationProjector y x = if y = x ∧ x 0 = 1 then 1 else 0 := by
  classical
  by_cases hyx : y = x
  · subst y
    generalize hb : x 0 = b
    fin_cases b <;> simp [excitationProjector, Matrix.diagonal, hb]
  · simp [excitationProjector, Matrix.diagonal, hyx]

/-- Ordered placement of a diagonal matrix is still its literal diagonal. -/
theorem place_diagonal {r n : ℕ} (p : Placement r n) (d : Bits r → ℂ) :
    place p (Matrix.diagonal d) = Matrix.diagonal (fun x => d (restrict p x)) := by
  classical
  ext y x
  by_cases hyx : y = x
  · subst y
    simp [place, Matrix.diagonal]
  · by_cases hoff : AgreeOff p y x
    · have hlocal : restrict p y ≠ restrict p x := by
        intro hlocal
        exact hyx (eq_of_restrict_eq_of_agreeOff hlocal hoff)
      simp [place, Matrix.diagonal, hoff, hlocal, hyx]
    · simp [place, Matrix.diagonal, hoff, hyx]

/-- `N_n = ∑ᵢ |1⟩⟨1|ᵢ` with the established ordered-placement semantics. -/
def excitationNumber (n : ℕ) : QubitMatrix n :=
  ∑ i : Fin n, place (oneWirePlacement i) excitationProjector

theorem excitationNumber_eq_diagonal (n : ℕ) :
    excitationNumber n = Matrix.diagonal (fun x : Bits n => (weight x : ℂ)) := by
  classical
  ext y x
  simp only [excitationNumber, excitationProjector, place_diagonal,
    Matrix.sum_apply, restrict, oneWirePlacement]
  by_cases hyx : y = x
  · subst y
    simp [Matrix.diagonal, weight, Nat.cast_sum]
  · simp [Matrix.diagonal, hyx]

/-- The source's commutation condition, on actual complex matrices. -/
def ConservesNumber {n : ℕ} (U : QubitMatrix n) : Prop :=
  U * excitationNumber n = excitationNumber n * U

/-- Entrywise block support, not an assumed eigenspace decomposition. -/
def PreservesWeight {n : ℕ} (U : QubitMatrix n) : Prop :=
  ∀ y x, weight y ≠ weight x → U y x = 0

theorem mul_excitationNumber_apply {n : ℕ} (U : QubitMatrix n) (y x : Bits n) :
    (U * excitationNumber n) y x = U y x * (weight x : ℂ) := by
  classical
  simp [excitationNumber_eq_diagonal, Matrix.mul_apply, Matrix.diagonal, mul_ite]

theorem excitationNumber_mul_apply {n : ℕ} (U : QubitMatrix n) (y x : Bits n) :
    (excitationNumber n * U) y x = (weight y : ℂ) * U y x := by
  classical
  simp [excitationNumber_eq_diagonal, Matrix.mul_apply, Matrix.diagonal, ite_mul]

theorem conservesNumber_iff_preservesWeight {n : ℕ} (U : QubitMatrix n) :
    ConservesNumber U ↔ PreservesWeight U := by
  constructor
  · intro h y x hweight
    have hentry := congrArg (fun M : QubitMatrix n => M y x) h
    rw [mul_excitationNumber_apply, excitationNumber_mul_apply] at hentry
    have hcast : (weight y : ℂ) ≠ (weight x : ℂ) := by exact_mod_cast hweight
    have hzero : ((weight y : ℂ) - (weight x : ℂ)) * U y x = 0 := by
      linear_combination -hentry
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hcast)
  · intro h
    ext y x
    rw [mul_excitationNumber_apply, excitationNumber_mul_apply]
    by_cases hw : weight y = weight x
    · rw [hw, mul_comm]
    · rw [h y x hw]
      simp

theorem PreservesWeight.one (n : ℕ) : PreservesWeight (1 : QubitMatrix n) := by
  classical
  intro y x h
  have hyx : y ≠ x := fun heq => h (congrArg weight heq)
  simp [Matrix.one_apply, hyx]

theorem PreservesWeight.mul {n : ℕ} {U V : QubitMatrix n}
    (hU : PreservesWeight U) (hV : PreservesWeight V) : PreservesWeight (U * V) := by
  intro y x hyx
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z hz
  by_cases hyz : weight y = weight z
  · have hzx : weight z ≠ weight x := fun h => hyx (hyz.trans h)
    rw [hV z x hzx, mul_zero]
  · rw [hU y z hyz, zero_mul]

theorem PreservesWeight.smul {n : ℕ} {U : QubitMatrix n}
    (hU : PreservesWeight U) (z : ℂ) : PreservesWeight (z • U) := by
  intro y x hyx
  change z * U y x = 0
  rw [hU y x hyx, mul_zero]

theorem PreservesWeight.conjTranspose {n : ℕ} {U : QubitMatrix n}
    (hU : PreservesWeight U) : PreservesWeight U.conjTranspose := by
  intro y x hyx
  change star (U x y) = 0
  rw [hU x y (Ne.symm hyx), star_zero]

/-! ## Conservation survives ordered placements and physical permutations -/

theorem sum_occupied {r n : ℕ} (p : Placement r n) (x : Bits n) :
    (∑ w : Fin n, if w ∈ Set.range p then (x w).val else 0) =
      weight (restrict p x) := by
  classical
  rw [← Finset.sum_filter]
  unfold weight restrict
  refine Finset.sum_bij (fun w hw => Classical.choose (Finset.mem_filter.mp hw).2)
    ?_ ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_univ _
  · intro w hw v hv heq
    have hwp := Classical.choose_spec (Finset.mem_filter.mp hw).2
    have hvp := Classical.choose_spec (Finset.mem_filter.mp hv).2
    exact hwp.symm.trans ((congrArg p heq).trans hvp)
  · intro i hi
    refine ⟨p i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩, ?_⟩
    exact p.injective (Classical.choose_spec (show p i ∈ Set.range p from ⟨i, rfl⟩))
  · intro w hw
    rw [Classical.choose_spec (Finset.mem_filter.mp hw).2]

theorem weight_decomposition {r n : ℕ} (p : Placement r n) (x : Bits n) :
    weight x = weight (restrict p x) +
      ∑ w : Fin n, if w ∉ Set.range p then (x w).val else 0 := by
  classical
  rw [← sum_occupied p x, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases h : w ∈ Set.range p <;> simp [h]

theorem weight_eq_of_agreeOff {r n : ℕ} {p : Placement r n} {y x : Bits n}
    (hoff : AgreeOff p y x) (hlocal : weight (restrict p y) = weight (restrict p x)) :
    weight y = weight x := by
  rw [weight_decomposition p y, weight_decomposition p x, hlocal]
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  by_cases h : w ∈ Set.range p
  · simp [h]
  · simp [h, hoff w h]

theorem PreservesWeight.place {r n : ℕ} {U : QubitMatrix r}
    (hU : PreservesWeight U) (p : Placement r n) : PreservesWeight (place p U) := by
  classical
  intro y x hyx
  by_cases hoff : AgreeOff p y x
  · have hlocal : weight (restrict p y) ≠ weight (restrict p x) :=
      fun h => hyx (weight_eq_of_agreeOff hoff h)
    simp only [GateSemantics.place, if_pos hoff, hU _ _ hlocal]
  · exact place_apply_of_disagree p U hoff

theorem weight_wireAction {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Bits n) :
    weight (wireAction σ x) = weight x := by
  unfold weight
  refine Finset.sum_bij (fun w _ => σ.symm w) ?_ ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_univ _
  · intro w hw v hv h
    exact σ.symm.injective h
  · intro w hw
    exact ⟨σ w, Finset.mem_univ _, σ.symm_apply_apply w⟩
  · intro w hw
    rfl

theorem physicalPermutation_preservesWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    PreservesWeight (physicalPermutation σ) := by
  classical
  intro y x hyx
  have hne : y ≠ wireAction σ x := by
    intro heq
    exact hyx ((congrArg weight heq).trans (weight_wireAction σ x))
  simp [physicalPermutation, permutationMatrix, hne]

def LibraryConservesNumber (G : GateLibrary) : Prop :=
  ∀ g, ConservesNumber (G.matrix g)

theorem library_preservesWeight {G : GateLibrary} (h : LibraryConservesNumber G)
    (g : Fin G.size) : PreservesWeight (G.matrix g) :=
  (conservesNumber_iff_preservesWeight _).mp (h g)

def numberConservingUnitarySubgroup (n : ℕ) : Subgroup (AmbientGroup n) where
  carrier := {u | IsUnitary (u : QubitMatrix n) ∧ PreservesWeight (u : QubitMatrix n)}
  one_mem' := ⟨isUnitary_one, PreservesWeight.one n⟩
  mul_mem' := by
    intro u v hu hv
    exact ⟨hu.1.mul hv.1, hu.2.mul hv.2⟩
  inv_mem' := by
    intro u hu
    refine ⟨(unitarySubgroup n).inv_mem hu.1, ?_⟩
    change PreservesWeight ((u⁻¹ : AmbientGroup n) : QubitMatrix n)
    rw [matrixUnit_inv_eq_conjTranspose u hu.1]
    exact hu.2.conjTranspose

theorem widthGroup_le_numberConservingUnitarySubgroup {G : GateLibrary}
    (h : LibraryConservesNumber G) (n : ℕ) :
    widthGroup G n ≤ numberConservingUnitarySubgroup n := by
  apply (Subgroup.closure_le _).mpr
  intro u hu
  rcases hu with ⟨a, rfl⟩ | ⟨σ, rfl⟩
  · exact ⟨a.isUnitary, (library_preservesWeight h a.gate).place a.placement⟩
  · exact ⟨physicalPermutation_isUnitary σ, physicalPermutation_preservesWeight σ⟩

theorem widthGroup_preservesWeight {G : GateLibrary} (h : LibraryConservesNumber G)
    {n : ℕ} {u : AmbientGroup n} (hu : u ∈ widthGroup G n) :
    PreservesWeight (u : QubitMatrix n) :=
  (widthGroup_le_numberConservingUnitarySubgroup h n hu).2

/-! ## The unique weight-zero basis state gives a native unit phase -/

def vacuumVector (n : ℕ) : State n := fun x => if x = vacuum n then 1 else 0

theorem applyMatrix_vacuumVector {n : ℕ} (U : QubitMatrix n) (y : Bits n) :
    applyMatrix U (vacuumVector n) y = U y (vacuum n) := by
  classical
  simp [applyMatrix, vacuumVector, mul_ite]

def vacuumEigenvalue {n : ℕ} (U : QubitMatrix n) : ℂ := U (vacuum n) (vacuum n)

theorem vacuum_column {n : ℕ} {U : QubitMatrix n} (hU : PreservesWeight U)
    (y : Bits n) :
    U y (vacuum n) = if y = vacuum n then vacuumEigenvalue U else 0 := by
  classical
  by_cases hy : y = vacuum n
  · subst y
    simp [vacuumEigenvalue]
  · have hw : weight y ≠ weight (vacuum n) := by
      rw [weight_vacuum]
      exact fun hw => hy ((weight_eq_zero_iff y).mp hw)
    simp [hy, hU y (vacuum n) hw]

theorem vacuum_eigenvector {n : ℕ} {U : QubitMatrix n} (hU : PreservesWeight U) :
    applyMatrix U (vacuumVector n) = vacuumEigenvalue U • vacuumVector n := by
  classical
  funext y
  rw [applyMatrix_vacuumVector, vacuum_column hU]
  by_cases hy : y = vacuum n <;> simp [vacuumVector, hy]

theorem vacuum_eigenvalue_unique {n : ℕ} {U : QubitMatrix n} {z : ℂ}
    (h : applyMatrix U (vacuumVector n) = z • vacuumVector n) :
    z = vacuumEigenvalue U := by
  have he := congrFun h (vacuum n)
  simpa [applyMatrix_vacuumVector, vacuumVector, vacuumEigenvalue] using he.symm

theorem vacuumEigenvalue_norm {n : ℕ} {U : QubitMatrix n}
    (hunitary : IsUnitary U) (hU : PreservesWeight U) :
    ‖vacuumEigenvalue U‖ = 1 := by
  classical
  have hsq : ‖vacuumEigenvalue U‖ ^ 2 = 1 := by
    calc
      _ = ∑ y : Bits n, ‖U y (vacuum n)‖ ^ 2 := by
        symm
        apply Finset.sum_eq_single (vacuum n)
        · intro y hy hne
          rw [vacuum_column hU y, if_neg hne]
          simp
        · simp
      _ = 1 := hunitary.sum_norm_sq (vacuum n)
  nlinarith [norm_nonneg (vacuumEigenvalue U)]

def vacuumScalar (G : GateLibrary) (g : Fin G.size) : ℂ :=
  vacuumEigenvalue (G.matrix g)

theorem vacuumScalar_algebraic (G : GateLibrary) (g : Fin G.size) :
    IsAlgebraic ℚ (vacuumScalar G g) := G.algebraic g _ _

theorem vacuumScalar_norm {G : GateLibrary} (h : LibraryConservesNumber G)
    (g : Fin G.size) : ‖vacuumScalar G g‖ = 1 :=
  vacuumEigenvalue_norm (G.unitary g) (library_preservesWeight h g)

theorem vacuumScalar_ne_zero {G : GateLibrary} (h : LibraryConservesNumber G)
    (g : Fin G.size) : vacuumScalar G g ≠ 0 :=
  NativePhaseReflection.phase_ne_zero (vacuumScalar_norm h g)

/-- No choice of roots is needed: divide by the actual vacuum entry once. -/
def vacuumNormalizedLibrary (G : GateLibrary) (h : LibraryConservesNumber G) :
    GateLibrary where
  size := G.size
  arity := G.arity
  matrix g := (vacuumScalar G g)⁻¹ • G.matrix g
  unitary g := NativeDeterminantNormalization.unitary_smul_of_norm_one
    (G.unitary g) (NativePhaseReflection.phase_inv_norm (vacuumScalar_norm h g))
  algebraic g y x := (vacuumScalar_algebraic G g).inv.mul (G.algebraic g y x)

@[simp] theorem vacuumNormalizedLibrary_size (G : GateLibrary)
    (h : LibraryConservesNumber G) : (vacuumNormalizedLibrary G h).size = G.size := rfl

@[simp] theorem vacuumNormalizedLibrary_arity (G : GateLibrary)
    (h : LibraryConservesNumber G) (g : Fin G.size) :
    (vacuumNormalizedLibrary G h).arity g = G.arity g := rfl

@[simp] theorem vacuumNormalizedLibrary_matrix (G : GateLibrary)
    (h : LibraryConservesNumber G) (g : Fin G.size) :
    (vacuumNormalizedLibrary G h).matrix g = (vacuumScalar G g)⁻¹ • G.matrix g := rfl

theorem vacuumNormalizedLibrary_conservesNumber {G : GateLibrary}
    (h : LibraryConservesNumber G) : LibraryConservesNumber (vacuumNormalizedLibrary G h) := by
  intro g
  apply (conservesNumber_iff_preservesWeight _).mpr
  exact (library_preservesWeight h g).smul _

/-! ## Fixing the full vacuum survives every actual group operation -/

def FixesVacuum {n : ℕ} (U : QubitMatrix n) : Prop :=
  applyMatrix U (vacuumVector n) = vacuumVector n

theorem fixesVacuum_iff_column {n : ℕ} (U : QubitMatrix n) :
    FixesVacuum U ↔ ∀ y, U y (vacuum n) = if y = vacuum n then 1 else 0 := by
  constructor
  · intro h y
    have hy := congrFun h y
    simpa only [applyMatrix_vacuumVector, vacuumVector] using hy
  · intro h
    funext y
    exact (applyMatrix_vacuumVector U y).trans (h y)

theorem vacuumNormalizedLibrary_fixesVacuum {G : GateLibrary}
    (h : LibraryConservesNumber G) (g : Fin G.size) :
    FixesVacuum ((vacuumNormalizedLibrary G h).matrix g) := by
  unfold FixesVacuum
  change applyMatrix ((vacuumScalar G g)⁻¹ • G.matrix g) (vacuumVector (G.arity g)) =
    vacuumVector (G.arity g)
  rw [NativePhaseReflection.applyMatrix_smul_matrix,
    vacuum_eigenvector (library_preservesWeight h g), smul_smul]
  change ((vacuumScalar G g)⁻¹ * vacuumScalar G g) • vacuumVector (G.arity g) = _
  rw [inv_mul_cancel₀ (vacuumScalar_ne_zero h g), one_smul]

@[simp] theorem restrict_vacuum {r n : ℕ} (p : Placement r n) :
    restrict p (vacuum n) = vacuum r := rfl

theorem FixesVacuum.place {r n : ℕ} {U : QubitMatrix r}
    (hU : FixesVacuum U) (p : Placement r n) : FixesVacuum (place p U) := by
  classical
  apply (fixesVacuum_iff_column _).mpr
  intro y
  have hcol := (fixesVacuum_iff_column U).mp hU (restrict p y)
  by_cases hoff : AgreeOff p y (vacuum n)
  · have heq : restrict p y = vacuum r ↔ y = vacuum n := by
      constructor
      · intro hlocal
        apply eq_of_restrict_eq_of_agreeOff (p := p) _ hoff
        simpa only [restrict_vacuum] using hlocal
      · rintro rfl
        rfl
    simp only [GateSemantics.place, if_pos hoff, restrict_vacuum, hcol, heq]
  · have hy : y ≠ vacuum n := by
      rintro rfl
      exact hoff (agreeOff_refl p _)
    simp [GateSemantics.place, hoff, hy]

@[simp] theorem wireAction_vacuum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    wireAction σ (vacuum n) = vacuum n := rfl

theorem physicalPermutation_fixesVacuum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    FixesVacuum (physicalPermutation σ) := by
  classical
  apply (fixesVacuum_iff_column _).mpr
  intro y
  simp [physicalPermutation, permutationMatrix]

def vacuumStabilizer (n : ℕ) : Subgroup (AmbientGroup n) where
  carrier := {u | FixesVacuum (u : QubitMatrix n)}
  one_mem' := applyMatrix_one _
  mul_mem' := by
    intro u v hu hv
    change applyMatrix ((u : QubitMatrix n) * (v : QubitMatrix n)) _ = _
    rw [applyMatrix_mul, hv, hu]
  inv_mem' := by
    intro u hu
    have hh := congrArg (applyMatrix ((u⁻¹ : AmbientGroup n) : QubitMatrix n)) hu
    rw [← applyMatrix_mul] at hh
    change applyMatrix (u.inv * u.val) (vacuumVector n) = _ at hh
    rw [u.inv_val, applyMatrix_one] at hh
    exact hh.symm

theorem normalized_widthGroup_le_vacuumStabilizer {G : GateLibrary}
    (h : LibraryConservesNumber G) (n : ℕ) :
    widthGroup (vacuumNormalizedLibrary G h) n ≤ vacuumStabilizer n := by
  apply (Subgroup.closure_le _).mpr
  intro u hu
  rcases hu with ⟨a, rfl⟩ | ⟨σ, rfl⟩
  · exact (vacuumNormalizedLibrary_fixesVacuum h a.gate).place a.placement
  · exact physicalPermutation_fixesVacuum σ

theorem normalized_widthGroup_fixesVacuum {G : GateLibrary}
    (h : LibraryConservesNumber G) {n : ℕ} {u : AmbientGroup n}
    (hu : u ∈ widthGroup (vacuumNormalizedLibrary G h) n) :
    FixesVacuum (u : QubitMatrix n) :=
  normalized_widthGroup_le_vacuumStabilizer h n hu

/-- A scalar fixing the nonzero full vacuum must be one, even at width 0. -/
theorem scalar_eq_one_of_fixesVacuum {n : ℕ} {U : QubitMatrix n} {z : ℂ}
    (hU : FixesVacuum U) (hz : U = z • (1 : QubitMatrix n)) : z = 1 := by
  have hv := (fixesVacuum_iff_column U).mp hU (vacuum n)
  simpa [hz] using hv

theorem normalized_widthGroup_scalar_eq_one {G : GateLibrary}
    (h : LibraryConservesNumber G) {n : ℕ} {u : AmbientGroup n}
    (hu : u ∈ widthGroup (vacuumNormalizedLibrary G h) n)
    (hscalar : u ∈ scalarSubgroup n) : u = 1 := by
  obtain ⟨z, hz⟩ := (mem_scalarSubgroup_iff u).mp hscalar
  have hz1 := scalar_eq_one_of_fixesVacuum (normalized_widthGroup_fixesVacuum h hu) hz
  apply Units.ext
  change (u : QubitMatrix n) = 1
  simpa only [hz1, one_smul] using hz

theorem normalized_widthScalarKernel_eq_bot {G : GateLibrary}
    (h : LibraryConservesNumber G) (n : ℕ) :
    widthScalarKernel (vacuumNormalizedLibrary G h) n = ⊥ := by
  apply le_antisymm _ bot_le
  intro u hu
  change u = 1
  apply Subtype.ext
  exact normalized_widthGroup_scalar_eq_one h u.property hu

/-- Width zero is not dropped: its single computational basis vector is
the vacuum, so the normalized width group is already trivial. -/
theorem normalized_widthGroup_zero_eq_bot {G : GateLibrary}
    (h : LibraryConservesNumber G) : widthGroup (vacuumNormalizedLibrary G h) 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro u hu
  change u = 1
  apply Units.ext
  ext y x
  have hy : y = vacuum 0 := Subsingleton.elim _ _
  have hx : x = vacuum 0 := Subsingleton.elim _ _
  subst y
  subst x
  have he := (fixesVacuum_iff_column _).mp (normalized_widthGroup_fixesVacuum h hu) (vacuum 0)
  simpa using he

/-! ## The original and vacuum-normalized projective towers coincide -/

def normalizeApplication {G : GateLibrary} (h : LibraryConservesNumber G) {n : ℕ}
    (a : GateApplication G n) : GateApplication (vacuumNormalizedLibrary G h) n where
  gate := a.gate
  placement := a.placement

def denormalizeApplication {G : GateLibrary} (h : LibraryConservesNumber G) {n : ℕ}
    (a : GateApplication (vacuumNormalizedLibrary G h) n) : GateApplication G n where
  gate := a.gate
  placement := a.placement

theorem nativeGateUnit_normalizeApplication {G : GateLibrary}
    (h : LibraryConservesNumber G) {n : ℕ} (a : GateApplication G n) :
    nativeGateUnit (normalizeApplication h a) =
      scalarUnit n (Units.mk0 (vacuumScalar G a.gate)⁻¹
        (inv_ne_zero (vacuumScalar_ne_zero h a.gate))) * nativeGateUnit a := by
  apply Units.ext
  change place a.placement ((vacuumScalar G a.gate)⁻¹ • G.matrix a.gate) =
    ((vacuumScalar G a.gate)⁻¹ • (1 : QubitMatrix n)) * a.matrix
  rw [NativeDeterminantNormalization.place_smul, smul_mul_assoc, one_mul]
  rfl

@[simp] theorem projectivize_nativeGateUnit_normalizeApplication {G : GateLibrary}
    (h : LibraryConservesNumber G) {n : ℕ} (a : GateApplication G n) :
    projectivize n (nativeGateUnit (normalizeApplication h a)) =
      projectivize n (nativeGateUnit a) := by
  rw [nativeGateUnit_normalizeApplication, projectivize_scalar_mul]

theorem normalized_nativeGenerator_projective_images_eq {G : GateLibrary}
    (h : LibraryConservesNumber G) (n : ℕ) :
    projectivize n '' nativeGenerators (vacuumNormalizedLibrary G h) n =
      projectivize n '' nativeGenerators G n := by
  ext u
  constructor
  · rintro ⟨v, ⟨a, rfl⟩, hv⟩
    refine ⟨nativeGateUnit (denormalizeApplication h a),
      ⟨denormalizeApplication h a, rfl⟩, ?_⟩
    have ha := projectivize_nativeGateUnit_normalizeApplication h (denormalizeApplication h a)
    exact ha.symm.trans hv
  · rintro ⟨v, ⟨a, rfl⟩, hv⟩
    exact ⟨nativeGateUnit (normalizeApplication h a), ⟨normalizeApplication h a, rfl⟩,
      (projectivize_nativeGateUnit_normalizeApplication h a).trans hv⟩

theorem projectiveWidthGroup_vacuumNormalizedLibrary {G : GateLibrary}
    (h : LibraryConservesNumber G) (n : ℕ) :
    projectiveWidthGroup (vacuumNormalizedLibrary G h) n = projectiveWidthGroup G n := by
  simp only [projectiveWidthGroup, widthGroup, MonoidHom.map_closure]
  congr 1
  simp only [widthGenerators, Set.image_union, normalized_nativeGenerator_projective_images_eq]

/-- The restriction of projectivization into its actual image. -/
def normalizedProjectiveHom {G : GateLibrary} (h : LibraryConservesNumber G) (n : ℕ) :
    widthGroup (vacuumNormalizedLibrary G h) n →*
      projectiveWidthGroup (vacuumNormalizedLibrary G h) n where
  toFun u := ⟨projectivize n u.1, projectivize_mem_widthGroup u.property⟩
  map_one' := by apply Subtype.ext; exact map_one (projectivize n)
  map_mul' u v := by apply Subtype.ext; exact map_mul (projectivize n) u.1 v.1

theorem normalizedProjectiveHom_injective {G : GateLibrary}
    (h : LibraryConservesNumber G) (n : ℕ) :
    Function.Injective (normalizedProjectiveHom h n) := by
  intro u v huv
  have hq : projectivize n (u : AmbientGroup n) = projectivize n (v : AmbientGroup n) :=
    congrArg Subtype.val huv
  have he : projectivize n ((u : AmbientGroup n)⁻¹ * (v : AmbientGroup n)) = 1 := by
    rw [map_mul, map_inv, hq, inv_mul_cancel]
  have hscalar : (u : AmbientGroup n)⁻¹ * (v : AmbientGroup n) ∈ scalarSubgroup n :=
    (mem_scalarSubgroup_iff _).mpr ((projectivize_eq_one_iff _).mp he)
  have hid := normalized_widthGroup_scalar_eq_one h
    ((widthGroup (vacuumNormalizedLibrary G h) n).mul_mem
      ((widthGroup (vacuumNormalizedLibrary G h) n).inv_mem u.property) v.property) hscalar
  apply Subtype.ext
  exact inv_mul_eq_one.mp hid

/-- This is the first paragraph's ordinary finiteness conclusion, derived
from the source hypotheses on the original library. -/
theorem vacuumNormalized_widthGroup_finite {G : GateLibrary}
    (h : LibraryConservesNumber G) (n : ℕ)
    (hfinite : Finite (projectiveWidthGroup G n)) :
    Finite (widthGroup (vacuumNormalizedLibrary G h) n) := by
  letI : Finite (projectiveWidthGroup (vacuumNormalizedLibrary G h) n) := by
    rw [projectiveWidthGroup_vacuumNormalizedLibrary]
    exact hfinite
  exact Finite.of_injective (normalizedProjectiveHom h n)
    (normalizedProjectiveHom_injective h n)

theorem vacuumNormalized_allWidths_finite {G : GateLibrary}
    (h : LibraryConservesNumber G) (hfinite : AllWidthsProjectivelyFinite G) :
    ∀ n, Finite (widthGroup (vacuumNormalizedLibrary G h) n) :=
  fun n => vacuumNormalized_widthGroup_finite h n (hfinite n)

/-! ## Actual restrictions to weight sectors, used only as representations -/

abbrev WeightSector (n s : ℕ) := {x : Bits n // weight x = s}

/-- Literal matrix entries on the invariant subset of basis vectors. -/
def sectorRestriction {n : ℕ} (s : ℕ) (U : QubitMatrix n) :
    Matrix (WeightSector n s) (WeightSector n s) ℂ := fun y x => U y.1 x.1

@[simp] theorem sectorRestriction_apply {n s : ℕ} (U : QubitMatrix n)
    (y x : WeightSector n s) : sectorRestriction s U y x = U y.1 x.1 := rfl

@[simp] theorem sectorRestriction_one (n s : ℕ) :
    sectorRestriction s (1 : QubitMatrix n) = 1 := by
  classical
  ext y x
  simp [sectorRestriction, Matrix.one_apply, Subtype.val_inj]

/-- Restriction is multiplicative because all summands outside the sector
vanish. No invariant-subspace or representation law is supplied as a premise. -/
theorem sectorRestriction_mul {n s : ℕ} {U V : QubitMatrix n}
    (hU : PreservesWeight U) :
    sectorRestriction s (U * V) = sectorRestriction s U * sectorRestriction s V := by
  classical
  ext y x
  change (∑ z : Bits n, U y.1 z * V z x.1) =
    ∑ z : WeightSector n s, U y.1 z.1 * V z.1 x.1
  calc
    (∑ z : Bits n, U y.1 z * V z x.1) =
        ∑ z ∈ Finset.univ.filter (fun z : Bits n => weight z = s),
          U y.1 z * V z x.1 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hw : weight z = s
      · simp [hw]
      · have hyz : weight y.1 ≠ weight z := by
          rw [y.property]
          exact Ne.symm hw
        simp [hw, hU y.1 z hyz]
    _ = ∑ z : WeightSector n s, U y.1 z.1 * V z.1 x.1 := by
      refine Finset.sum_bij
        (fun z hz => (⟨z, (Finset.mem_filter.mp hz).2⟩ : WeightSector n s)) ?_ ?_ ?_ ?_
      · intro z hz
        exact Finset.mem_univ _
      · intro z hz w hw heq
        exact congrArg Subtype.val heq
      · intro z hz
        exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.property⟩, rfl⟩
      · intro z hz
        rfl

@[simp] theorem sectorRestriction_conjTranspose {n : ℕ} (s : ℕ)
    (U : QubitMatrix n) :
    sectorRestriction s U.conjTranspose = (sectorRestriction s U).conjTranspose := rfl

theorem sectorRestriction_isUnitary {n s : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) (hweight : PreservesWeight U) :
    IsUnitary (sectorRestriction s U) := by
  constructor
  · rw [← sectorRestriction_conjTranspose,
      ← sectorRestriction_mul hweight.conjTranspose, hU.1, sectorRestriction_one]
  · rw [← sectorRestriction_conjTranspose,
      ← sectorRestriction_mul hweight, hU.2, sectorRestriction_one]

/-- A literal representation of the actual ordinary width group. The target
may have dimension zero when s > n, which is harmless for matrix units. -/
def sectorMatrixUnit {G : GateLibrary} (h : LibraryConservesNumber G)
    (n s : ℕ) (u : widthGroup G n) :
    (Matrix (WeightSector n s) (WeightSector n s) ℂ)ˣ where
  val := sectorRestriction s ((u : AmbientGroup n) : QubitMatrix n)
  inv := sectorRestriction s (((u : AmbientGroup n)⁻¹ : AmbientGroup n) : QubitMatrix n)
  val_inv := by
    rw [← sectorRestriction_mul (widthGroup_preservesWeight h u.property)]
    change sectorRestriction s ((u : AmbientGroup n).val * (u : AmbientGroup n).inv) = 1
    rw [(u : AmbientGroup n).val_inv, sectorRestriction_one]
  inv_val := by
    rw [← sectorRestriction_mul
      (widthGroup_preservesWeight h ((widthGroup G n).inv_mem u.property))]
    change sectorRestriction s ((u : AmbientGroup n).inv * (u : AmbientGroup n).val) = 1
    rw [(u : AmbientGroup n).inv_val, sectorRestriction_one]

def sectorRepresentation {G : GateLibrary} (h : LibraryConservesNumber G) (n s : ℕ) :
    widthGroup G n →* (Matrix (WeightSector n s) (WeightSector n s) ℂ)ˣ where
  toFun := sectorMatrixUnit h n s
  map_one' := by
    apply Units.ext
    exact sectorRestriction_one n s
  map_mul' u v := by
    apply Units.ext
    exact sectorRestriction_mul (widthGroup_preservesWeight h u.property)

/-- Finite order in the actual ordinary group descends to each weight sector. -/
theorem sectorRepresentation_pow {G : GateLibrary} (h : LibraryConservesNumber G)
    (n s : ℕ) (u : widthGroup G n) (m : ℕ) (hm : u ^ m = 1) :
    sectorRestriction s ((u : AmbientGroup n) : QubitMatrix n) ^ m = 1 := by
  have hp := congrArg (sectorRepresentation h n s) hm
  rw [map_pow, map_one] at hp
  simpa [sectorRepresentation, sectorMatrixUnit] using
    congrArg (fun v : (Matrix (WeightSector n s) (WeightSector n s) ℂ)ˣ => v.val) hp

/-- The positive finite-order exponent is obtained from the finite ordinary
width group, rather than assumed for the sector restriction. -/
theorem normalized_sectorRestriction_exists_pos_pow_eq_one {G : GateLibrary}
    (h : LibraryConservesNumber G) (n s : ℕ)
    (hfinite : Finite (projectiveWidthGroup G n))
    (u : AmbientGroup n) (hu : u ∈ widthGroup (vacuumNormalizedLibrary G h) n) :
    ∃ m : ℕ, 0 < m ∧ sectorRestriction s (u : QubitMatrix n) ^ m = 1 := by
  letI : Finite (widthGroup (vacuumNormalizedLibrary G h) n) :=
    vacuumNormalized_widthGroup_finite h n hfinite
  letI : Fintype (widthGroup (vacuumNormalizedLibrary G h) n) := Fintype.ofFinite _
  let u' : widthGroup (vacuumNormalizedLibrary G h) n := ⟨u, hu⟩
  exact ⟨Fintype.card (widthGroup (vacuumNormalizedLibrary G h) n), Fintype.card_pos,
    sectorRepresentation_pow (vacuumNormalizedLibrary_conservesNumber h) n s u' _
      (pow_card_eq_one (x := u'))⟩

/-! ## The normalized entries still generate one fixed number field -/

/-- This field has no width parameter; finite dimensionality and every
width-group entry membership are inherited from the proved field construction. -/
def normalizedCoefficientField (G : GateLibrary) (h : LibraryConservesNumber G) :
    IntermediateField ℚ ℂ := FixedNumberField.coefficientField (vacuumNormalizedLibrary G h)

instance normalizedCoefficientField_finiteDimensional (G : GateLibrary)
    (h : LibraryConservesNumber G) : FiniteDimensional ℚ (normalizedCoefficientField G h) :=
  FixedNumberField.finiteDimensional_coefficientField _

theorem normalized_widthGroup_hasEntries {G : GateLibrary}
    (h : LibraryConservesNumber G) {n : ℕ} {u : AmbientGroup n}
    (hu : u ∈ widthGroup (vacuumNormalizedLibrary G h) n) :
    FixedNumberField.HasEntries (normalizedCoefficientField G h) (u : QubitMatrix n) :=
  FixedNumberField.widthGroup_hasEntries hu

/-! ## The same sector representation over the fixed coefficient field -/

abbrev SectorFieldMatrix (F : IntermediateField ℚ ℂ) (n s : ℕ) :=
  Matrix (WeightSector n s) (WeightSector n s) F

def extendSectorMatrix (F : IntermediateField ℚ ℂ) (n s : ℕ) :
    SectorFieldMatrix F n s →+* Matrix (WeightSector n s) (WeightSector n s) ℂ :=
  (algebraMap F ℂ).mapMatrix

theorem extendSectorMatrix_injective (F : IntermediateField ℚ ℂ) (n s : ℕ) :
    Function.Injective (extendSectorMatrix F n s) := by
  intro A B h
  funext y x
  exact Subtype.ext (congrFun (congrFun h y) x)

/-- Entries are inherited from the original width matrix over F, not chosen
anew by the sector or by an embedding of F into the complex numbers. -/
def sectorFieldMatrix (G : GateLibrary) (n s : ℕ) (u : widthGroup G n) :
    SectorFieldMatrix (FixedNumberField.coefficientField G) n s :=
  fun y x => FixedNumberField.widthMatrix G n u y.1 x.1

@[simp] theorem extendSectorMatrix_sectorFieldMatrix (G : GateLibrary) (n s : ℕ)
    (u : widthGroup G n) :
    extendSectorMatrix (FixedNumberField.coefficientField G) n s
      (sectorFieldMatrix G n s u) =
        sectorRestriction s ((u : AmbientGroup n) : QubitMatrix n) := rfl

def sectorFieldMatrixUnit {G : GateLibrary} (h : LibraryConservesNumber G)
    (n s : ℕ) (u : widthGroup G n) :
    (SectorFieldMatrix (FixedNumberField.coefficientField G) n s)ˣ where
  val := sectorFieldMatrix G n s u
  inv := sectorFieldMatrix G n s u⁻¹
  val_inv := by
    apply extendSectorMatrix_injective (FixedNumberField.coefficientField G) n s
    simp only [map_mul, map_one, extendSectorMatrix_sectorFieldMatrix]
    exact (sectorMatrixUnit h n s u).val_inv
  inv_val := by
    apply extendSectorMatrix_injective (FixedNumberField.coefficientField G) n s
    simp only [map_mul, map_one, extendSectorMatrix_sectorFieldMatrix]
    exact (sectorMatrixUnit h n s u).inv_val

/-- A genuine finite-dimensional representation over the single number
field, suitable for coefficientwise embeddings in the later Galois argument. -/
def sectorFieldRepresentation {G : GateLibrary} (h : LibraryConservesNumber G)
    (n s : ℕ) :
    widthGroup G n →* (SectorFieldMatrix (FixedNumberField.coefficientField G) n s)ˣ where
  toFun := sectorFieldMatrixUnit h n s
  map_one' := by
    apply Units.ext
    apply extendSectorMatrix_injective (FixedNumberField.coefficientField G) n s
    change extendSectorMatrix (FixedNumberField.coefficientField G) n s
      (sectorFieldMatrix G n s 1) = extendSectorMatrix _ n s 1
    rw [extendSectorMatrix_sectorFieldMatrix, map_one]
    exact sectorRestriction_one n s
  map_mul' u v := by
    apply Units.ext
    apply extendSectorMatrix_injective (FixedNumberField.coefficientField G) n s
    change extendSectorMatrix (FixedNumberField.coefficientField G) n s
      (sectorFieldMatrix G n s (u * v)) =
      extendSectorMatrix _ n s (sectorFieldMatrix G n s u * sectorFieldMatrix G n s v)
    rw [map_mul]
    simp only [extendSectorMatrix_sectorFieldMatrix]
    exact sectorRestriction_mul (widthGroup_preservesWeight h u.property)

/-- Extension returns the actual complex sector matrix, not just its
projective class. The sector representation need not be faithful. -/
@[simp] theorem extend_sectorFieldRepresentation {G : GateLibrary}
    (h : LibraryConservesNumber G) (n s : ℕ) (u : widthGroup G n) :
    Units.map (extendSectorMatrix (FixedNumberField.coefficientField G) n s).toMonoidHom
      (sectorFieldRepresentation h n s u) = sectorRepresentation h n s u := by
  apply Units.ext
  rfl

/-- In a finite normalized tower the sector image over F is finite too.
This uses the actual finite ordinary group already proved above. -/
theorem normalized_sectorFieldRepresentation_range_finite {G : GateLibrary}
    (h : LibraryConservesNumber G) (n s : ℕ)
    (hfinite : Finite (projectiveWidthGroup G n)) :
    Finite (sectorFieldRepresentation (vacuumNormalizedLibrary_conservesNumber h) n s).range := by
  letI : Finite (widthGroup (vacuumNormalizedLibrary G h) n) :=
    vacuumNormalized_widthGroup_finite h n hfinite
  let f := sectorFieldRepresentation (vacuumNormalizedLibrary_conservesNumber h) n s
  let q : widthGroup (vacuumNormalizedLibrary G h) n → f.range :=
    fun u => ⟨f u, ⟨u, rfl⟩⟩
  apply Finite.of_surjective q
  rintro ⟨v, u, rfl⟩
  exact ⟨u, rfl⟩

/-- At arity zero there is a single basis string, and normalization is the
literal identity; no positive-arity premise has slipped into the construction. -/
theorem vacuumNormalized_arity_zero {G : GateLibrary} (h : LibraryConservesNumber G)
    (g : Fin G.size) (hr : G.arity g = 0) :
    (vacuumNormalizedLibrary G h).matrix g = 1 := by
  classical
  ext y x
  have hy : y = vacuum (G.arity g) := by
    funext i
    have hi := i.isLt
    change i.val < G.arity g at hi
    omega
  have hx : x = vacuum (G.arity g) := by
    funext i
    have hi := i.isLt
    change i.val < G.arity g at hi
    omega
  subst y
  subst x
  change (vacuumScalar G g)⁻¹ * vacuumScalar G g = _
  simp [inv_mul_cancel₀ (vacuumScalar_ne_zero h g), Matrix.one_apply]

/-- Empty libraries require neither a distinguished gate nor a vacuum
phase choice. Their conservation hypothesis is genuinely vacuous. -/
theorem libraryConservesNumber_of_size_zero (G : GateLibrary) (hsize : G.size = 0) :
    LibraryConservesNumber G := by
  intro g
  have hg := g.isLt
  omega

theorem normalizedCoefficientField_eq_bot_of_size_zero {G : GateLibrary}
    (h : LibraryConservesNumber G) (hsize : G.size = 0) :
    normalizedCoefficientField G h = ⊥ :=
  FixedNumberField.coefficientField_eq_bot_of_size_eq_zero _ hsize

/-- Phase removal does not change support or any single-frame monomial
conclusion eventually obtained from the later argument. -/
theorem normalized_isMonomialUnitary_iff {G : GateLibrary}
    (h : LibraryConservesNumber G) (g : Fin G.size) :
    IsMonomialUnitary ((vacuumNormalizedLibrary G h).matrix g) ↔
      IsMonomialUnitary (G.matrix g) :=
  NativePhaseReflection.isMonomialUnitary_smul_iff
    (NativePhaseReflection.phase_inv_norm (vacuumScalar_norm h g))

end

end AdditiveDichotomyRebuild.NumberConservingTower
