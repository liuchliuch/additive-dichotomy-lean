import AdditiveDichotomyRebuild.ProjectiveTower

/-!
# One number field for all widths

The entries of a finite algebraic gate library and their complex
conjugates generate a number field over ℚ. This field is independent
of the width and contains the entries of all ordered placements, wire
permutations, and their products and inverses.

The representation of each width group over the field is faithful.
Extending coefficients to ℂ recovers each original matrix. The field
construction is independent of determinant normalization and of the
criterion for finiteness of the width group.
-/

namespace AdditiveDichotomyRebuild.FixedNumberField

open GateSemantics ProjectiveTower
open scoped BigOperators

noncomputable section

/-! ## The finite generating set and its actual field -/

/-- Every entry of every native gate, including zero-arity gates, has one
index. The sigma type is empty precisely when the library is empty. -/
abbrev NativeEntryIndex (G : GateLibrary) :=
  Σ g : Fin G.size, Bits (G.arity g) × Bits (G.arity g)

def nativeEntry (G : GateLibrary) (a : NativeEntryIndex G) : ℂ :=
  G.matrix a.1 a.2.1 a.2.2

/-- Conjugation regarded as a rational algebra homomorphism. -/
def complexConjQ : ℂ →ₐ[ℚ] ℂ where
  toRingHom := starRingEnd ℂ
  commutes' q := by simp

@[simp] theorem complexConjQ_apply (z : ℂ) : complexConjQ z = star z := rfl

/-- This set depends only on the fixed native library. Conjugates are
included explicitly so that unitary inverses remain over the same field. -/
def fieldGenerators (G : GateLibrary) : Set ℂ :=
  Set.range (nativeEntry G) ∪ Set.range (fun a => star (nativeEntry G a))

theorem fieldGenerators_finite (G : GateLibrary) : (fieldGenerators G).Finite :=
  (Set.finite_range (nativeEntry G)).union
    (Set.finite_range (fun a => star (nativeEntry G a)))

theorem fieldGenerators_integral (G : GateLibrary) :
    ∀ z ∈ fieldGenerators G, IsIntegral ℚ z := by
  intro z hz
  rcases hz with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact (G.algebraic a.1 a.2.1 a.2.2).isIntegral
  · exact IsIntegral.map complexConjQ
      (G.algebraic a.1 a.2.1 a.2.2).isIntegral

/-- One concrete intermediate field of `ℂ/ℚ`, independent of the width. -/
def coefficientField (G : GateLibrary) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (fieldGenerators G)

/-- Finitely many algebraic generators give an actual finite extension
of `ℚ`. Algebraicity comes from the library, including for conjugates. -/
instance finiteDimensional_coefficientField (G : GateLibrary) :
    FiniteDimensional ℚ (coefficientField G) := by
  letI : Fintype (fieldGenerators G) := (fieldGenerators_finite G).fintype
  exact IntermediateField.finiteDimensional_adjoin (fieldGenerators_integral G)

theorem nativeEntry_mem (G : GateLibrary) (a : NativeEntryIndex G) :
    nativeEntry G a ∈ coefficientField G :=
  IntermediateField.subset_adjoin ℚ (fieldGenerators G) (Or.inl ⟨a, rfl⟩)

theorem star_nativeEntry_mem (G : GateLibrary) (a : NativeEntryIndex G) :
    star (nativeEntry G a) ∈ coefficientField G :=
  IntermediateField.subset_adjoin ℚ (fieldGenerators G) (Or.inr ⟨a, rfl⟩)

/-- The explicit adjoining construction is closed under conjugation.
This proves closure rather than adding it to a field interface. -/
theorem star_mem_coefficientField (G : GateLibrary) {z : ℂ}
    (hz : z ∈ coefficientField G) : star z ∈ coefficientField G := by
  have hle : coefficientField G ≤
      IntermediateField.comap complexConjQ (coefficientField G) := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro w hw
    change star w ∈ coefficientField G
    rcases hw with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact star_nativeEntry_mem G a
    · simpa only [star_star] using nativeEntry_mem G a
  exact hle hz

@[simp] theorem star_mem_coefficientField_iff (G : GateLibrary) (z : ℂ) :
    star z ∈ coefficientField G ↔ z ∈ coefficientField G := by
  constructor
  · intro hz
    simpa only [star_star] using star_mem_coefficientField G hz
  · exact star_mem_coefficientField G

/-- The construction does not silently assume that a native gate exists. -/
theorem fieldGenerators_eq_empty_of_size_eq_zero (G : GateLibrary)
    (hG : G.size = 0) : fieldGenerators G = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  rcases hz with ⟨a, _⟩ | ⟨a, _⟩
  · have ha := a.1.isLt
    omega
  · have ha := a.1.isLt
    omega

theorem coefficientField_eq_bot_of_size_eq_zero (G : GateLibrary)
    (hG : G.size = 0) : coefficientField G = ⊥ := by
  simp [coefficientField, fieldGenerators_eq_empty_of_size_eq_zero G hG]

/-! ## Actual entries of ordered placements and generated matrices -/

def HasEntries (F : IntermediateField ℚ ℂ) {n : ℕ} (U : QubitMatrix n) : Prop :=
  ∀ y x, U y x ∈ F

theorem native_hasEntries (G : GateLibrary) (g : Fin G.size) :
    HasEntries (coefficientField G) (G.matrix g) := by
  intro y x
  exact nativeEntry_mem G ⟨g, y, x⟩

theorem hasEntries_one (F : IntermediateField ℚ ℂ) (n : ℕ) :
    HasEntries F (1 : QubitMatrix n) := by
  classical
  intro y x
  by_cases h : y = x <;> simp [Matrix.one_apply, h, F.one_mem, F.zero_mem]

theorem HasEntries.mul {F : IntermediateField ℚ ℂ} {n : ℕ}
    {U V : QubitMatrix n} (hU : HasEntries F U) (hV : HasEntries F V) :
    HasEntries F (U * V) := by
  intro y x
  rw [Matrix.mul_apply]
  exact F.sum_mem (fun z _ => F.mul_mem (hU y z) (hV z x))

/-- Arbitrary injective placement, preserving the original port order.
Each entry is an old entry or zero, regardless of the register width. -/
theorem HasEntries.place {F : IntermediateField ℚ ℂ} {k n : ℕ}
    {U : QubitMatrix k} (hU : HasEntries F U) (p : Placement k n) :
    HasEntries F (place p U) := by
  classical
  intro y x
  by_cases h : AgreeOff p y x
  · simpa only [GateSemantics.place, if_pos h] using hU (restrict p y) (restrict p x)
  · simpa only [GateSemantics.place, if_neg h] using F.zero_mem

theorem application_hasEntries {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) : HasEntries (coefficientField G) a.matrix :=
  (native_hasEntries G a.gate).place a.placement

theorem permutation_hasEntries (F : IntermediateField ℚ ℂ) {n : ℕ}
    (e : Equiv.Perm (Bits n)) : HasEntries F (permutationMatrix e) := by
  classical
  intro y x
  by_cases h : y = e x <;> simp [permutationMatrix, h, F.one_mem, F.zero_mem]

/-- Physical wire permutations contribute only zero and one. -/
theorem physicalPermutation_hasEntries (F : IntermediateField ℚ ℂ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : HasEntries F (physicalPermutation σ) :=
  permutation_hasEntries F (wireAction σ)

theorem HasEntries.conjTranspose {G : GateLibrary} {n : ℕ}
    {U : QubitMatrix n} (hU : HasEntries (coefficientField G) U) :
    HasEntries (coefficientField G) U.conjTranspose := by
  intro y x
  exact star_mem_coefficientField G (hU x y)

/-- Membership packages actual complex unitarity with actual entry
membership. The inverse proof uses the displayed conjugate transpose. -/
def fieldUnitarySubgroup (G : GateLibrary) (n : ℕ) : Subgroup (AmbientGroup n) where
  carrier := {u | IsUnitary (u : QubitMatrix n) ∧
    HasEntries (coefficientField G) (u : QubitMatrix n)}
  one_mem' := ⟨isUnitary_one, hasEntries_one (coefficientField G) n⟩
  mul_mem' := by
    intro u v hu hv
    exact ⟨hu.1.mul hv.1, hu.2.mul hv.2⟩
  inv_mem' := by
    intro u hu
    refine ⟨(unitarySubgroup n).inv_mem hu.1, ?_⟩
    change HasEntries (coefficientField G) ((u⁻¹ : AmbientGroup n) : QubitMatrix n)
    rw [matrixUnit_inv_eq_conjTranspose u hu.1]
    exact hu.2.conjTranspose

theorem widthGroup_le_fieldUnitarySubgroup (G : GateLibrary) (n : ℕ) :
    widthGroup G n ≤ fieldUnitarySubgroup G n := by
  apply (Subgroup.closure_le _).mpr
  intro u hu
  rcases hu with ⟨a, rfl⟩ | ⟨σ, rfl⟩
  · exact ⟨a.isUnitary, application_hasEntries a⟩
  · exact ⟨physicalPermutation_isUnitary σ,
      physicalPermutation_hasEntries (coefficientField G) σ⟩

/-- Every product and inverse in the actual generated width group is
over the same field. There is no width-dependent scalar normalization. -/
theorem widthGroup_hasEntries {G : GateLibrary} {n : ℕ}
    {u : AmbientGroup n} (hu : u ∈ widthGroup G n) :
    HasEntries (coefficientField G) (u : QubitMatrix n) :=
  (widthGroup_le_fieldUnitarySubgroup G n hu).2

theorem widthGroup_inv_hasEntries {G : GateLibrary} {n : ℕ}
    {u : AmbientGroup n} (hu : u ∈ widthGroup G n) :
    HasEntries (coefficientField G) ((u⁻¹ : AmbientGroup n) : QubitMatrix n) := by
  rw [matrixUnit_inv_eq_conjTranspose u (widthGroup_isUnitary hu)]
  exact (widthGroup_hasEntries hu).conjTranspose

theorem evaluate_hasEntries {G : GateLibrary} {n : ℕ} (c : Circuit G n) :
    HasEntries (coefficientField G) (evaluate c) :=
  widthGroup_hasEntries (circuitUnit_mem_widthGroup c)

/-! ## Faithful matrices over the fixed number field -/

abbrev FieldMatrix (F : IntermediateField ℚ ℂ) (n : ℕ) :=
  Matrix (Bits n) (Bits n) F

abbrev FieldAmbientGroup (F : IntermediateField ℚ ℂ) (n : ℕ) :=
  (FieldMatrix F n)ˣ

/-- Extend actual coefficients along the inclusion `F ↪ ℂ`. -/
def extendMatrix (F : IntermediateField ℚ ℂ) (n : ℕ) :
    FieldMatrix F n →+* QubitMatrix n :=
  (algebraMap F ℂ).mapMatrix

@[simp] theorem extendMatrix_apply (F : IntermediateField ℚ ℂ) (n : ℕ)
    (A : FieldMatrix F n) (y x : Bits n) :
    extendMatrix F n A y x = (A y x : ℂ) := rfl

theorem extendMatrix_injective (F : IntermediateField ℚ ℂ) (n : ℕ) :
    Function.Injective (extendMatrix F n) := by
  intro A B h
  funext y x
  exact Subtype.ext (congrFun (congrFun h y) x)

/-- The entries of a width-group element, with their proved field
membership, are the defining matrix over `F`. -/
def widthMatrix (G : GateLibrary) (n : ℕ) (u : widthGroup G n) :
    FieldMatrix (coefficientField G) n :=
  fun y x => ⟨((u : AmbientGroup n) : QubitMatrix n) y x,
    widthGroup_hasEntries u.property y x⟩

@[simp] theorem extendMatrix_widthMatrix (G : GateLibrary) (n : ℕ)
    (u : widthGroup G n) :
    extendMatrix (coefficientField G) n (widthMatrix G n u) =
      ((u : AmbientGroup n) : QubitMatrix n) := rfl

/-- The inverse is the matrix of the actual inverse group element.
Its entries were proved to be conjugate-transpose entries above. -/
def widthMatrixUnit (G : GateLibrary) (n : ℕ) (u : widthGroup G n) :
    FieldAmbientGroup (coefficientField G) n where
  val := widthMatrix G n u
  inv := widthMatrix G n u⁻¹
  val_inv := by
    apply extendMatrix_injective (coefficientField G) n
    simp only [map_mul, map_one, extendMatrix_widthMatrix]
    exact (u : AmbientGroup n).val_inv
  inv_val := by
    apply extendMatrix_injective (coefficientField G) n
    simp only [map_mul, map_one, extendMatrix_widthMatrix]
    exact (u : AmbientGroup n).inv_val

/-- A genuine representation in `GL_(2^n)(F)`, constructed entry by entry. -/
def widthRepresentation (G : GateLibrary) (n : ℕ) :
    widthGroup G n →* FieldAmbientGroup (coefficientField G) n where
  toFun := widthMatrixUnit G n
  map_one' := by
    apply Units.ext
    change widthMatrix G n 1 = 1
    apply extendMatrix_injective (coefficientField G) n
    simp only [extendMatrix_widthMatrix, map_one]
    rfl
  map_mul' u v := by
    apply Units.ext
    change widthMatrix G n (u * v) = widthMatrix G n u * widthMatrix G n v
    apply extendMatrix_injective (coefficientField G) n
    simp only [map_mul, extendMatrix_widthMatrix]
    rfl

def extendUnitHom (F : IntermediateField ℚ ℂ) (n : ℕ) :
    FieldAmbientGroup F n →* AmbientGroup n :=
  Units.map (extendMatrix F n).toMonoidHom

/-- Coefficient extension recovers the original complex matrix unit,
including its inverse. In particular, this is not merely projective. -/
@[simp] theorem extendUnit_widthRepresentation (G : GateLibrary) (n : ℕ)
    (u : widthGroup G n) :
    extendUnitHom (coefficientField G) n (widthRepresentation G n u) =
      (u : AmbientGroup n) := by
  apply Units.ext
  exact extendMatrix_widthMatrix G n u

theorem widthRepresentation_injective (G : GateLibrary) (n : ℕ) :
    Function.Injective (widthRepresentation G n) := by
  intro u v h
  apply Subtype.ext
  have h' := congrArg (extendUnitHom (coefficientField G) n) h
  simpa only [extendUnit_widthRepresentation] using h'

/-- The actual subgroup over the fixed number field. -/
def fieldWidthGroup (G : GateLibrary) (n : ℕ) :
    Subgroup (FieldAmbientGroup (coefficientField G) n) :=
  (widthRepresentation G n).range

/-- Extending the field subgroup to `ℂ` gives exactly the previously
defined width group, with no additional generators or missing elements. -/
theorem fieldWidthGroup_map_extend (G : GateLibrary) (n : ℕ) :
    (fieldWidthGroup G n).map (extendUnitHom (coefficientField G) n) =
      widthGroup G n := by
  ext u
  constructor
  · rintro ⟨v, ⟨w, rfl⟩, rfl⟩
    simpa only [extendUnit_widthRepresentation] using w.property
  · intro hu
    refine ⟨widthRepresentation G n ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, ?_⟩
    exact extendUnit_widthRepresentation G n ⟨u, hu⟩

theorem fieldWidthGroup_complex_unitary (G : GateLibrary) (n : ℕ)
    (v : fieldWidthGroup G n) :
    IsUnitary ((extendUnitHom (coefficientField G) n v : AmbientGroup n) :
      QubitMatrix n) := by
  obtain ⟨u, hu⟩ := v.property
  rw [← hu, extendUnit_widthRepresentation]
  exact widthGroup_isUnitary u.property

/-- When the ordinary complex width group has been proved finite, its
faithful realization over the fixed number field is finite as well. This
does not assume or assert that projective finiteness alone suffices. -/
theorem fieldWidthGroup_finite (G : GateLibrary) (n : ℕ)
    [Finite (widthGroup G n)] : Finite (fieldWidthGroup G n) := by
  let f : widthGroup G n → fieldWidthGroup G n :=
    fun u => ⟨widthRepresentation G n u, ⟨u, rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨v, u, rfl⟩
  exact ⟨u, rfl⟩

end

end AdditiveDichotomyRebuild.FixedNumberField
