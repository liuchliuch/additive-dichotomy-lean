import AdditiveDichotomyRebuild.GenericPlacementFrame
import AdditiveDichotomyRebuild.FixedNumberField

/-!
# A common algebraic frame for the native tower

Given a unary frame with algebraic entries, `frameLibrary` retains all
native labels and arities. At each width, the tensor power of the frame
commutes with wire permutations and conjugates the two width groups.
Conjugation descends to the quotient by ambient scalars, so projective
finiteness at every width passes to the framed library.
-/

namespace AdditiveDichotomyRebuild.NativeFrameTowerTransport

open GateSemantics TensorFrameReflection ProjectiveTower
open MonomialCircuitEstimator FixedNumberField
open scoped BigOperators

noncomputable section

/-- Algebraicity is a property of the actual four complex frame entries. -/
def AlgebraicFrame (V : UnaryFrame) : Prop :=
  ∀ i j : Bit, IsAlgebraic ℚ (V.matrix i j)

private theorem algebraic_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem algebraic_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem algebraic_star {z : ℂ} (h : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (star z) :=
  IsAlgebraic.algHom complexConjQ h

theorem tensorPower_algebraic {V : UnaryFrame} (hV : AlgebraicFrame V)
    (n : ℕ) (y x : Bits n) : IsAlgebraic ℚ (tensorPower V.matrix n y x) := by
  exact algebraic_prod Finset.univ _ (fun i _ => hV (y i) (x i))

theorem inFrame_algebraic {V : UnaryFrame} (hV : AlgebraicFrame V)
    {n : ℕ} (U : QubitMatrix n) (hU : ∀ y x, IsAlgebraic ℚ (U y x)) :
    ∀ y x, IsAlgebraic ℚ (inFrame V U y x) := by
  intro y x
  unfold inFrame
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply algebraic_sum Finset.univ
  intro z _
  apply IsAlgebraic.mul _ (tensorPower_algebraic hV n z x)
  apply algebraic_sum Finset.univ
  intro w _
  exact (algebraic_star (tensorPower_algebraic hV n w y)).mul (hU w z)

/-- One fixed frame, before all gate and width quantifiers. -/
def frameLibrary (G : GateLibrary) (V : UnaryFrame) (hV : AlgebraicFrame V) :
    GateLibrary where
  size := G.size
  arity := G.arity
  matrix g := inFrame V (G.matrix g)
  unitary g := inFrame_isUnitary V (G.unitary g)
  algebraic g := inFrame_algebraic hV (G.matrix g) (G.algebraic g)

@[simp] theorem frameLibrary_matrix (G : GateLibrary) (V : UnaryFrame)
    (hV : AlgebraicFrame V) (g : Fin G.size) :
    (frameLibrary G V hV).matrix g = inFrame V (G.matrix g) := rfl

/-- Literal frame matrix as an ambient matrix unit. -/
def frameUnit (V : UnaryFrame) (n : ℕ) : AmbientGroup n :=
  toMatrixUnit (tensorPower V.matrix n) (tensorPower_isUnitary V.unitary n)

def frameConjugation (V : UnaryFrame) (n : ℕ) :
    AmbientGroup n →* AmbientGroup n := conjugationHom (frameUnit V n)⁻¹

@[simp] theorem frameConjugation_val (V : UnaryFrame) {n : ℕ}
    (u : AmbientGroup n) :
    (frameConjugation V n u : QubitMatrix n) = inFrame V (u : QubitMatrix n) := by
  change ((frameUnit V n)⁻¹ : AmbientGroup n).val * u.val *
    (((frameUnit V n)⁻¹)⁻¹ : AmbientGroup n).val = _
  rw [inv_inv]
  rfl

/-- Homogeneous frames commute with ACTUAL physical wire permutations. -/
theorem tensorPower_commutes_physicalPermutation (A : UnaryMatrix) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    tensorPower A n * physicalPermutation σ = physicalPermutation σ * tensorPower A n := by
  classical
  ext y x
  rw [physicalPermutation, permutationMatrix_right_apply, permutationMatrix_left_apply]
  change (∏ i : Fin n, A (y i) (x (σ.symm i))) =
    ∏ i : Fin n, A (y (σ i)) (x i)
  simpa only [σ.symm_apply_apply] using
    (Equiv.prod_comp σ (fun i => A (y i) (x (σ.symm i)))).symm

@[simp] theorem inFrame_physicalPermutation (V : UnaryFrame) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : inFrame V (physicalPermutation σ) =
      physicalPermutation σ := by
  have hcomm := tensorPower_commutes_physicalPermutation V.matrix σ
  have hU := (tensorPower_isUnitary V.unitary n).1
  calc
    inFrame V (physicalPermutation σ) =
        (tensorPower V.matrix n).conjTranspose *
          (physicalPermutation σ * tensorPower V.matrix n) := by rw [inFrame, mul_assoc]
    _ = (tensorPower V.matrix n).conjTranspose *
          (tensorPower V.matrix n * physicalPermutation σ) := by rw [hcomm]
    _ = physicalPermutation σ := by rw [← mul_assoc, hU, one_mul]

@[simp] theorem frameConjugation_physicalPermutation (V : UnaryFrame) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    frameConjugation V n (physicalPermutationHom n σ) = physicalPermutationHom n σ := by
  apply Units.ext
  simpa only [frameConjugation_val, physicalPermutationHom_val] using
    inFrame_physicalPermutation V σ

/-- Native labels and ordered placements are unchanged. -/
def frameApplication {G : GateLibrary} (V : UnaryFrame) (hV : AlgebraicFrame V)
    {n : ℕ} (a : GateApplication G n) : GateApplication (frameLibrary G V hV) n where
  gate := a.gate
  placement := a.placement

def unframeApplication {G : GateLibrary} (V : UnaryFrame) (hV : AlgebraicFrame V)
    {n : ℕ} (a : GateApplication (frameLibrary G V hV) n) : GateApplication G n where
  gate := a.gate
  placement := a.placement

@[simp] theorem frame_unframe_application {G : GateLibrary}
    (V : UnaryFrame) (hV : AlgebraicFrame V) {n : ℕ}
    (a : GateApplication (frameLibrary G V hV) n) :
    frameApplication V hV (unframeApplication V hV a) = a := by cases a; rfl

@[simp] theorem frameConjugation_nativeGateUnit {G : GateLibrary}
    (V : UnaryFrame) (hV : AlgebraicFrame V) {n : ℕ} (a : GateApplication G n) :
    frameConjugation V n (nativeGateUnit a) = nativeGateUnit (frameApplication V hV a) := by
  apply Units.ext
  change inFrame V (place a.placement (G.matrix a.gate)) =
    place a.placement (inFrame V (G.matrix a.gate))
  exact inFrame_place V a.placement (G.matrix a.gate)

/-- Equality of the actual generated ordinary width subgroups, with all
ordered placements AND wire permutations; no finite-width assumption. -/
theorem frameLibrary_widthGroup (G : GateLibrary) (V : UnaryFrame)
    (hV : AlgebraicFrame V) (n : ℕ) :
    widthGroup (frameLibrary G V hV) n =
      (widthGroup G n).map (frameConjugation V n) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro u hu
    rcases hu with ⟨a, rfl⟩ | ⟨σ, rfl⟩
    · refine ⟨nativeGateUnit (unframeApplication V hV a),
        nativeGateUnit_mem_widthGroup _, ?_⟩
      simpa only [frame_unframe_application] using
        frameConjugation_nativeGateUnit V hV (unframeApplication V hV a)
    · exact ⟨physicalPermutationHom n σ, physicalPermutation_mem_widthGroup G σ,
        frameConjugation_physicalPermutation V σ⟩
  · apply Subgroup.map_le_iff_le_comap.mpr
    apply (Subgroup.closure_le _).mpr
    intro u hu
    change frameConjugation V n u ∈ widthGroup (frameLibrary G V hV) n
    rcases hu with ⟨a, rfl⟩ | ⟨σ, rfl⟩
    · rw [frameConjugation_nativeGateUnit V hV]
      exact nativeGateUnit_mem_widthGroup _
    · rw [frameConjugation_physicalPermutation]
      exact physicalPermutation_mem_widthGroup _ σ

/-- The induced conjugation is defined directly in the SAME ambient scalar
quotient as the original width groups. -/
def projectiveFrameConjugation (V : UnaryFrame) (n : ℕ) :
    ProjectiveAmbientGroup n →* ProjectiveAmbientGroup n where
  toFun q := (projectivize n (frameUnit V n))⁻¹ * q * projectivize n (frameUnit V n)
  map_one' := by simp
  map_mul' q p := by simp [mul_assoc]

@[simp] theorem projectivize_frameConjugation (V : UnaryFrame) {n : ℕ}
    (u : AmbientGroup n) :
    projectivize n (frameConjugation V n u) =
      projectiveFrameConjugation V n (projectivize n u) := by
  simp [frameConjugation, conjugationHom, projectiveFrameConjugation]

/-- Literal conjugacy of actual projective width groups. -/
theorem frameLibrary_projectiveWidthGroup (G : GateLibrary) (V : UnaryFrame)
    (hV : AlgebraicFrame V) (n : ℕ) :
    projectiveWidthGroup (frameLibrary G V hV) n =
      (projectiveWidthGroup G n).map (projectiveFrameConjugation V n) := by
  ext q
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [frameLibrary_widthGroup] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact ⟨projectivize n v, projectivize_mem_widthGroup hv,
      (projectivize_frameConjugation V v).symm⟩
  · rintro ⟨p, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨frameConjugation V n u, ?_, projectivize_frameConjugation V u⟩
    rw [frameLibrary_widthGroup]
    exact ⟨u, hu, rfl⟩

private theorem finite_subgroup_image {A B : Type*} [Group A] [Group B]
    (H : Subgroup A) (f : A →* B) (hH : Finite H) : Finite (H.map f) := by
  letI : Finite H := hH
  let q : H → H.map f := fun x => ⟨f x, ⟨x, x.property, rfl⟩⟩
  apply Finite.of_surjective q
  rintro ⟨y, x, hx, hxy⟩
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- The all-width hypothesis transfers to the actual framed algebraic
library, including width zero. The frame is chosen before this quantifier. -/
theorem frameLibrary_allWidthsProjectivelyFinite {G : GateLibrary}
    {V : UnaryFrame} (hV : AlgebraicFrame V) (hf : AllWidthsProjectivelyFinite G) :
    AllWidthsProjectivelyFinite (frameLibrary G V hV) := by
  intro n
  rw [frameLibrary_projectiveWidthGroup]
  exact finite_subgroup_image (projectiveWidthGroup G n)
    (projectiveFrameConjugation V n) (hf n)

end

end AdditiveDichotomyRebuild.NativeFrameTowerTransport
