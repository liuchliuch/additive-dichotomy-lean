import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyBlockIntersections
import AdditiveDichotomyRebuild.NativeExtraspecialProjectiveCentralizer

/-!
# Local algebras from projective Pauli inclusions

The extraspecial trace calculation gives an operator basis on each
block. If the placed projective Pauli group of each block lies in the
ambient projective Pauli group, each block algebra is spanned by a
subset of the ambient Pauli basis. Intersecting the block algebras
gives exactly four intrinsic Pauli rays at each site.
-/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyPauliInclusion
open GateSemantics NativeExtraspecialOperatorBasis
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeFiniteTowerCliffordAssemblyBlockIntersections
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Literal ordered placement of an invertible local matrix, with its
inverse identities proved from the physical placement multiplication law. -/
def placedUnit {k n : ℕ} (p : Placement k n) (U : (QubitMatrix k)ˣ) :
    (QubitMatrix n)ˣ where
  val := place p U.val
  inv := place p U.inv
  val_inv := by rw [← place_mul, U.val_inv, place_one]
  inv_val := by rw [← place_mul, U.inv_val, place_one]

@[simp] theorem placedUnit_val {k n : ℕ} (p : Placement k n) (U : (QubitMatrix k)ˣ) :
    (placedUnit p U : QubitMatrix n) = place p U.val := rfl

section Linear
variable {α β V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- A range whose basis vectors lie on actual target basis rays is
coordinate; both containments follow from the stated ray equations. -/
theorem range_coordinate_of_basis_rays (f : V →ₗ[ℂ] W)
    (b : Module.Basis α ℂ V) (c : Module.Basis β ℂ W)
    (h : ∀ a, ∃ j, ∃ z : ℂ, z ≠ 0 ∧ f (b a) = z • c j) :
    IsCoordinate c (LinearMap.range f) := by
  classical
  choose j z hz he using h
  refine ⟨Set.range j, le_antisymm ?_ ?_⟩
  · rintro y ⟨x, rfl⟩
    have hx : x ∈ Submodule.span ℂ (Set.range b) := by rw [b.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        rw [he a]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j a, ⟨a, rfl⟩, rfl⟩)
    | zero => simp
    | add x y hx hy ihx ihy =>
        rw [map_add]
        exact Submodule.add_mem _ ihx ihy
    | smul a x hx ihx =>
        rw [map_smul]
        exact Submodule.smul_mem _ a ihx
  · apply Submodule.span_le.mpr
    rintro y ⟨q, ⟨a, rfl⟩, rfl⟩
    refine ⟨(z a)⁻¹ • b a, ?_⟩
    rw [map_smul, he a, smul_smul, inv_mul_cancel₀ (hz a), one_smul]

end Linear

variable {P Q : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [CommGroup Q] [Fintype Q] [DecidableEq Q] {n k : ℕ}

/-- Actual projective inclusion is converted to scalar equations through
the ambient quotient, with all nonzero scalar witnesses derived internally. -/
theorem placed_representative_ray (s : System P (Bits n))
    (t : System Q (Bits k)) (p : Placement k n) (q : Q)
    (h : project (placedUnit p (t.representative q)) ∈ projectivePauli s) :
    ∃ r : P, ∃ z : ℂ, z ≠ 0 ∧
      placementLinear p (operatorBasis t q) = z • operatorBasis s r := by
  change project (placedUnit p (t.representative q)) ∈
    (projectivePauli s : Set (ProjectiveMatrixGroup (Bits n))) at h
  rw [projectivePauli_eq_range] at h
  obtain ⟨r, hr⟩ := h
  obtain ⟨z, hz⟩ := (project_eq_iff _ _).mp hr.symm
  refine ⟨r, z, z.ne_zero, ?_⟩
  rw [operatorBasis_apply, operatorBasis_apply]
  change place p (t.representative q : QubitMatrix k) =
    (z : ℂ) • (s.representative r : QubitMatrix n)
  have he := congrArg (fun U : (QubitMatrix n)ˣ => (U : QubitMatrix n)) hz
  simpa only [placedUnit_val, Units.val_mul, scalarHom_val,
    smul_mul_assoc, one_mul] using he

/-- The coordinate hypothesis in the source block-algebra lemma follows
from literal inclusion of the actual block's intrinsic projective Paulis. -/
theorem localSpace_coordinate_of_projective_inclusion
    (s : System P (Bits n)) (t : System Q (Bits k)) (p : Placement k n)
    (h : ∀ q : Q, project (placedUnit p (t.representative q)) ∈ projectivePauli s) :
    IsCoordinate (operatorBasis s) (localSpace (Set.range p)) := by
  rw [localSpace_range_placement]
  exact range_coordinate_of_basis_rays (placementLinear p) (operatorBasis t) (operatorBasis s)
    (fun q => placed_representative_ray s t p q (h q))

section AllBlocks
variable (s : System P (Bits n))
  (Qb : {J : Finset (Fin n) // J.card = k} → Type*)
  [∀ J, CommGroup (Qb J)] [∀ J, Fintype (Qb J)] [∀ J, DecidableEq (Qb J)]
  (t : (J : {J : Finset (Fin n) // J.card = k}) → System (Qb J) (Bits J.val.card))
  (hinclusion : ∀ J q,
    project (placedUnit (supportPlacement J.val) ((t J).representative q)) ∈ projectivePauli s)

include hinclusion

/-- All block completeness and coordinate obligations are discharged from
actual local systems and actual subgroup inclusion, in one ambient basis. -/
theorem all_blocks_coordinate (J : Finset (Fin n)) (hJ : J.card = k) :
    IsCoordinate (operatorBasis s) (localSpace (J : Set (Fin n))) := by
  have h := localSpace_coordinate_of_projective_inclusion s (t ⟨J, hJ⟩)
    (supportPlacement J) (hinclusion ⟨J, hJ⟩)
  simpa only [supportPlacement_range] using h

/-- Every physical site has exactly four intrinsic Pauli rays, and these
span its complete actual matrix algebra. No unary frame is supplied. -/
theorem single_site_pauli_recovery (hkpos : 0 < k) (hk : k < n) (i : Fin n) :
    Nat.card (localPauliLabels s {i}) = 4 ∧
      localSpace ({i} : Set (Fin n)) =
        Submodule.span ℂ ((fun q => (s.representative q : QubitMatrix n)) ''
          localPauliLabels s {i}) :=
  singleton_has_four_intrinsic_pauli_rays s hkpos hk
    (all_blocks_coordinate s Qb t hinclusion) i

end AllBlocks
end
end AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyPauliInclusion
