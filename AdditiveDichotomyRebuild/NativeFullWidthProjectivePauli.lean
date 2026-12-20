import AdditiveDichotomyRebuild.NativeTrivialUnaryPauliFrame

/-! The Pauli subgroup in the finite matrix image, expressed as an actual
subgroup of the physical projective width group. -/
namespace AdditiveDichotomyRebuild.NativeFullWidthProjectivePauli

open GateSemantics ProjectiveTower NativeFlowPlacementFamily
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeParityOrthogonalGraph NativeParitySubdirect
open NativeBellCharacterBridge NativeMultiplicityMoments
open NativeFiniteTowerCliffordAssemblyPauliInclusion NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativePauliTwoBlockPhysicalPlacement NativePauliTwoBlockNativeInclusion
open NativeTrivialUnaryPauliFrame

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem physical_scalarSubgroup_eq (n : ℕ) :
    ProjectiveTower.scalarSubgroup n =
      NativeExtraspecialOperatorBasis.scalarSubgroup (ι := Bits n) := by
  ext U
  rw [ProjectiveTower.mem_scalarSubgroup_iff]
  change (∃ z : ℂˣ, (U : QubitMatrix n) = (z : ℂ) • 1) ↔
    ∃ z : ℂˣ, scalarHom z = U
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,Units.ext hz.symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z,rfl⟩

/-- Both projective matrix conventions divide the same ambient units by
the same scalar subgroup. -/
def physicalProjectiveEquiv (n : ℕ) : ProjectiveAmbientGroup n ≃* ProjectiveMatrixGroup (Bits n) :=
  QuotientGroup.quotientMulEquivOfEq (physical_scalarSubgroup_eq n)

@[simp] theorem physicalProjectiveEquiv_projectivize (n : ℕ) (U : AmbientGroup n) :
    physicalProjectiveEquiv n (projectivize n U) = project U := rfl

abbrev physicalUnits (G : GateLibrary) (n : ℕ) := matrixUnits (widthUnitaryRepresentation G n)

@[simp] theorem physicalUnits_apply (G : GateLibrary) (n : ℕ) (g : widthGroup G n) :
    physicalUnits G n g = g.val := Units.ext rfl

/-- The ordinary full-width matrix image is the original projective width
group, even when the unitary representation has scalar kernel. -/
def physicalWidthImageEquiv (G : GateLibrary) (n : ℕ) :
    projectiveWidthGroup G n ≃* sectorImage (physicalUnits G n) :=
  ((physicalProjectiveEquiv n).subgroupMap (projectiveWidthGroup G n)).trans
    (MulEquiv.subgroupCongr (by
      ext x
      constructor
      · rintro ⟨_,⟨U,hU,rfl⟩,rfl⟩
        exact ⟨⟨U,hU⟩,by simp⟩
      · rintro ⟨g,rfl⟩
        exact ⟨projectivize n g.val,projectivize_mem_widthGroup g.property,by simp⟩))

@[simp] theorem physicalWidthImageEquiv_val (G : GateLibrary) (n : ℕ)
    (x : projectiveWidthGroup G n) :
    (physicalWidthImageEquiv G n x).val = physicalProjectiveEquiv n x.val := rfl

/-- Literal Pauli rays in the original projective width group. -/
def physicalPauli (G : GateLibrary) {n : ℕ} (S : System (Label n) (Bits n)) :
    Subgroup (projectiveWidthGroup G n) :=
  (projectivePauli S).comap
    ((sectorImage (physicalUnits G n)).subtype.comp (physicalWidthImageEquiv G n).toMonoidHom)

@[simp] theorem mem_physicalPauli_iff (G : GateLibrary) {n : ℕ}
    (S : System (Label n) (Bits n)) (x : projectiveWidthGroup G n) :
    x ∈ physicalPauli G S ↔ physicalProjectiveEquiv n x.val ∈ projectivePauli S := Iff.rfl

theorem physicalPauli_normal (G : GateLibrary) {n : ℕ} (S : System (Label n) (Bits n))
    (hS : ∀ g : widthGroup G n, project g.val ∈ Subgroup.normalizer (projectivePauli S : Set _)) :
    (physicalPauli G S).Normal := by
  constructor
  intro x hx g
  obtain ⟨U,hU,hg⟩ := g.property
  have hg' : physicalProjectiveEquiv n g.val ∈ Subgroup.normalizer (projectivePauli S : Set _) := by
    rw [← hg,physicalProjectiveEquiv_projectivize]
    exact hS ⟨U,hU⟩
  rw [mem_physicalPauli_iff] at hx ⊢
  change physicalProjectiveEquiv n (g.val*x.val*g.val⁻¹) ∈ projectivePauli S
  rw [map_mul,map_mul,map_inv]
  exact (Subgroup.mem_normalizer_iff.mp hg' _).mp hx

theorem projectivePauli_eq_labelRange {n : ℕ} (S : System (Label n) (Bits n)) :
    projectivePauli S = (labelProjective S).range := by
  ext x
  change x ∈ (projectivePauli S : Set _) ↔ x ∈ Set.range (labelProjective S)
  rw [projectivePauli_eq_range]
  rfl

private theorem placed_project_eq_of_project_eq {k n : ℕ} (p : Placement k n)
    (U V : AmbientGroup k) (h : project U = project V) :
    project (placedUnit p U) = project (placementUnitHom p V) := by
  obtain ⟨z,hz⟩ := (project_eq_iff _ _).mp h
  apply (project_eq_iff _ _).mpr
  refine ⟨z,Units.ext ?_⟩
  have hval := congrArg (fun W : AmbientGroup k => (W : QubitMatrix k)) hz
  rw [Units.val_mul,scalarHom_val,smul_mul_assoc,one_mul] at hval
  simp only [placedUnit_val,Units.val_mul,scalarHom_val,placementUnitHom_val,
    smul_mul_assoc,one_mul]
  rw [hval,NativeInversePlacement.place_smul]

private theorem cast_system_representative {r k : ℕ} (h : r = k)
    (S : System (Label k) (Bits k)) (a : Label r) :
    ((h.symm ▸ S : System (Label r) (Bits r)).representative a) =
      (h.symm ▸ S.representative (h ▸ a)) := by
  cases h
  rfl

private theorem cast_placedUnit_source {r k n : ℕ} (h : r = k)
    (p : Placement r n) (U : AmbientGroup k) :
    placedUnit p (h.symm ▸ U) =
      placedUnit ((finCongr h.symm).toEmbedding.trans p) U := by
  cases h
  have hp : (finCongr rfl).toEmbedding.trans p = p := by
    ext i
    rfl
  rw [hp]

/-- The physical placements of the two complementary blocks give all
the literal block hypotheses for the common unary frame. -/
theorem library_clifford_of_left_physical_pauli_inclusion
    (G : GateLibrary) {k : ℕ} (hk : 0 < k) (hwidth : ∀ g, G.arity g ≤ k+k)
    (S : System (Label k) (Bits k)) (T : System (Label (k+k)) (Bits (k+k)))
    (hS : ∀ p, labelProjective S p ∈ sectorImage (physicalUnits G k))
    (hT : ∀ g : widthGroup G (k+k), project g.val ∈ Subgroup.normalizer (projectivePauli T : Set _))
    (hin : (physicalPauli G S).map (leftProjectiveWidthHom G k) ≤ physicalPauli G T) :
    SatisfiesCliffordCondition G := by
  letI := physicalPauli_normal G T hT
  let blockSystem (J : {J : Finset (Fin (k+k)) // J.card = k}) :
      System (Label J.val.card) (Bits J.val.card) := J.property.symm ▸ S
  apply library_clifford_of_actual_full_width_pauli_inclusion G hk (by omega) hwidth T blockSystem hT
  rintro ⟨J,hJ⟩ q
  let p : Placement k (k+k) :=
    (finCongr hJ.symm).toEmbedding.trans (supportPlacement J)
  let a : Label k := hJ ▸ q
  have he : project (placedUnit (supportPlacement J) ((blockSystem ⟨J,hJ⟩).representative q)) =
      project (placedUnit p (S.representative a)) := by
    dsimp only [blockSystem]
    rw [cast_system_representative hJ,cast_placedUnit_source hJ]
  rw [he]
  obtain ⟨g,hg⟩ := hS a
  change project (physicalUnits G k g) = project (S.representative a) at hg
  rw [physicalUnits_apply] at hg
  have hP : (⟨projectivize k g.val,projectivize_mem_widthGroup g.property⟩ :
      projectiveWidthGroup G k) ∈ physicalPauli G S := by
    rw [mem_physicalPauli_iff,physicalProjectiveEquiv_projectivize,hg,projectivePauli_eq_labelRange]
    exact ⟨a,rfl⟩
  obtain ⟨x,hx,hxval⟩ := all_ordered_blocks_of_left G k (physicalPauli G S) (physicalPauli G T)
    hin p g.val g.property hP
  rw [mem_physicalPauli_iff,hxval,physicalProjectiveEquiv_projectivize] at hx
  exact (placed_project_eq_of_project_eq p _ _ hg.symm).symm ▸ hx

end
end AdditiveDichotomyRebuild.NativeFullWidthProjectivePauli
