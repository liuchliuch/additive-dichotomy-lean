import AdditiveDichotomyRebuild.NativeTetrahedralHadamardNormalizer
import AdditiveDichotomyRebuild.NativeCyclicWeilBlockAlgebra

/-! Reconstruction of the supported tetrahedral algebra from an actual
unitary group action, and passage from projective block alignment to net
normalization. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower FiniteMomentCommutant
open NativeFiniteTowerCliffordAssemblyLocalAlgebras NativeFlowPlacementFamily
open NativeExtraspecialPauliFrameProjective NativeExtraspecialOperatorBasis
open NativeCyclicChargeNormalizer (matrixActionSpan placedMatrixActionSpan
  placedMatrixActionSpan_eq_span)
open NativeLocalFrameDescent MainDichotomySpecification

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- The linear span of the actual collective binary tetrahedral action. -/
def gaugeSpan (k : ℕ) : Submodule ℂ (QubitMatrix k) :=
  Submodule.span ℂ (Set.range (collectiveTetrahedral k))

/-- The commutant of the supplied actual block representation. -/
def coreCommutant {G : Type*} [Group G] {k : ℕ} (ρ : G →* AmbientGroup k) :
    Submodule ℂ (QubitMatrix k) :=
  (Subalgebra.centralizer ℂ (Set.range (matrixValue ρ))).toSubmodule

theorem mem_coreCommutant_iff {G : Type*} [Group G] {k : ℕ}
    (ρ : G →* AmbientGroup k) (A : QubitMatrix k) :
    A ∈ coreCommutant ρ ↔ ∀ g, Commute (matrixValue ρ g) A := by
  change A ∈ Subalgebra.centralizer ℂ (Set.range (matrixValue ρ)) ↔ _
  rw [Subalgebra.mem_centralizer_iff]
  refine ⟨fun h g => h _ ⟨g,rfl⟩, ?_⟩
  rintro h _ ⟨g,rfl⟩
  exact (h g).eq

/-- Use the already defined commutant of an actual complex representation
when the dimension is obtained from its Weil constituents. -/
theorem coreCommutant_finrank {G : Type*} [Group G] {k : ℕ}
    (ρ : G →* AmbientGroup k) :
    Module.finrank ℂ (coreCommutant ρ) =
      Module.finrank ℂ (commutant (matrixRepresentation ρ)) := by
  let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := Bits k)
  have hmem (A : QubitMatrix k) :
      e A ∈ commutant (matrixRepresentation ρ) ↔ A ∈ coreCommutant ρ := by
    rw [mem_commutant_iff, mem_coreCommutant_iff]
    constructor
    · intro h g
      have he : e (A * matrixValue ρ g) = e (matrixValue ρ g * A) := by
        rw [map_mul, map_mul]
        exact h g
      exact (e.injective he).symm
    · intro h g
      change e A * e (matrixValue ρ g) = e (matrixValue ρ g) * e A
      rw [← map_mul, ← map_mul, (h g).eq]
  have hmap : (coreCommutant ρ).map e.toLinearMap =
      commutant (matrixRepresentation ρ) := by
    ext T
    constructor
    · rintro ⟨A,hA,rfl⟩
      exact (hmem A).mpr hA
    · intro hT
      refine ⟨e.symm T, (hmem _).mp ?_, e.apply_symm_apply T⟩
      simpa only [e.apply_symm_apply] using hT
  rw [← hmap]
  exact (e.toLinearEquiv.finrank_map_eq (coreCommutant ρ)).symm

theorem gaugeSpan_le_coreCommutant {G : Type*} [Group G] {k : ℕ}
    (ρ : G →* AmbientGroup k) (hρ : ∀ g, Fixed (matrixValue ρ g)) :
    gaugeSpan k ≤ coreCommutant ρ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact (mem_coreCommutant_iff ρ _).mpr fun a =>
    ((fixed_iff_collectiveTetrahedral _).mp (hρ a) g).symm

theorem coreCommutant_eq_gaugeSpan {G : Type*} [Group G] {k : ℕ}
    (ρ : G →* AmbientGroup k) (hρ : ∀ g, Fixed (matrixValue ρ g))
    (hdim : Module.finrank ℂ (commutant (matrixRepresentation ρ)) =
      Module.finrank ℂ (gaugeSpan k)) : coreCommutant ρ = gaugeSpan k := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le (gaugeSpan_le_coreCommutant ρ hρ)
  rw [coreCommutant_finrank, hdim]

theorem commute_of_mem_gaugeSpan {k : ℕ} {A B : QubitMatrix k}
    (hA : Fixed A) (hB : B ∈ gaugeSpan k) : Commute A B := by
  change B ∈ Submodule.span ℂ (Set.range (collectiveTetrahedral k)) at hB
  induction hB using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨g,rfl⟩ := hX
    exact ((fixed_iff_collectiveTetrahedral A).mp hA g).symm
  | zero => exact Commute.zero_right A
  | add X Y hX hY ihX ihY => exact ihX.add_right ihY
  | smul z X hX ih =>
    change A * (z • X) = (z • X) * A
    rw [Matrix.mul_smul, Matrix.smul_mul, ih.eq]

/-- An actual unitary core with the gauge commutant spans the full
tetrahedral fixed algebra. -/
theorem matrixActionSpan_eq_fixedAlgebra {G : Type*} [Group G] {k : ℕ}
    (ρ : G →* AmbientGroup k) (hU : FiniteMomentCommutant.IsUnitary ρ)
    (hρ : ∀ g, Fixed (matrixValue ρ g))
    (hdim : Module.finrank ℂ (commutant (matrixRepresentation ρ)) =
      Module.finrank ℂ (gaugeSpan k)) :
    matrixActionSpan ρ = (fixedAlgebra k).toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact hρ g
  · intro A hA
    let π : G →* QubitMatrix k := (Units.coeHom (QubitMatrix k)).comp ρ
    change A ∈ Submodule.span ℂ (Set.range π)
    apply mem_matrixSpan_of_commutes_commutant π hU
    intro B hB
    apply commute_of_mem_gaugeSpan hA
    rw [← coreCommutant_eq_gaugeSpan ρ hρ hdim]
    exact (mem_coreCommutant_iff ρ B).mpr hB

theorem wires_supportPlacement {n : ℕ} (S : Finset (Fin n)) :
    wires (supportPlacement S) = S := by
  apply Finset.coe_injective
  rw [coe_wires, supportPlacement_range]

theorem placedMatrixActionSpan_eq_localFixed {G : Type*} [Group G] {n : ℕ}
    (S : Finset (Fin n)) (ρ : G →* AmbientGroup S.card)
    (hU : FiniteMomentCommutant.IsUnitary ρ) (hρ : ∀ g, Fixed (matrixValue ρ g))
    (hdim : Module.finrank ℂ (commutant (matrixRepresentation ρ)) =
      Module.finrank ℂ (gaugeSpan S.card)) :
    placedMatrixActionSpan (supportPlacement S) ρ = (localFixed S).toSubmodule := by
  ext A
  rw [placedMatrixActionSpan, matrixActionSpan_eq_fixedAlgebra ρ hU hρ hdim]
  change A ∈ (fixedAlgebra S.card).toSubmodule.map (placementLinear (supportPlacement S)) ↔
    A ∈ localFixed S
  have hp := mem_localFixed_iff_placed (supportPlacement S) A
  rw [wires_supportPlacement] at hp
  exact hp.symm

private def conjugationLinear {n : ℕ} (C : AmbientGroup n) :
    QubitMatrix n →ₗ[ℂ] QubitMatrix n where
  toFun := conjugateUnit C
  map_add' A B := by rw [conjugateUnit, mul_add, add_mul]; rfl
  map_smul' := conjugateUnit_smul C

private theorem conjugationLinear_injective {n : ℕ} (C : AmbientGroup n) :
    Function.Injective (conjugationLinear C) := by
  intro A B h
  change (C : QubitMatrix n) * A * (↑C⁻¹ : QubitMatrix n) =
    (C : QubitMatrix n) * B * (↑C⁻¹ : QubitMatrix n) at h
  exact C.mul_right_inj.mp (C⁻¹.mul_left_inj.mp h)

/-- A forward invariant finite-dimensional algebra is invariant in both
directions under conjugation by an invertible matrix. -/
theorem normalizes_of_forwards {n : ℕ} (C : AmbientGroup n)
    (B : Subalgebra ℂ (QubitMatrix n))
    (h : ∀ A ∈ B, conjugateUnit C A ∈ B) : Normalizes C B := by
  let L := conjugationLinear C
  have hL := conjugationLinear_injective C
  have hle : B.toSubmodule.map L ≤ B.toSubmodule := by
    rintro _ ⟨A,hA,rfl⟩
    exact h A hA
  have heq : B.toSubmodule.map L = B.toSubmodule := by
    apply Submodule.eq_of_le_of_finrank_le hle
    exact (Submodule.equivMapOfInjective L hL B.toSubmodule).finrank_eq.le
  intro A
  change A ∈ B ↔ L A ∈ B
  refine ⟨h A, ?_⟩
  intro hA
  have hAm : L A ∈ B.toSubmodule.map L := by rw [heq]; exact hA
  obtain ⟨D,hD,hDA⟩ := hAm
  have hDA' : D = A := hL hDA
  exact hDA' ▸ hD

/-- Projective alignment of the two actual unitary block cores gives
normalization of their literal supported tetrahedral algebra. -/
theorem normalizes_localFixed_of_projective_cores
    {G H : Type*} [Group G] [Group H] {n : ℕ} (S : Finset (Fin n))
    (ρ : G →* AmbientGroup S.card) (τ : H →* AmbientGroup S.card)
    (hUρ : FiniteMomentCommutant.IsUnitary ρ) (hUτ : FiniteMomentCommutant.IsUnitary τ)
    (hρ : ∀ g, Fixed (matrixValue ρ g)) (hτ : ∀ h, Fixed (matrixValue τ h))
    (hdimρ : Module.finrank ℂ (commutant (matrixRepresentation ρ)) =
      Module.finrank ℂ (gaugeSpan S.card))
    (hdimτ : Module.finrank ℂ (commutant (matrixRepresentation τ)) =
      Module.finrank ℂ (gaugeSpan S.card)) (C : AmbientGroup n)
    (halign : ∀ g, ∃ h,
      project (conjugationHom C (placementUnitHom (supportPlacement S) (ρ g))) =
        project (placementUnitHom (supportPlacement S) (τ h))) :
    Normalizes C (localFixed S) := by
  let p := supportPlacement S
  let L := conjugationLinear C
  have hmap : (placedMatrixActionSpan p ρ).map L ≤ placedMatrixActionSpan p τ := by
    rw [placedMatrixActionSpan_eq_span, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    obtain ⟨h,he⟩ := halign g
    obtain ⟨c,hc⟩ := (project_eq_iff _ _).mp he
    have hv := congrArg Units.val hc
    change conjugateUnit C (place p (matrixValue ρ g)) =
      c.val • 1 * place p (matrixValue τ h) at hv
    rw [Matrix.smul_mul, one_mul] at hv
    change conjugateUnit C (place p (matrixValue ρ g)) ∈ placedMatrixActionSpan p τ
    rw [hv, placedMatrixActionSpan_eq_span]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h,rfl⟩)
  have hρeq := placedMatrixActionSpan_eq_localFixed S ρ hUρ hρ hdimρ
  have hτeq := placedMatrixActionSpan_eq_localFixed S τ hUτ hτ hdimτ
  apply normalizes_of_forwards C
  intro A hA
  change L A ∈ (localFixed S).toSubmodule
  rw [← hτeq]
  apply hmap
  refine ⟨A, ?_, rfl⟩
  rw [hρeq]
  exact hA

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
