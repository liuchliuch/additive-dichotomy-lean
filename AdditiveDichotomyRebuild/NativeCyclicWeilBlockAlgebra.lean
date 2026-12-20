import AdditiveDichotomyRebuild.NativeCyclicWeilAlgebra
import AdditiveDichotomyRebuild.NativeCyclicChargeCliffordPhysicalFrame
import AdditiveDichotomyRebuild.NativeFlowPlacementFamilyTransport

/-! The two actual block-core representation images span the same literal
local charge algebra whenever each has the checked Weil commutant. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics FiniteMomentCommutant
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeFlowPlacementFamily NativeExtraspecialPauliFrameProjective NativeExtraspecialOperatorBasis
open ProjectiveTower

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def placedMatrixActionSpan {G : Type*} [Group G] {k n : ℕ} (p : Placement k n)
    (ρ : G →* AmbientGroup k) : Submodule ℂ (QubitMatrix n) :=
  (matrixActionSpan ρ).map (placementLinear p)

theorem placedMatrixActionSpan_eq_span {G : Type*} [Group G] {k n : ℕ} (p : Placement k n)
    (ρ : G →* AmbientGroup k) :
    placedMatrixActionSpan p ρ = Submodule.span ℂ (Set.range (fun g => place p (matrixValue ρ g))) := by
  rw [placedMatrixActionSpan, matrixActionSpan, Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext A
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨g,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨matrixValue ρ g,⟨g,rfl⟩,rfl⟩

theorem mem_placedMatrixActionSpan_iff_literalBlock {G : Type*} [Group G] [Finite G]
    {k n : ℕ} (S : Finset (Fin n)) (hS : S.card = k) (D : UnaryMatrix)
    (hk : 3 ≤ k) (heven : Even k) (hU : GateSemantics.IsUnitary D)
    (hD : D^3 = 1) (htr : Matrix.trace D = -1) (r : ℂ) (hr : IsPrimitiveRoot r 3)
    (ρ : G →* AmbientGroup S.card)
    (hcomm : ∀ g, Commute (tensorPower D S.card) (matrixValue ρ g))
    (hdim : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 3)
    (A : QubitMatrix n) :
    A ∈ placedMatrixActionSpan (supportPlacement S) ρ ↔ LiteralBlock D S A := by
  unfold placedMatrixActionSpan LiteralBlock
  constructor
  · rintro ⟨B,hB,he⟩
    refine ⟨B,he,?_⟩
    exact (matrixActionSpan_iff_commutes_collective ρ D (hS ▸ hk)
      (hS ▸ heven) hU hD htr r hr hcomm hdim B).mp hB
  · rintro ⟨B,he,hB⟩
    refine ⟨B,?_,he⟩
    exact (matrixActionSpan_iff_commutes_collective ρ D (hS ▸ hk)
      (hS ▸ heven) hU hD htr r hr hcomm hdim B).mpr hB

def complexConjugationLinear {n : ℕ} (C : QubitMatrix n) :
    QubitMatrix n →ₗ[ℂ] QubitMatrix n where
  toFun A := C * A * C.conjTranspose
  map_add' A B := by rw [mul_add,add_mul]
  map_smul' z A := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

/-- Projective conjugacy of the actual block cores gives forward
normalization of the literal local charge algebra. Scalar ambiguity does
not enter the linear span. -/
theorem literalBlock_normalized_of_projective_cores
    {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    {k n : ℕ} (S : Finset (Fin n)) (hS : S.card = k) (D : UnaryMatrix)
    (hk : 3 ≤ k) (heven : Even k) (hU : GateSemantics.IsUnitary D)
    (hD : D^3 = 1) (htr : Matrix.trace D = -1) (r : ℂ) (hr : IsPrimitiveRoot r 3)
    (ρ : G →* AmbientGroup S.card) (τ : H →* AmbientGroup S.card)
    (hcommρ : ∀ g, Commute (tensorPower D S.card) (matrixValue ρ g))
    (hdimρ : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 3)
    (hcommτ : ∀ h, Commute (tensorPower D S.card) (matrixValue τ h))
    (hdimτ : Module.finrank ℂ (commutant (matrixRepresentation τ)) = 3)
    (C : QubitMatrix n) (hC : GateSemantics.IsUnitary C)
    (halign : ∀ g, ∃ h,
      project (conjugationHom (toMatrixUnit C hC) (placementUnitHom (supportPlacement S) (ρ g))) =
        project (placementUnitHom (supportPlacement S) (τ h)))
    (A : QubitMatrix n) (hA : LiteralBlock D S A) :
    LiteralBlock D S (C * A * C.conjTranspose) := by
  let p := supportPlacement S
  have hρ := (mem_placedMatrixActionSpan_iff_literalBlock S hS D hk heven hU hD htr r hr
    ρ hcommρ hdimρ A).mpr hA
  apply (mem_placedMatrixActionSpan_iff_literalBlock S hS D hk heven hU hD htr r hr
    τ hcommτ hdimτ _).mp
  let L := complexConjugationLinear C
  have hmap : (placedMatrixActionSpan p ρ).map L ≤ placedMatrixActionSpan p τ := by
    rw [placedMatrixActionSpan_eq_span, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    obtain ⟨h,he⟩ := halign g
    obtain ⟨c,hc⟩ := (project_eq_iff _ _).mp he
    have hval := congrArg Units.val hc
    change C * place p (matrixValue ρ g) * C.conjTranspose =
      c.val • 1 * place p (matrixValue τ h) at hval
    rw [Matrix.smul_mul, one_mul] at hval
    change C * place p (matrixValue ρ g) * C.conjTranspose ∈ placedMatrixActionSpan p τ
    rw [hval, placedMatrixActionSpan_eq_span]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h,rfl⟩)
  exact hmap ⟨A,hρ,rfl⟩

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
