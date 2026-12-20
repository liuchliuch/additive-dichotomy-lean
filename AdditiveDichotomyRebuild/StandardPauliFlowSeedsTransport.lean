import AdditiveDichotomyRebuild.StandardUnaryFlow
import AdditiveDichotomyRebuild.NativeFlowPlacementFamilyTransport

/-! Ordered placement preserves the actual native commutator flow. The
proof transports the original group, its identity component, actual
commutators and their closure in that order. -/
namespace AdditiveDichotomyRebuild.StandardPauliFlowSeeds

open GateSemantics StandardUnaryFlow ClosedMatrixIdentityComponent
open ClosedMatrixCommutatorClosure ClosedMatrixFlowLie NativeFlowPlacementFamily
open ProjectiveTower Set
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem place_mem_nativeMatrixMonoid {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) {U : QubitMatrix k} (hU : U ∈ nativeMatrixMonoid G k) :
    place p U ∈ nativeMatrixMonoid G n := by
  have hsub : (nativeMatrixMonoid G k : Set (QubitMatrix k)) ⊆
      place p ⁻¹' (nativeMatrixMonoid G n : Set (QubitMatrix n)) := by
    apply closure_minimal
    · rintro V ⟨u, hu, rfl⟩
      change place p (u : QubitMatrix k) ∈ nativeMatrixMonoid G n
      apply ((nativeWidthGroup G n).toSubmonoid.map
        (Units.coeHom (QubitMatrix n))).le_topologicalClosure
      exact ⟨placementUnitHom p u, placementUnitHom_mem_nativeWidthGroup p hu, rfl⟩
    · exact (nativeMatrixMonoid_closed G n).preimage (place_continuous p)
  exact hsub hU

theorem place_mem_nativeIdentityMatrices {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) {U : QubitMatrix k}
    (hU : U ∈ identityMatrices (nativeMatrixMonoid G k)) :
    place p U ∈ identityMatrices (nativeMatrixMonoid G n) := by
  obtain ⟨u, hu, rfl⟩ := hU
  let f : nativeMatrixMonoid G k → nativeMatrixMonoid G n :=
    fun v => ⟨place p (v : QubitMatrix k), place_mem_nativeMatrixMonoid p v.property⟩
  have hf : Continuous f := ((place_continuous p).comp continuous_subtype_val).subtype_mk _
  have h1 : f 1 = 1 := Subtype.ext (place_one p)
  refine ⟨f u, ?_, rfl⟩
  simpa only [h1] using hf.mapsTo_connectedComponent (1 : nativeMatrixMonoid G k) hu

theorem place_mem_nativeCommutatorClosure {G : GateLibrary} {k n : ℕ}
    (p : Placement k n) {U : QubitMatrix k}
    (hU : U ∈ commutatorClosure (nativeMatrixMonoid G k)) :
    place p U ∈ commutatorClosure (nativeMatrixMonoid G n) := by
  let H := nativeMatrixMonoid G k
  let K := nativeMatrixMonoid G n
  have hsub : (commutatorClosure H : Set (QubitMatrix k)) ⊆
      place p ⁻¹' (commutatorClosure K : Set (QubitMatrix n)) := by
    apply closure_minimal
    · intro V hV
      change place p V ∈ commutatorClosure K
      induction hV using Submonoid.closure_induction with
      | mem W hW =>
        obtain ⟨A, hA, B, hB, rfl⟩ := hW
        rw [place_mul, place_mul, place_mul, ← place_conjTranspose, ← place_conjTranspose]
        exact commutator_mem K (place_mem_nativeIdentityMatrices p hA)
          (place_mem_nativeIdentityMatrices p hB)
      | one => rw [place_one]; exact (commutatorClosure K).one_mem
      | mul A B _ _ hA hB => rw [place_mul]; exact (commutatorClosure K).mul_mem hA hB
    · exact (commutatorClosure_closed K).preimage (place_continuous p)
  exact hsub hU

theorem place_mem_standardCommFlow {k n : ℕ} (p : Placement k n) {X : QubitMatrix k}
    (hX : X ∈ standardCommFlow k) : place p X ∈ standardCommFlow n := by
  obtain ⟨hskew, hflow⟩ := (mem_matrixFlowLieSubalgebra _ _ _).mp hX
  apply (mem_matrixFlowLieSubalgebra _ _ _).mpr
  refine ⟨?_, fun t => ?_⟩
  · rw [place_conjTranspose, hskew]
    exact map_neg (NativeInversePlacement.placementHom p) X
  · have ht := place_mem_nativeCommutatorClosure p (hflow t)
    rwa [place_exp, place_real_smul] at ht

end
end AdditiveDichotomyRebuild.StandardPauliFlowSeeds
