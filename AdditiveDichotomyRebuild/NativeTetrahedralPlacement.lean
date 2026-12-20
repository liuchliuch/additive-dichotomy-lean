import AdditiveDichotomyRebuild.NativeTetrahedralCubicRank
import AdditiveDichotomyRebuild.NativeCleanBlockPlacement

/-! Placement respects the collective tetrahedral action and the physical
wire permutations. Thus the width-three algebra is available on every
ordered three-site block of the same ambient generated algebra. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower PauliSamplingCoordinates
open MonomialCircuitEstimator TensorFrameReflection Matrix NativeCleanBlockPlacement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem physicalPermutation_adjoint {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (physicalPermutation σ).conjTranspose = physicalPermutation σ⁻¹ := by
  unfold physicalPermutation
  rw [permutationMatrix_conjTranspose]
  change permutationMatrix ((wireActionHom n σ)⁻¹) = permutationMatrix (wireActionHom n σ⁻¹)
  rw [map_inv]

theorem place_physicalPermutation {k n : ℕ} (p : Placement k n) (σ : Equiv.Perm (Fin k)) :
    place p (physicalPermutation σ) = physicalPermutation (σ.viaFintypeEmbedding p) := by
  classical
  let τ := σ.viaFintypeEmbedding p
  have hinside (i : Fin k) : τ.symm (p i) = p (σ.symm i) := by
    apply τ.injective
    rw [τ.apply_symm_apply]
    simp [τ]
  have hoff (w : Fin n) (hw : w ∉ Set.range p) : τ.symm w = w := by
    apply τ.injective
    rw [τ.apply_symm_apply]
    exact (σ.viaFintypeEmbedding_apply_notMem_range p hw).symm
  ext y x
  have hrest : restrict p (wireAction τ x) = wireAction σ (restrict p x) := by
    funext i
    simp only [restrict, wireAction_apply, hinside]
  have hkeep : AgreeOff p (wireAction τ x) x := fun w hw => by
    change x (τ.symm w) = x w
    rw [hoff w hw]
  have hcond : y = wireAction τ x ↔
      restrict p y = wireAction σ (restrict p x) ∧ AgreeOff p y x := by
    rw [eq_iff_restrict_eq_and_agreeOff p, hrest]
    exact and_congr_right (fun _ => ⟨fun h => h.trans hkeep, fun h => h.trans hkeep.symm⟩)
  change (if AgreeOff p y x then
      if restrict p y = wireAction σ (restrict p x) then (1 : ℂ) else 0 else 0) =
    (if y = wireAction τ x then 1 else 0)
  simp only [hcond]
  by_cases h : AgreeOff p y x <;> simp [h]

theorem tensorPower_commute_place {k n : ℕ} (p : Placement k n)
    (U : UnaryMatrix) {A : QubitMatrix k} (h : Commute (tensorPower U k) A) :
    Commute (tensorPower U n) (place p A) := by
  classical
  change tensorPower U n * place p A = place p A * tensorPower U n
  rw [tensorPower_placement_blocks p U, place_placement_blocks p A, ← reindex_mul, ← reindex_mul,
    ← blockMatrix_mul, ← blockMatrix_mul, h.eq, one_mul, mul_one]

theorem fixed_place {k n : ℕ} (p : Placement k n) {A : QubitMatrix k} (h : Fixed A) :
    Fixed (place p A) :=
  ⟨tensorPower_commute_place p (unaryPauli 1) h.1,
    tensorPower_commute_place p (unaryPauli 3) h.2.1,
    tensorPower_commute_place p rotation h.2.2⟩

theorem fixed_cubic : Fixed cubic := by
  exact (fixedAlgebra 3).add_mem (fixed_orbitMatrix 4) (fixed_orbitMatrix 5)

def generatedOn {n : ℕ} (p : Placement 3 n) : Subalgebra ℂ (QubitMatrix n) :=
  Algebra.adjoin ℂ (Set.range (physicalPermutation (n := n)) ∪ {place p cubic})

theorem permutation_mem_generatedOn {n : ℕ} (p : Placement 3 n) (σ : Equiv.Perm (Fin n)) :
    physicalPermutation σ ∈ generatedOn p :=
  Algebra.subset_adjoin (Or.inl ⟨σ, rfl⟩)

theorem generatedOn_le_fixedAlgebra {n : ℕ} (p : Placement 3 n) :
    generatedOn p ≤ fixedAlgebra n := by
  apply Algebra.adjoin_le
  rintro A (⟨σ, rfl⟩ | hA)
  · exact fixed_physicalPermutation σ
  · obtain rfl := Set.mem_singleton_iff.mp hA
    exact fixed_place p fixed_cubic

theorem placed_cubic_mem_generatedOn {n : ℕ} (p q : Placement 3 n) :
    place q cubic ∈ generatedOn p := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair p q p.injective q.injective
  have hrel : relabelPlacement σ p = q := Function.Embedding.ext hσ
  rw [← hrel, ← place_relabelPlacement, physicalPermutation_adjoint]
  exact (generatedOn p).mul_mem
    ((generatedOn p).mul_mem (permutation_mem_generatedOn p σ) (Algebra.subset_adjoin (Or.inr rfl)))
    (permutation_mem_generatedOn p σ⁻¹)

theorem placed_three_mem_generatedOn {n : ℕ} (p q : Placement 3 n) {A : QubitMatrix 3}
    (hA : Fixed A) : place q A ∈ generatedOn p := by
  have hle : cubicGenerated ≤ (generatedOn p).comap (placementStarAlgHom q).toAlgHom := by
    apply Algebra.adjoin_le
    rintro X (⟨σ, rfl⟩ | hX)
    · change place q (physicalPermutation σ) ∈ generatedOn p
      rw [place_physicalPermutation]
      exact permutation_mem_generatedOn p _
    · obtain rfl := Set.mem_singleton_iff.mp hX
      exact placed_cubic_mem_generatedOn p q
  exact hle (fixed_three_mem_cubicGenerated A hA)

end
end AdditiveDichotomyRebuild.NativeTetrahedral
