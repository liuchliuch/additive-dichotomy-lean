import AdditiveDichotomyRebuild.NativeFlowPlacementFamilyTransport
import AdditiveDichotomyRebuild.TensorSquarePlacement
import Mathlib.GroupTheory.NoncommCoprod

/-! The two consecutive physical placements give commuting, independent
copies of the actual projective width group. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockPhysicalPlacement

open GateSemantics ProjectiveTower TensorMonomialReflection TensorFrameReflection
open NativeFlowPlacementFamily
noncomputable section
set_option backward.isDefEq.respectTransparency false

def leftPlacement (k : ℕ) : Placement k (k + k) :=
  TensorSquarePlacement.leftPorts (Function.Embedding.refl (Fin (k + k)))

def rightPlacement (k : ℕ) : Placement k (k + k) :=
  TensorSquarePlacement.rightPorts (Function.Embedding.refl (Fin (k + k)))

def blockSwapPermutation (k : ℕ) : Equiv.Perm (Fin (k + k)) :=
  (blockIndexEquiv k k).symm.trans
    ((Equiv.sumComm (Fin k) (Fin k)).trans (blockIndexEquiv k k))

@[simp] theorem blockSwapPermutation_leftIndex {k : ℕ} (i : Fin k) :
    blockSwapPermutation k (leftIndex i) = rightIndex i := by
  change joinIndex (Sum.swap (splitIndex (leftIndex i))) = _
  rw [splitIndex_leftIndex]
  rfl

@[simp] theorem blockSwapPermutation_rightIndex {k : ℕ} (i : Fin k) :
    blockSwapPermutation k (rightIndex i) = leftIndex i := by
  change joinIndex (Sum.swap (splitIndex (rightIndex i))) = _
  rw [splitIndex_rightIndex]
  rfl

@[simp] theorem relabelPlacement_blockSwap_left (k : ℕ) :
    relabelPlacement (blockSwapPermutation k) (leftPlacement k) = rightPlacement k := by
  apply Function.Embedding.ext
  intro i
  exact blockSwapPermutation_leftIndex i

private theorem equivAgreeOff {k : ℕ} (σ : Equiv.Perm (Fin k)) (y x : Bits k) :
    AgreeOff σ.toEmbedding y x := by
  intro i hi
  exact (hi (σ.surjective i)).elim

private theorem left_mul_right_apply {k : ℕ} (U V : QubitMatrix k) (y x : Bits (k + k)) :
    (place (leftPlacement k) U * place (rightPlacement k) V) y x =
      U (splitBits y).1 (splitBits x).1 * V (splitBits y).2 (splitBits x).2 := by
  have h := TensorSquarePlacement.splitPorts_mul_apply
    (Function.Embedding.refl (Fin (k + k))) U V y x
  have ha : AgreeOff (Function.Embedding.refl (Fin (k + k))) y x := by
    intro i hi
    exact (hi ⟨i, rfl⟩).elim
  rw [ite_eq_left ha] at h
  exact h

private theorem right_mul_left_apply {k : ℕ} (U V : QubitMatrix k) (y x : Bits (k + k)) :
    (place (rightPlacement k) U * place (leftPlacement k) V) y x =
      U (splitBits y).2 (splitBits x).2 * V (splitBits y).1 (splitBits x).1 := by
  let p := (blockSwapPermutation k).toEmbedding
  have hl : TensorSquarePlacement.leftPorts p = rightPlacement k := by
    apply Function.Embedding.ext
    intro i
    exact blockSwapPermutation_leftIndex i
  have hr : TensorSquarePlacement.rightPorts p = leftPlacement k := by
    apply Function.Embedding.ext
    intro i
    exact blockSwapPermutation_rightIndex i
  have h := TensorSquarePlacement.splitPorts_mul_apply p U V y x
  rw [ite_eq_left (equivAgreeOff (blockSwapPermutation k) y x), hl, hr] at h
  exact h

theorem placementUnitHom_left_right_commute {k : ℕ} (u v : AmbientGroup k) :
    Commute (placementUnitHom (leftPlacement k) u) (placementUnitHom (rightPlacement k) v) := by
  apply Units.ext
  ext y x
  change (place (leftPlacement k) ↑u * place (rightPlacement k) ↑v) y x =
    (place (rightPlacement k) ↑v * place (leftPlacement k) ↑u) y x
  rw [left_mul_right_apply, right_mul_left_apply, mul_comm]

/-- Relabeling the placed unit is conjugation by the actual matrix unit
of the indicated physical wire permutation. -/
theorem placementUnitHom_relabel {k n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : Placement k n) (u : AmbientGroup k) :
    placementUnitHom (relabelPlacement σ p) u =
      physicalPermutationHom n σ * placementUnitHom p u * (physicalPermutationHom n σ)⁻¹ := by
  apply Units.ext
  change place (relabelPlacement σ p) ↑u =
    physicalPermutation σ * place p ↑u * ↑((physicalPermutationHom n σ)⁻¹)
  have hinv : (((physicalPermutationHom n σ)⁻¹ : AmbientGroup n) : QubitMatrix n) =
      (physicalPermutation σ).conjTranspose :=
    matrixUnit_inv_eq_conjTranspose (physicalPermutationHom n σ) (physicalPermutation_isUnitary σ)
  rw [hinv]
  exact (place_relabelPlacement σ p (u : QubitMatrix k)).symm

private def leftWirePermutation {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + k)) :=
  (blockIndexEquiv k k).symm.trans
    ((Equiv.sumCongr σ (Equiv.refl (Fin k))).trans (blockIndexEquiv k k))

private theorem leftWirePermutation_symm_leftIndex {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (leftWirePermutation σ).symm (leftIndex i) = leftIndex (σ.symm i) := by
  change joinIndex ((Equiv.sumCongr σ (Equiv.refl (Fin k))).symm
    (splitIndex (leftIndex i))) = _
  rw [splitIndex_leftIndex]
  rfl

private theorem leftWirePermutation_symm_rightIndex {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (leftWirePermutation σ).symm (rightIndex i) = rightIndex i := by
  change joinIndex ((Equiv.sumCongr σ (Equiv.refl (Fin k))).symm
    (splitIndex (rightIndex i))) = _
  rw [splitIndex_rightIndex]
  rfl

private theorem physicalPermutation_leftWirePermutation {k : ℕ}
    (σ : Equiv.Perm (Fin k)) :
    place (leftPlacement k) (physicalPermutation σ) =
      physicalPermutation (leftWirePermutation σ) := by
  classical
  have hsplit (x : Bits (k + k)) :
      splitBits (wireAction (leftWirePermutation σ) x) =
        (wireAction σ (splitBits x).1, (splitBits x).2) := by
    apply Prod.ext
    · funext i
      change x ((leftWirePermutation σ).symm (leftIndex i)) = x (leftIndex (σ.symm i))
      rw [leftWirePermutation_symm_leftIndex]
    · funext i
      change x ((leftWirePermutation σ).symm (rightIndex i)) = x (rightIndex i)
      rw [leftWirePermutation_symm_rightIndex]
  have hagree (y x : Bits (k + k)) :
      AgreeOff (leftPlacement k) y x ↔ (splitBits y).2 = (splitBits x).2 := by
    constructor
    · intro h
      funext i
      exact h (rightIndex i)
        (TensorSquarePlacement.rightPorts_not_mem_leftPorts
          (Function.Embedding.refl (Fin (k + k))) i)
    · intro h i hi
      rcases (blockIndexEquiv k k).surjective i with ⟨w, rfl⟩
      rcases w with j | j
      · exact (hi ⟨j, rfl⟩).elim
      · exact congrFun h j
  have hwire (y x : Bits (k + k)) :
      y = wireAction (leftWirePermutation σ) x ↔
        (splitBits y).1 = wireAction σ (splitBits x).1 ∧
          (splitBits y).2 = (splitBits x).2 := by
    rw [← (bitsBlockEquiv k k).injective.eq_iff]
    change splitBits y = splitBits (wireAction (leftWirePermutation σ) x) ↔ _
    rw [hsplit, Prod.ext_iff]
  ext y x
  change (if AgreeOff (leftPlacement k) y x then
      (if (splitBits y).1 = wireAction σ (splitBits x).1 then (1 : ℂ) else 0) else 0) =
    if y = wireAction (leftWirePermutation σ) x then 1 else 0
  simp only [hagree, hwire]
  by_cases hl : (splitBits y).1 = wireAction σ (splitBits x).1 <;>
    by_cases hr : (splitBits y).2 = (splitBits x).2 <;> simp [hl, hr]

theorem placementUnitHom_left_mem_widthGroup {G : GateLibrary} {k : ℕ}
    {u : AmbientGroup k} (hu : u ∈ widthGroup G k) :
    placementUnitHom (leftPlacement k) u ∈ widthGroup G (k + k) := by
  have hle : widthGroup G k ≤
      (widthGroup G (k + k)).comap (placementUnitHom (leftPlacement k)) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨a, rfl⟩ | ⟨σ, rfl⟩)
    · change placementUnitHom (leftPlacement k) (nativeGateUnit a) ∈ widthGroup G (k + k)
      rw [placementUnitHom_nativeGateUnit]
      exact nativeGateUnit_mem_widthGroup _
    · have h : placementUnitHom (leftPlacement k) (physicalPermutationHom k σ) =
          physicalPermutationHom (k + k) (leftWirePermutation σ) :=
        Units.ext (physicalPermutation_leftWirePermutation σ)
      change placementUnitHom (leftPlacement k) (physicalPermutationHom k σ) ∈ widthGroup G (k + k)
      rw [h]
      exact physicalPermutation_mem_widthGroup _ _
  exact hle hu

theorem placementUnitHom_right_mem_widthGroup {G : GateLibrary} {k : ℕ}
    {u : AmbientGroup k} (hu : u ∈ widthGroup G k) :
    placementUnitHom (rightPlacement k) u ∈ widthGroup G (k + k) := by
  rw [← relabelPlacement_blockSwap_left, placementUnitHom_relabel]
  have hs := physicalPermutation_mem_widthGroup G (blockSwapPermutation k)
  exact (widthGroup G (k + k)).mul_mem
    ((widthGroup G (k + k)).mul_mem hs (placementUnitHom_left_mem_widthGroup hu))
    ((widthGroup G (k + k)).inv_mem hs)

/-- A physical placement descends through the actual scalar-matrix quotient. -/
def projectivePlacementHom {k n : ℕ} (p : Placement k n) :
    ProjectiveAmbientGroup k →* ProjectiveAmbientGroup n :=
  QuotientGroup.map (scalarSubgroup k) (scalarSubgroup n) (placementUnitHom p)
    (fun _ hu => placementUnitHom_mem_scalar p hu)

@[simp] theorem projectivePlacementHom_projectivize {k n : ℕ}
    (p : Placement k n) (u : AmbientGroup k) :
    projectivePlacementHom p (projectivize k u) = projectivize n (placementUnitHom p u) :=
  rfl

def leftProjectiveWidthHom (G : GateLibrary) (k : ℕ) :
    projectiveWidthGroup G k →* projectiveWidthGroup G (k + k) :=
  ((projectivePlacementHom (leftPlacement k)).comp (projectiveWidthGroup G k).subtype).codRestrict
    (projectiveWidthGroup G (k + k)) (by
      rintro ⟨_, u, hu, rfl⟩
      exact projectivize_mem_widthGroup (placementUnitHom_left_mem_widthGroup hu))

def rightProjectiveWidthHom (G : GateLibrary) (k : ℕ) :
    projectiveWidthGroup G k →* projectiveWidthGroup G (k + k) :=
  ((projectivePlacementHom (rightPlacement k)).comp (projectiveWidthGroup G k).subtype).codRestrict
    (projectiveWidthGroup G (k + k)) (by
      rintro ⟨_, u, hu, rfl⟩
      exact projectivize_mem_widthGroup (placementUnitHom_right_mem_widthGroup hu))

@[simp] theorem leftProjectiveWidthHom_val (G : GateLibrary) (k : ℕ)
    (u : projectiveWidthGroup G k) :
    (leftProjectiveWidthHom G k u).val = projectivePlacementHom (leftPlacement k) u.val :=
  rfl

@[simp] theorem rightProjectiveWidthHom_val (G : GateLibrary) (k : ℕ)
    (u : projectiveWidthGroup G k) :
    (rightProjectiveWidthHom G k u).val = projectivePlacementHom (rightPlacement k) u.val :=
  rfl

@[simp] theorem leftProjectiveWidthHom_apply (G : GateLibrary) (k : ℕ)
    {u : AmbientGroup k} (hu : u ∈ widthGroup G k) :
    (leftProjectiveWidthHom G k ⟨projectivize k u, projectivize_mem_widthGroup hu⟩).val =
      projectivize (k + k) (placementUnitHom (leftPlacement k) u) :=
  rfl

@[simp] theorem rightProjectiveWidthHom_apply (G : GateLibrary) (k : ℕ)
    {u : AmbientGroup k} (hu : u ∈ widthGroup G k) :
    (rightProjectiveWidthHom G k ⟨projectivize k u, projectivize_mem_widthGroup hu⟩).val =
      projectivize (k + k) (placementUnitHom (rightPlacement k) u) :=
  rfl

private theorem projectivePlacements_commute {k : ℕ} (u v : ProjectiveAmbientGroup k) :
    Commute (projectivePlacementHom (leftPlacement k) u)
      (projectivePlacementHom (rightPlacement k) v) := by
  obtain ⟨U, rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup k) u
  obtain ⟨V, rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup k) v
  exact (placementUnitHom_left_right_commute U V).map (projectivize (k + k))

/-- Two separate copies of the generated projective width group act on the
two consecutive physical blocks in their original wire order. -/
def twoBlockEmbedding (G : GateLibrary) (k : ℕ) :
    projectiveWidthGroup G k × projectiveWidthGroup G k →* projectiveWidthGroup G (k + k) :=
  (leftProjectiveWidthHom G k).noncommCoprod (rightProjectiveWidthHom G k) (fun u v => by
    show _ * _ = _ * _
    apply Subtype.ext
    exact (projectivePlacements_commute u.val v.val).eq)

@[simp] theorem twoBlockEmbedding_apply (G : GateLibrary) (k : ℕ)
    (u v : projectiveWidthGroup G k) :
    twoBlockEmbedding G k (u, v) = leftProjectiveWidthHom G k u * rightProjectiveWidthHom G k v :=
  rfl

@[simp] theorem twoBlockEmbedding_left (G : GateLibrary) (k : ℕ)
    (u : projectiveWidthGroup G k) :
    twoBlockEmbedding G k (u, 1) = leftProjectiveWidthHom G k u := by
  simp only [twoBlockEmbedding_apply, map_one, mul_one]

@[simp] theorem twoBlockEmbedding_right (G : GateLibrary) (k : ℕ)
    (u : projectiveWidthGroup G k) :
    twoBlockEmbedding G k (1, u) = rightProjectiveWidthHom G k u := by
  simp only [twoBlockEmbedding_apply, map_one, one_mul]

private theorem scalar_factors_of_scalar_product {k : ℕ} (u v : AmbientGroup k)
    (z : ℂˣ)
    (h : place (leftPlacement k) (u : QubitMatrix k) *
        place (rightPlacement k) (v : QubitMatrix k) = (z : ℂ) • (1 : QubitMatrix (k + k))) :
    projectivize k u = 1 ∧ projectivize k v = 1 := by
  have hentry (a b c d : Bits k) :
      (u : QubitMatrix k) a b * (v : QubitMatrix k) c d =
        (z : ℂ) * ((1 : QubitMatrix k) a b * (1 : QubitMatrix k) c d) := by
    have hEq : joinBits (a, c) = joinBits (b, d) ↔ a = b ∧ c = d := by
      exact (bitsBlockEquiv k k).symm.injective.eq_iff.trans Prod.ext_iff
    have hi : (1 : QubitMatrix (k + k)) (joinBits (a, c)) (joinBits (b, d)) =
        (1 : QubitMatrix k) a b * (1 : QubitMatrix k) c d := by
      classical
      simp only [Matrix.one_apply, hEq]
      by_cases hl : a = b <;> by_cases hr : c = d <;> simp [hl, hr]
    have he := congrFun (congrFun h (joinBits (a, c))) (joinBits (b, d))
    rw [left_mul_right_apply, Matrix.smul_apply, smul_eq_mul, hi] at he
    simpa only [splitBits_joinBits] using he
  let w : Bits k := fun _ => 0
  have hdiag : (u : QubitMatrix k) w w * (v : QubitMatrix k) w w = (z : ℂ) := by
    simpa using hentry w w w w
  have hu : (u : QubitMatrix k) w w ≠ 0 := by
    intro hzero
    exact z.ne_zero (by simpa only [hzero, zero_mul] using hdiag.symm)
  have hv : (v : QubitMatrix k) w w ≠ 0 := by
    intro hzero
    exact z.ne_zero (by simpa only [hzero, mul_zero] using hdiag.symm)
  constructor
  · apply (projectivize_eq_one_iff u).mpr
    refine ⟨Units.mk0 ((z : ℂ) / (v : QubitMatrix k) w w) (div_ne_zero z.ne_zero hv), ?_⟩
    ext a b
    change (u : QubitMatrix k) a b =
      ((z : ℂ) / (v : QubitMatrix k) w w) * (1 : QubitMatrix k) a b
    rw [← mul_div_right_comm]
    exact (eq_div_iff hv).2 (by simpa using hentry a b w w)
  · apply (projectivize_eq_one_iff v).mpr
    refine ⟨Units.mk0 ((z : ℂ) / (u : QubitMatrix k) w w) (div_ne_zero z.ne_zero hu), ?_⟩
    ext a b
    change (v : QubitMatrix k) a b =
      ((z : ℂ) / (u : QubitMatrix k) w w) * (1 : QubitMatrix k) a b
    rw [← mul_div_right_comm]
    apply (eq_div_iff hu).2
    rw [mul_comm ((v : QubitMatrix k) a b)]
    simpa using hentry w w a b

/-- Faithfulness modulo scalar matrices follows by contracting each actual
factor against the nonzero diagonal entry forced by a scalar product. -/
theorem twoBlockEmbedding_injective (G : GateLibrary) (k : ℕ) :
    Function.Injective (twoBlockEmbedding G k) := by
  apply (injective_iff_map_eq_one (twoBlockEmbedding G k)).mpr
  rintro ⟨u, v⟩ h
  obtain ⟨U, hU⟩ := QuotientGroup.mk'_surjective (scalarSubgroup k) u.val
  obtain ⟨V, hV⟩ := QuotientGroup.mk'_surjective (scalarSubgroup k) v.val
  change projectivize k U = u.val at hU
  change projectivize k V = v.val at hV
  have hp := congrArg Subtype.val h
  change projectivePlacementHom (leftPlacement k) u.val *
    projectivePlacementHom (rightPlacement k) v.val = 1 at hp
  rw [← hU, ← hV, projectivePlacementHom_projectivize,
    projectivePlacementHom_projectivize, ← map_mul] at hp
  obtain ⟨z, hz⟩ := (projectivize_eq_one_iff _).mp hp
  obtain ⟨hleft, hright⟩ := scalar_factors_of_scalar_product U V z hz
  exact Prod.ext (Subtype.ext (hU.symm.trans hleft)) (Subtype.ext (hV.symm.trans hright))

def blockSwapElement (G : GateLibrary) (k : ℕ) : projectiveWidthGroup G (k + k) :=
  ⟨projectivize (k + k) (physicalPermutationHom (k + k) (blockSwapPermutation k)),
    projectivize_mem_widthGroup (physicalPermutation_mem_widthGroup G _)⟩

theorem twoBlockEmbedding_swap (G : GateLibrary) (k : ℕ)
    (u : projectiveWidthGroup G k) :
    twoBlockEmbedding G k (1, u) =
      blockSwapElement G k * twoBlockEmbedding G k (u, 1) * (blockSwapElement G k)⁻¹ := by
  rw [twoBlockEmbedding_right, twoBlockEmbedding_left]
  apply Subtype.ext
  let S := physicalPermutationHom (k + k) (blockSwapPermutation k)
  change projectivePlacementHom (rightPlacement k) u.val =
    projectivize (k + k) S * projectivePlacementHom (leftPlacement k) u.val *
      (projectivize (k + k) S)⁻¹
  obtain ⟨U, hU⟩ := QuotientGroup.mk'_surjective (scalarSubgroup k) u.val
  change projectivize k U = u.val at hU
  rw [← hU, projectivePlacementHom_projectivize, projectivePlacementHom_projectivize,
    ← map_inv, ← map_mul, ← map_mul]
  exact congrArg (projectivize (k + k))
    (by simpa only [relabelPlacement_blockSwap_left] using
      placementUnitHom_relabel (blockSwapPermutation k) (leftPlacement k) U)

end
end AdditiveDichotomyRebuild.NativePauliTwoBlockPhysicalPlacement
