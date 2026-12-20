import AdditiveDichotomyRebuild.NativeTetrahedralPlacement
import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLocalAlgebras

/-! At width four there are twenty-two fixed Pauli orbits. The fifteen
with a spectator are the placed three-wire orbit matrices. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics PauliSamplingCoordinates
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def fourRepresentative : Fin 22 → Label 4 :=
  ![![0,0,0,0],
    ![0,0,1,1], ![0,1,0,1], ![0,1,1,0], ![1,0,0,1], ![1,0,1,0], ![1,1,0,0],
    ![0,1,2,3], ![0,1,3,2], ![1,0,2,3], ![1,0,3,2], ![1,2,0,3], ![1,2,3,0],
    ![1,3,0,2], ![1,3,2,0], ![1,1,1,1], ![1,1,2,2], ![1,1,3,3], ![1,2,1,2],
    ![1,2,2,1], ![1,3,1,3], ![1,3,3,1]]

def fourOrbit (i : Fin 22) : Finset (Label 4) :=
  {fourRepresentative i, labelCycle 4 (fourRepresentative i),
    labelCycle 4 (labelCycle 4 (fourRepresentative i))}

def fourOrbitMatrix (i : Fin 22) : QubitMatrix 4 := ∑ p ∈ fourOrbit i, pauli p

private def fourAdmissible (p : Label 4) : Prop := labelSign 1 p = 1 ∧ labelSign 3 p = 1

private instance (p : Label 4) : Decidable (fourAdmissible p) :=
  inferInstanceAs (Decidable (labelSign 1 p = 1 ∧ labelSign 3 p = 1))

private def orbitIndices (p : Label 4) : Finset (Fin 22) :=
  Finset.univ.filter (fun i => p ∈ fourOrbit i)

private theorem orbitIndices_card (p : Label 4) :
    (orbitIndices p).card = if fourAdmissible p then 1 else 0 := by
  have h : ∀ q : Label 4, (orbitIndices q).card = if fourAdmissible q then 1 else 0 := by
    decide +kernel
  exact h p

private theorem coordinate_fourOrbitMatrix (i : Fin 22) (p : Label 4) :
    (physicalBasis 4).repr (fourOrbitMatrix i) p = if p ∈ fourOrbit i then 1 else 0 := by
  simpa only [one_smul, fourOrbitMatrix] using
    coordinate_sum_pauli (fourOrbit i) (fun _ => 1) p

private theorem coordinate_eq_of_mem_fourOrbit {A : QubitMatrix 4}
    (hA : Fixed A) {i : Fin 22} {p : Label 4} (hp : p ∈ fourOrbit i) :
    (physicalBasis 4).repr A (fourRepresentative i) = (physicalBasis 4).repr A p := by
  simp only [fourOrbit, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · rfl
  · exact rotation_coordinate hA.2.2 _
  · exact (rotation_coordinate hA.2.2 _).trans (rotation_coordinate hA.2.2 _)

theorem fixed_four_expansion (A : QubitMatrix 4) (hA : Fixed A) :
    A = ∑ i, (physicalBasis 4).repr A (fourRepresentative i) • fourOrbitMatrix i := by
  classical
  apply (physicalBasis 4).repr.injective
  ext p
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    coordinate_fourOrbitMatrix, smul_eq_mul]
  have hmem (i : Fin 22) : i ∈ orbitIndices p ↔ p ∈ fourOrbit i := by simp [orbitIndices]
  by_cases hp : fourAdmissible p
  · have hcard : (orbitIndices p).card = 1 := by rw [orbitIndices_card, ite_eq_left hp]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    have he (j : Fin 22) : p ∈ fourOrbit j ↔ j = i := by
      rw [← hmem, hi, Finset.mem_singleton]
    have hpi : p ∈ fourOrbit i := (he i).mpr rfl
    rw [Finset.sum_eq_single i]
    · simpa only [hpi, ite_true, mul_one] using (coordinate_eq_of_mem_fourOrbit hA hpi).symm
    · intro j _ hj
      simp [(he j).not.mpr hj]
    · simp
  · have hcard : orbitIndices p = ∅ := by
      rw [← Finset.card_eq_zero, orbitIndices_card, ite_eq_right hp]
    rw [coordinate_zero_of_bad_sign hA p hp]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi : p ∉ fourOrbit i := by simp [← hmem, hcard]
    simp only [ite_eq_right hi, mul_zero]

def firstFourCubicPorts : Placement 3 4 := leadingPlacement 3 1

private def omitWire : Fin 15 → Fin 4 := ![3,0,0,0,1,1,2,0,0,1,1,2,3,2,3]

private def localOrbitIndex : Fin 15 → Fin 6 := ![0,1,2,3,2,3,3,4,5,4,5,4,4,5,5]

private def retainWires (i : Fin 15) : Placement 3 4 := (omitWire i).succAboveEmb

private def initialIndex (i : Fin 15) : Fin 22 := Fin.castLE (by decide) i

private theorem extend_representative (i : Fin 15) :
    extendLabel (retainWires i) (representative (localOrbitIndex i)) =
      fourRepresentative (initialIndex i) := by
  have hin : ∀ (j : Fin 15) (k : Fin 3),
      fourRepresentative (initialIndex j) (retainWires j k) = representative (localOrbitIndex j) k :=
    by decide
  have hout : ∀ j : Fin 15, fourRepresentative (initialIndex j) (omitWire j) = 0 := by decide
  have hs : fourRepresentative (initialIndex i) ∈ supportedLabels (Set.range (retainWires i)) := by
    intro j hj
    change j ∉ Set.range (omitWire i).succAbove at hj
    rw [Fin.range_succAbove] at hj
    have he : j = omitWire i := by simpa using hj
    rw [he, hout]
  have he : fourRepresentative (initialIndex i) ∘ retainWires i =
      representative (localOrbitIndex i) := funext (hin i)
  rw [← he, extendLabel_restrict _ _ hs]

private theorem extendLabel_cycle {k n : ℕ} (q : Placement k n) (p : Label k) :
    extendLabel q (labelCycle k p) = labelCycle n (extendLabel q p) := by
  have hzero : axisCycle 0 = 0 := by decide
  funext i
  by_cases hi : i ∈ Set.range q
  · obtain ⟨j, rfl⟩ := hi
    change extendLabel q (labelCycle k p) (q j) = axisCycle (extendLabel q p (q j))
    simp only [extendLabel_on]
    rfl
  · change extendLabel q (labelCycle k p) i = axisCycle (extendLabel q p i)
    rw [extendLabel_off q _ _ hi, extendLabel_off q _ _ hi, hzero]

private def labelEmbedding {k n : ℕ} (q : Placement k n) : Label k ↪ Label n where
  toFun := extendLabel q
  inj' p r h := by
    funext i
    simpa only [extendLabel_on] using congrFun h (q i)

private theorem placed_orbit_eq_four (i : Fin 15) :
    place (retainWires i) (orbitMatrix (localOrbitIndex i)) = fourOrbitMatrix (initialIndex i) := by
  classical
  let q := retainWires i
  let e := labelEmbedding q
  let l := representative (localOrbitIndex i)
  change placementLinear q (∑ p ∈ labelOrbit l, pauli p) =
    ∑ p ∈ fourOrbit (initialIndex i), pauli p
  rw [map_sum]
  have hm : (labelOrbit l).map e = fourOrbit (initialIndex i) := by
    simp only [labelOrbit, fourOrbit, Finset.map_insert, Finset.map_singleton]
    change {extendLabel q l, extendLabel q (labelCycle 3 l),
      extendLabel q (labelCycle 3 (labelCycle 3 l))} = _
    simp only [extendLabel_cycle, q, l, extend_representative]
  rw [← hm, Finset.sum_map]
  exact Finset.sum_congr rfl (fun b _ => place_pauli q b)

theorem lower_fourOrbit_mem (p : Placement 3 4) (i : Fin 22) (hi : i.val < 15) :
    fourOrbitMatrix i ∈ generatedOn p := by
  let j : Fin 15 := ⟨i.val, hi⟩
  have hj : initialIndex j = i := Fin.ext rfl
  rw [← hj, ← placed_orbit_eq_four]
  exact placed_three_mem_generatedOn p _ (fixed_orbitMatrix _)

end
end AdditiveDichotomyRebuild.NativeTetrahedral
