import AdditiveDichotomyRebuild.NativePauliEvenToUnaryWidth
import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLocalAlgebras

/-! Restriction to either original parity sector detects every parity
preserving matrix supported on a fixed proper set of physical wires. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics NumberConservingTower NativeParityTranspositionTrace
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open scoped BigOperators

noncomputable section

private theorem flipWire_parity {n : ℕ} (i : Fin n) (x : Bits n) :
    weight (flipWire i x) % 2 = 1 - weight x % 2 := by
  have hs : (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, ((flipWire i x) j).val) =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, (x j).val := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [flipWire, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  unfold weight
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (fun j => (x j).val) (Finset.mem_univ i), hs]
  have hb : ((flipWire i x) i).val + (x i).val = 1 := by
    simp only [flipWire, Function.update_self]
    generalize x i = b
    fin_cases b <;> decide
  omega

private theorem place_flipWire_off {k n : ℕ} (p : Placement k n) (U : QubitMatrix k)
    {i : Fin n} (hi : i ∉ Set.range p) (y x : Bits n) :
    place p U (flipWire i y) (flipWire i x) = place p U y x := by
  classical
  have hr (z : Bits n) : restrict p (flipWire i z) = restrict p z := by
    funext j
    exact Function.update_of_ne (show p j ≠ i from fun h => hi ⟨j,h⟩) _ _
  have hoff : AgreeOff p (flipWire i y) (flipWire i x) ↔ AgreeOff p y x := by
    have hbit (j : Fin n) : flipWire i y j = flipWire i x j ↔ y j = x j := by
      by_cases h : j = i
      · subst j
        simp only [flipWire, Function.update_self]
        exact ⟨fun h => by simpa only [flipBit_flipBit] using congrArg flipBit h,
          congrArg flipBit⟩
      · simp [flipWire, Function.update_of_ne h]
    exact ⟨fun h j hj => (hbit j).mp (h j hj), fun h j hj => (hbit j).mpr (h j hj)⟩
  simp only [place, hoff, hr]

private theorem restrict_eq_of_placed {k n : ℕ} (p : Placement k n) (U V : QubitMatrix k)
    {i : Fin n} (hi : i ∉ Set.range p) (e : Bit)
    (hU : PreservesPhysicalParity (place p U)) (hV : PreservesPhysicalParity (place p V))
    (h : tensorZParityRestriction e (place p U) = tensorZParityRestriction e (place p V)) :
    place p U = place p V := by
  ext y x
  by_cases hpar : weight y % 2 = weight x % 2
  · by_cases hx : weight x % 2 = e.val
    · exact congrFun (congrFun h ⟨y,hpar.trans hx⟩) ⟨x,hx⟩
    · have hxe : weight (flipWire i x) % 2 = e.val := by
        rw [flipWire_parity]
        have hx2 := Nat.mod_lt (weight x) (by decide : 0 < 2)
        have he := e.isLt
        omega
      have hye : weight (flipWire i y) % 2 = e.val := by
        rwa [flipWire_parity,hpar,← flipWire_parity]
      have heq : place p U (flipWire i y) (flipWire i x) =
          place p V (flipWire i y) (flipWire i x) :=
        congrFun (congrFun h ⟨flipWire i y,hye⟩) ⟨flipWire i x,hxe⟩
      simpa only [place_flipWire_off p _ hi] using heq
  · rw [hU y x hpar,hV y x hpar]

/-- Restriction to one parity sector is faithful on the literal local
matrix algebra on a proper physical support. -/
theorem parityRestriction_injective_on_localSpace {n : ℕ} (S : Finset (Fin n))
    {i : Fin n} (hi : i ∉ S) (e : Bit) {A B : QubitMatrix n}
    (hA : A ∈ localSpace (S : Set (Fin n))) (hB : B ∈ localSpace (S : Set (Fin n)))
    (hAp : PreservesPhysicalParity A) (hBp : PreservesPhysicalParity B)
    (h : tensorZParityRestriction e A = tensorZParityRestriction e B) : A = B := by
  rw [← supportPlacement_range S,localSpace_range_placement] at hA hB
  obtain ⟨U,rfl⟩ := hA
  obtain ⟨V,rfl⟩ := hB
  exact restrict_eq_of_placed (supportPlacement S) U V (by simpa using hi) e hAp hBp h

theorem PreservesPhysicalParity.mul {n : ℕ} {A B : QubitMatrix n}
    (hA : PreservesPhysicalParity A) (hB : PreservesPhysicalParity B) :
    PreservesPhysicalParity (A * B) := by
  intro y x hyx
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hyz : weight y % 2 = weight z % 2
  · rw [hB z x (fun h => hyx (hyz.trans h)),mul_zero]
  · rw [hA y z hyz,zero_mul]

/-- Commutation and anticommutation lift from either sector provided the
union of the two supports is proper. The scalar statement also covers
any proportionality of the two products. -/
theorem mul_eq_smul_mul_of_parityRestriction {n : ℕ} (S T : Finset (Fin n))
    {i : Fin n} (hi : i ∉ S ∪ T) (e : Bit) {A B : QubitMatrix n} (c : ℂ)
    (hA : A ∈ localSpace (S : Set (Fin n))) (hB : B ∈ localSpace (T : Set (Fin n)))
    (hAp : PreservesPhysicalParity A) (hBp : PreservesPhysicalParity B)
    (h : tensorZParityRestriction e A * tensorZParityRestriction e B =
      c • (tensorZParityRestriction e B * tensorZParityRestriction e A)) :
    A * B = c • (B * A) := by
  have hAS : A ∈ localSpace ((S ∪ T : Finset (Fin n)) : Set (Fin n)) :=
    localSpace_mono (fun _ hx => Finset.mem_union_left T hx) hA
  have hBS : B ∈ localSpace ((S ∪ T : Finset (Fin n)) : Set (Fin n)) :=
    localSpace_mono (fun _ hx => Finset.mem_union_right S hx) hB
  apply parityRestriction_injective_on_localSpace (S ∪ T) hi e
      (localSpace_mul_mem _ hAS hBS)
      ((localSpace _).smul_mem c (localSpace_mul_mem _ hBS hAS)) (hAp.mul hBp)
  · intro y x hyx
    rw [Matrix.smul_apply,(hBp.mul hAp) y x hyx,smul_zero]
  · rw [parityRestriction_mul hAp]
    change _ = c • tensorZParityRestriction e (B * A)
    rwa [parityRestriction_mul hBp]

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
