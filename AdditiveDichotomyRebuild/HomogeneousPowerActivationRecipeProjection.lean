import AdditiveDichotomyRebuild.HomogeneousPowerActivationRecipeConjugation
import AdditiveDichotomyRebuild.HomogeneousPowerActivationComponentProjection

/-! Computational partial trace as actual pinning and identity reinsertion. -/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics ComputationalSlicing
noncomputable section

theorem range_slicePlacement_iff {n : ℕ} (s : Finset (Fin n)) (w : Fin n) :
    w ∈ Set.range (slicePlacement s) ↔ w ∈ s := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ((s.equivFin).symm i).property
  · intro hw
    refine ⟨s.equivFin ⟨w,hw⟩, ?_⟩
    change ((s.equivFin).symm (s.equivFin ⟨w,hw⟩)).val = w
    rw [Equiv.symm_apply_apply]

theorem sliceState_restrict {n : ℕ} (s : Finset (Fin n)) (z y : Bits n) (i : Fin n) :
    sliceState s z (restrict (slicePlacement s) y) i =
      if i ∈ s then y i else z i := by
  classical
  by_cases hi : i ∈ s
  · simp only [sliceState, dif_pos hi, if_pos hi]
    change y (((s.equivFin).symm (s.equivFin ⟨i,hi⟩)).val) = y i
    rw [Equiv.symm_apply_apply]
  · simp [sliceState, hi]

def allButWire {n : ℕ} (i : Fin n) : Finset (Fin n) := Finset.univ.erase i

theorem allButWire_completion {n : ℕ} (i : Fin n) (b : Bit) (y : Bits n) :
    sliceState (allButWire i) (fun _ => b) (restrict (slicePlacement (allButWire i)) y) =
      Function.update y i b := by
  funext j
  rw [sliceState_restrict]
  by_cases h : j = i
  · subst j
    simp [allButWire]
  · simp [allButWire, h, Function.update_of_ne h]

theorem allButWire_agreeOff {n : ℕ} (i : Fin n) (y x : Bits n) :
    AgreeOff (slicePlacement (allButWire i)) y x ↔ y i = x i := by
  classical
  constructor
  · intro h
    apply h i
    rw [range_slicePlacement_iff]
    simp [allButWire]
  · intro h w hw
    rw [range_slicePlacement_iff] at hw
    have he : w = i := by simpa [allButWire] using hw
    simpa only [he] using h

def wirePin {n : ℕ} (i : Fin n) (b : Bit) (A : QubitMatrix n) : QubitMatrix n :=
  fun y x => if y i = x i then A (Function.update y i b) (Function.update x i b) else 0

theorem wirePin_eq_place_compression {n : ℕ} (i : Fin n) (b : Bit) (A : QubitMatrix n) :
    wirePin i b A =
      place (slicePlacement (allButWire i))
        (computationalSlice A (allButWire i) (fun _ => b)) := by
  ext y x
  simp only [wirePin, place, allButWire_agreeOff, computationalSlice,
    Matrix.submatrix_apply, allButWire_completion]

theorem wireProjectI_eq_pins {n : ℕ} (i : Fin n) (A : QubitMatrix n) :
    wireProjectI i A = (1 / 2 : ℂ) • (wirePin i 0 A + wirePin i 1 A) := by
  ext y x
  simp only [wireProjectI, wirePin, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  split_ifs <;> simp

namespace FiniteControlRecipe

def wirePin {G : GateLibrary} {m n : ℕ} {A : QubitMatrix n}
    (r : FiniteControlRecipe G m A) (i : Fin n) (b : Bit) :
    FiniteControlRecipe G m (HomogeneousPowerActivation.wirePin i b A) :=
  ((r.compress (allButWire i) (fun _ => b)).place
    (slicePlacement (allButWire i))).cast (wirePin_eq_place_compression i b A).symm

def wireProjectI {G : GateLibrary} {m n : ℕ} {A : QubitMatrix n}
    (r : FiniteControlRecipe G m A) (i : Fin n) :
    FiniteControlRecipe G m (HomogeneousPowerActivation.wireProjectI i A) :=
  (scale (1 / 2) (add (r.wirePin i 0) (r.wirePin i 1))).cast
    (by simpa using (wireProjectI_eq_pins i A).symm)

end FiniteControlRecipe
end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
