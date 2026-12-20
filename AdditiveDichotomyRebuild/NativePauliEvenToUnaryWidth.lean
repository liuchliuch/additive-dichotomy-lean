import AdditiveDichotomyRebuild.NativePauliEvenToUnaryPhysical
import Mathlib.GroupTheory.Perm.Sign

/-! Instantiate even-to-unary descent on the literal projective parity
sector of the original width group. Its physical permutations are
replaced by generating wire transpositions of support at most two. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NumberConservingTower
open NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- No original matrix entry joins computational labels of different parity. -/
def PreservesPhysicalParity {n : ℕ} (U : QubitMatrix n) : Prop :=
  ∀ y x, weight y % 2 ≠ weight x % 2 → U y x = 0

private theorem parityRestriction_one (n : ℕ) (e : Bit) :
    tensorZParityRestriction e (1 : QubitMatrix n) = 1 := by
  classical
  ext y x
  simp [tensorZParityRestriction, Matrix.one_apply, Subtype.val_inj]

theorem parityRestriction_mul {n : ℕ} {e : Bit} {U V : QubitMatrix n}
    (hU : PreservesPhysicalParity U) :
    tensorZParityRestriction e (U*V) =
      tensorZParityRestriction e U * tensorZParityRestriction e V := by
  classical
  ext y x
  change (∑ z : Bits n, U y.val z * V z x.val) =
    ∑ z : parityLabels n e, U y.val z.val * V z.val x.val
  calc
    (∑ z : Bits n, U y.val z * V z x.val) =
        ∑ z ∈ Finset.univ.filter (fun z : Bits n => weight z % 2 = e.val),
          U y.val z * V z x.val := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : weight z % 2 = e.val
      · simp [hz]
      · have hyz : weight y.val % 2 ≠ weight z % 2 := by rw [y.property]; exact Ne.symm hz
        simp [hz,hU y.val z hyz]
    _ = ∑ z : parityLabels n e, U y.val z.val * V z.val x.val := by
      refine Finset.sum_bij
        (fun z hz => (⟨z,(Finset.mem_filter.mp hz).2⟩ : parityLabels n e)) ?_ ?_ ?_ ?_
      · intros; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro z _; exact ⟨z.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.property⟩,rfl⟩
      · intros; rfl

variable (G : GateLibrary) (n : ℕ) (e : Bit)
variable (hParity : ∀ g : widthGroup G n, PreservesPhysicalParity ((g.val : AmbientGroup n) : QubitMatrix n))

/-- The original physical width representation restricted to either actual
parity sector. Its multiplication law follows from the vanished off-block entries. -/
def parityWidthRepresentation : widthGroup G n →* MatUnit (parityLabels n e) where
  toFun u :=
    { val := tensorZParityRestriction e u.val.val
      inv := tensorZParityRestriction e (u⁻¹).val.val
      val_inv := by
        rw [← parityRestriction_mul (hParity u)]
        change tensorZParityRestriction e (u.val.val * u.val.inv) = 1
        rw [u.val.val_inv,parityRestriction_one]
      inv_val := by
        rw [← parityRestriction_mul (hParity u⁻¹)]
        change tensorZParityRestriction e (u.val.inv * u.val.val) = 1
        rw [u.val.inv_val,parityRestriction_one] }
  map_one' := Units.ext (parityRestriction_one n e)
  map_mul' u v := Units.ext (parityRestriction_mul (hParity u))

/-- The literal projective image of the original width group on the sector. -/
def parityProjectiveWidthGroup : Subgroup (ProjectiveMatrixGroup (parityLabels n e)) :=
  (project.comp (parityWidthRepresentation G n e hParity)).range

private def gateElement (a : GateApplication G n) : widthGroup G n :=
  ⟨nativeGateUnit a,nativeGateUnit_mem_widthGroup a⟩

private def wireElement : Equiv.Perm (Fin n) →* widthGroup G n :=
  (physicalPermutationHom n).codRestrict _ (physicalPermutation_mem_widthGroup G)

/-- A physical wire transposition occupies only the swapped wire positions. -/
def SupportedSectorGenerator.ofSwap (a b : Fin n) : SupportedSectorGenerator n e where
  unit := Unitary.toUnits (parityWirePermutation e (Equiv.swap a b))
  support := {a,b}
  spectator j hj y x hneq := by
    change (parityWirePermutation e (Equiv.swap a b)).val y x = 0
    rw [parityWirePermutation_val]
    change permutationMatrix (wireAction (Equiv.swap a b)) y.val x.val = 0
    have hmem : j ≠ a ∧ j ≠ b := by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hj
    have hne : y.val ≠ wireAction (Equiv.swap a b) x.val := by
      intro h
      apply hneq
      rw [h,wireAction_apply,Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne hmem.1 hmem.2]
    simp [permutationMatrix,hne]

private def sectorGenerators : (GateApplication G n ⊕ (Fin n × Fin n)) → SupportedSectorGenerator n e
  | .inl a => .ofPlacement a (parityWidthRepresentation G n e hParity (gateElement G n a)) rfl
  | .inr ab => .ofSwap n e ab.1 ab.2

private theorem wireRepresentation_eq (σ : Equiv.Perm (Fin n)) :
    parityWidthRepresentation G n e hParity (wireElement G n σ) =
      Unitary.toUnits (parityWirePermutation e σ) := by
  apply Units.ext
  exact (parityWirePermutation_val e σ).symm

private theorem parityGenerators_generate :
    Subgroup.closure (Set.range (fun a => project (sectorGenerators G n e hParity a).unit)) =
      parityProjectiveWidthGroup G n e hParity := by
  let C := Subgroup.closure (Set.range (fun a => project (sectorGenerators G n e hParity a).unit))
  let φ := project.comp (parityWidthRepresentation G n e hParity)
  have hswap (a b : Fin n) : φ (wireElement G n (Equiv.swap a b)) ∈ C := by
    change project (parityWidthRepresentation G n e hParity (wireElement G n (Equiv.swap a b))) ∈ C
    rw [wireRepresentation_eq]
    exact Subgroup.subset_closure ⟨Sum.inr (a,b),rfl⟩
  have hwires (σ : Equiv.Perm (Fin n)) : φ (wireElement G n σ) ∈ C := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => rw [map_one,map_one]; exact C.one_mem
    | swap_mul τ a b _ ht => rw [map_mul,map_mul]; exact C.mul_mem (hswap a b) ht
  change C = φ.range
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,rfl⟩
    cases a with
    | inl a => exact ⟨gateElement G n a,rfl⟩
    | inr ab =>
      refine ⟨wireElement G n (Equiv.swap ab.1 ab.2),?_⟩
      change project (parityWidthRepresentation G n e hParity (wireElement G n (Equiv.swap ab.1 ab.2))) = _
      rw [wireRepresentation_eq]
      rfl
  · let C' := C.comap φ
    have hle : widthGroup G n ≤ C'.map (widthGroup G n).subtype := by
      apply (Subgroup.closure_le _).mpr
      rintro _ (⟨a,rfl⟩ | ⟨σ,rfl⟩)
      · exact ⟨gateElement G n a,Subgroup.subset_closure ⟨Sum.inl a,rfl⟩,rfl⟩
      · exact ⟨wireElement G n σ,hwires σ,rfl⟩
    rintro _ ⟨g,rfl⟩
    obtain ⟨h,hh,he⟩ := hle g.property
    have hEq : h = g := Subtype.ext he
    exact hEq ▸ hh

open NativeExtraspecialPauliFrameBilinear

/-- Original-width form of `lem:pr-even-to-unary` for either parity sector.
All original gate placements and wire permutations are covered. -/
theorem unary_mem_parityProjectiveWidthGroup {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
    [Fact (∀ p : P, p*p = 1)] {d : ℕ} {e : Bit}
    (s : System P (parityLabels (d+1) e))
    (hParity : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (hA : representedPauli s ≤ parityProjectiveWidthGroup G (d+1) e hParity)
    (hC : ((representedPauli s).subgroupOf (parityProjectiveWidthGroup G (d+1) e hParity)).Characteristic)
    (hirr : LabelIrreducible s (parityProjectiveWidthGroup G (d+1) e hParity) hA hC)
    (hlarge : 3 < d+1) (harity : ∀ a : Fin G.size, G.arity a + 1 < d+1)
    (heven : ∀ i j : Fin (d+1), i ≠ j →
      project (sectorZUnit e i * sectorZUnit e j) ∈ representedPauli s)
    (i : Fin (d+1)) : project (sectorZUnit e i) ∈ representedPauli s := by
  refine physical_unary_mem_of_even_products s _ hA hC hirr (sectorGenerators G (d+1) e hParity)
    (parityGenerators_generate G (d+1) e hParity) ?_ heven i
  intro a
  cases a with
  | inl a => exact by simpa [sectorGenerators] using harity a.gate
  | inr ab =>
    change ({ab.1,ab.2} : Finset (Fin (d+1))).card + 1 < d+1
    have h : ({ab.1,ab.2} : Finset (Fin (d+1))).card ≤ 2 := Finset.card_le_two
    omega

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
