import AdditiveDichotomyRebuild.NativeParityPhysicalPauliSigns
import AdditiveDichotomyRebuild.PauliNormalForm

/-! Actual bounded-support rays in the original parity sector have fixed
binary translations as soon as all original single-wire Z rays are present. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics NativeParityTranspositionTrace PauliNormalForm NumberConservingTower
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeExtraspecialOperatorBasis
open GlobalCommonDiagonal

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem unaryZ_mem_localSpace {n : ℕ} (j : Fin n) :
    zPauli j ∈ localSpace (({j} : Finset (Fin n)) : Set (Fin n)) := by
  have hr : Set.range (singlePort j) = (({j} : Finset (Fin n)) : Set (Fin n)) := by
    ext i
    change (∃ _ : Fin 1, j = i) ↔ i ∈ ({j} : Finset (Fin n))
    simp [eq_comm]
  rw [← hr,localSpace_range_placement,← siteOperator_pauliZ,siteOperator_eq_place]
  exact ⟨_,rfl⟩

theorem unaryZ_preserves_parity {n : ℕ} (j : Fin n) : PreservesPhysicalParity (zPauli j) := by
  intro y x h
  have hne : y ≠ x := fun he => h (congrArg (fun z : Bits n => weight z % 2) he)
  simp [zPauli,hne]

/-- Signed commutation with all the actual (Z_i)'s forces the same bit
translation on every computational input. -/
theorem exists_translation_of_unaryZ_signs {n : ℕ} (A : QubitMatrix n)
    (h : ∀ i : Fin n, ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ A * zPauli i = c • (zPauli i * A)) :
    ∃ a : Bits n, ∀ y x, y ≠ xorBits a x → A y x = 0 := by
  classical
  choose c hc he using h
  let a : Bits n := fun i => if c i = 1 then 0 else 1
  refine ⟨a,fun y x hne => ?_⟩
  by_contra hz
  apply hne
  funext i
  have hm := congrArg (fun B : QubitMatrix n => B y x) (he i)
  simp only [Matrix.smul_apply,smul_eq_mul,mul_zPauli_apply,zPauli_mul_apply] at hm
  have hcanc : (if x i = 0 then (1 : ℂ) else -1) =
      c i * (if y i = 0 then 1 else -1) := by
    apply mul_left_cancel₀ hz
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hm
  rcases hc i with hs | hs
  · rcases bit_eq_zero_or_one (x i) with hx | hx <;>
      rcases bit_eq_zero_or_one (y i) with hy | hy <;>
      norm_num [hx,hy,hs] at hcanc <;>
      norm_num [hx,hy,hs,a,xorBits,xorBit,flipBit]
  · rcases bit_eq_zero_or_one (x i) with hx | hx <;>
      rcases bit_eq_zero_or_one (y i) with hy | hy <;>
      norm_num [hx,hy,hs] at hcanc <;>
      norm_num [hx,hy,hs,a,xorBits,xorBit,flipBit]

/-- The first physical reconstruction step in the one-axis sector:
any localized operator giving a Pauli ray acts by a fixed translation. -/
theorem exists_translation_of_sectorPauli {P : Type*} [CommGroup P] [Fintype P]
    [DecidableEq P] [Fact (∀ p : P, p*p=1)] {n : ℕ} {e : Bit}
    [Nonempty (parityLabels n e)] (s : System P (parityLabels n e))
    (S : Finset (Fin n)) (hsmall : S.card + 1 < n)
    (A : QubitMatrix n) (hA : A ∈ localSpace (S : Set (Fin n)))
    (hAp : PreservesPhysicalParity A)
    (U : MatUnit (parityLabels n e)) (hU : (U : Mat (parityLabels n e)) = tensorZParityRestriction e A)
    (hu : project U ∈ representedPauli s)
    (hz : ∀ j : Fin n, project (sectorZUnit e j) ∈ representedPauli s) :
    ∃ a : Bits n, ∀ y x, y ≠ xorBits a x → A y x = 0 := by
  apply exists_translation_of_unaryZ_signs
  intro j
  have hcard : (S ∪ {j}).card < (Finset.univ : Finset (Fin n)).card := by
    have h := Finset.card_union_le S {j}
    simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at *
    omega
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact physical_signed_commutation_of_sectorPaulis s S {j} hi hA
    (unaryZ_mem_localSpace j) hAp (unaryZ_preserves_parity j) U (sectorZUnit e j) hU
    (sectorZUnit_val e j) hu (hz j)

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
