import AdditiveDichotomyRebuild.NativePauliRankThreeCorePrimeConjugationKernel
import AdditiveDichotomyRebuild.NativeBinaryQuadraticLevels

/-! A subgroup of order three acting freely on nonzero labels cannot
preserve a split quadratic form of odd half-rank. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open NativeBinaryGLCocycle NativeBinaryQuadraticLevels
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The actual conjugation action on the binary core is faithful in the
split odd-rank branch. The nonsingular level cardinality excludes the
only possible nontrivial kernel. -/
theorem split_odd_rank_conjugation_faithful_of_kernel_card_dvd_three
    {d : ℕ} (hd : 2 ≤ d) (hOdd : Odd d)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (N : Subgroup Q) [N.Normal]
    (hker : let C := (MulAut.conjNormal (H := N)).ker
      Nat.card C ∣ 3 ∧ ∀ z : C, (∃ v : HyperbolicSpace d, v ≠ 0 ∧ z.val.val v = v) → z = 1) :
    Function.Injective (MulAut.conjNormal (H := N)) := by
  classical
  let C := (MulAut.conjNormal (H := N)).ker
  have hC : Nat.card C ∣ 3 := hker.1
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rcases (Nat.dvd_prime Nat.prime_three).mp hC with hc | hc
  · exact Subgroup.card_eq_one.mp hc
  exfalso
  let : Finite (HyperbolicSpace d) := Module.finite_of_finite (ZMod 2)
  let : Finite C := Finite.of_injective (fun z : C => (z.val.val : HyperbolicSpace d → HyperbolicSpace d))
    (fun _ _ h => Subtype.ext (Subtype.ext (LinearEquiv.ext (congrFun h))))
  let S := {v : HyperbolicSpace d // A v ≠ 0}
  let : MulAction C S :=
    { smul := fun z v => ⟨z.val.val v.val,by
        rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO z.val.property)]
        exact v.property⟩
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by rw [hc]; decide)
  obtain ⟨z,hz⟩ := exists_ne (1:C)
  have hempty : IsEmpty (MulAction.fixedPoints C S) := ⟨fun x => by
    have h := congrArg Subtype.val (x.property z)
    exact hz (hker.2 z ⟨x.val.val,fun be => x.val.property (be ▸ map_zero A),h⟩)⟩
  let : IsEmpty (MulAction.fixedPoints C S) := hempty
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hCg : IsPGroup 3 C := IsPGroup.of_card_dvd_pow (n := 1) (by rwa [pow_one])
  have hmod := hCg.card_modEq_card_fixedPoints S
  rw [Nat.card_of_isEmpty (α := MulAction.fixedPoints C S)] at hmod
  have hdiv : 3 ∣ Nat.card S := Nat.modEq_zero_iff_dvd.mp hmod
  let E : S ≃ ↥(nonsingular A) := Equiv.subtypeEquiv (Equiv.refl _) (fun x => by
    simp [nonsingular])
  have hd' : d-1+1 = d := by omega
  have hStd : IsStdSpace true A (d-1+1) := by rwa [hd']
  have hZ : ((nonsingular A).card : ZMod 3) = 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    rwa [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe] at hdiv
  have hE : Even (d-1) := by
    obtain ⟨a,ha⟩ := hOdd
    exact ⟨a,by omega⟩
  have hO' : Odd (2*(d-1)+1) := ⟨d-1,rfl⟩
  have h1 : (2 : ZMod 3)^(2*(d-1)+1) = -1 := by
    rw [show (2 : ZMod 3) = -1 by decide,hO'.neg_one_pow]
  have h2 : (2 : ZMod 3)^(d-1) = 1 := by
    rw [show (2 : ZMod 3) = -1 by decide,hE.neg_one_pow]
  have he := congrArg (fun x : ℤ => (x : ZMod 3)) (level_cardinalities hStd).2
  simp only [ite_true,Int.cast_natCast,Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at he
  rw [hZ,h1,h2] at he
  exact (by decide : (0 : ZMod 3) ≠ (-1)-1) he

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
