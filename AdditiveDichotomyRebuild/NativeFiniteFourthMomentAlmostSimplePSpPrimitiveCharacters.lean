import Mathlib.NumberTheory.GaussSum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The two scalar characters for prime-field long-root Fourier sums. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open AddChar MulChar
open scoped BigOperators
noncomputable section

/-- Rescaling a line vector by (c) rescales its root parameter by (c^2). -/
def squareParameterCharacter {F : Type} [Field F] (η : MulChar F ℂ) : Fˣ →* ℂˣ :=
  η.toUnitHom.comp (powMonoidHom 2)

/-- A faithful multiplicative character is odd in odd characteristic,
and its square parameter character has order greater than two if
there are at least six nonzero field elements. -/
theorem exists_primitive_root_parameter_character {F : Type} [Field F] [Fintype F]
    (hF : 7 ≤ Fintype.card F) (h2 : (2 : F) ≠ 0) :
    ∃ η : MulChar F ℂ, Function.Injective η.toUnitHom ∧ η ≠ 1 ∧ η (-1) = -1 ∧
      ∃ c : Fˣ, (squareParameterCharacter η c)^2 ≠ 1 := by
  classical
  have hcard : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  let : NeZero (Nat.card Fˣ) := ⟨by rw [hcard]; omega⟩
  let e : Fˣ ≃* rootsOfUnity (Nat.card Fˣ) ℂ :=
    mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity _).symm
  let ν : Fˣ →* ℂˣ := (rootsOfUnity (Nat.card Fˣ) ℂ).subtype.comp e.toMonoidHom
  let η : MulChar F ℂ := MulChar.ofUnitHom ν
  have hη : η.toUnitHom = ν := by
    simpa only [η, MulChar.toUnitHom_eq, MulChar.ofUnitHom_eq] using
      MulChar.equivToUnitHom.apply_symm_apply ν
  have hι : Function.Injective η.toUnitHom := by
    rw [hη]
    exact Subtype.val_injective.comp e.injective
  have hm1 : (-1 : Fˣ) ≠ 1 := by
    intro h
    have he : (-1 : F) = 1 := congrArg Units.val h
    apply h2
    linear_combination -he
  have hne : η (-1) ≠ 1 := by
    intro h
    apply hm1
    apply hι
    apply Units.ext
    rw [MulChar.coe_toUnitHom, Units.coe_neg_one, h, map_one, Units.val_one]
  have hη1 : η ≠ 1 := by
    intro h
    apply hne
    rw [h, ← Units.coe_neg_one]
    exact MulChar.one_apply_coe (-1 : Fˣ)
  have hneg : η (-1) = -1 := by
    have hsq : (η (-1))^2 = (1 : ℂ)^2 := by
      rw [one_pow, ← map_pow]
      norm_num
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hne
  obtain ⟨c,hc⟩ := IsCyclic.exists_generator (α := Fˣ)
  have horder : orderOf c = Fintype.card F - 1 :=
    (orderOf_eq_card_of_forall_mem_zpowers hc).trans hcard
  refine ⟨η,hι,hη1,hneg,c,?_⟩
  intro he
  have hs : η.toUnitHom (c^4) = 1 := by
    change (η.toUnitHom (c^2))^2 = 1 at he
    simpa only [← map_pow, ← pow_mul, show 2 * 2 = 4 by decide] using he
  have hc4 : c^4 = 1 := hι (hs.trans (map_one _).symm)
  have hdiv := orderOf_dvd_of_pow_eq_one hc4
  rw [horder] at hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hdiv
  omega

/-- Fourier values of a faithful multiplicative character are all
distinct, including the zero additive frequency. -/
theorem root_parameter_fourier_injective {F : Type} [Field F] [Fintype F]
    (η : MulChar F ℂ) (hη : Function.Injective η.toUnitHom) (hη1 : η ≠ 1)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    Function.Injective (fun s : F => ∑ t : F, η t * ψ (s*t)) := by
  classical
  let C := gaussSum η ψ
  have hC : C ≠ 0 := gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hη1 hψ
  have hz : (∑ t : F, η t * ψ (0*t)) = 0 := by
    simpa only [zero_mul, map_zero_eq_one, mul_one] using η.sum_eq_zero_of_ne_one hη1
  have hun (s : Fˣ) : (∑ t : F, η t * ψ ((s : F)*t)) = (η s)⁻¹ * C := by
    have he := gaussSum_mulShift_eq η ψ s
    simpa only [C, gaussSum, AddChar.mulShift_apply, MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv, mul_comm (s : F)] using he
  intro s t he
  change (∑ u : F, η u * ψ (s*u)) = ∑ u : F, η u * ψ (t*u) at he
  by_cases hs : s=0
  · subst s
    by_contra ht
    let t' : Fˣ := Units.mk0 t (Ne.symm ht)
    have ht' : (t' : F) = t := rfl
    rw [hz, ← ht', hun] at he
    exact (mul_ne_zero (inv_ne_zero (MulChar.apply_ne_zero_iff.mpr t'.isUnit)) hC) he.symm
  · by_cases ht : t=0
    · subst t
      let s' : Fˣ := Units.mk0 s hs
      have hs' : (s' : F) = s := rfl
      rw [hz, ← hs', hun] at he
      exact (mul_ne_zero (inv_ne_zero (MulChar.apply_ne_zero_iff.mpr s'.isUnit)) hC he).elim
    · let s' : Fˣ := Units.mk0 s hs
      let t' : Fˣ := Units.mk0 t ht
      have hsu : (s' : F) = s := rfl
      have htu : (t' : F) = t := rfl
      rw [← hsu, ← htu, hun, hun] at he
      have hEq : η s' = η t' := inv_injective (mul_right_cancel₀ hC he)
      exact congrArg Units.val (hη (Units.ext (by simpa only [MulChar.coe_toUnitHom] using hEq)))

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
