import AdditiveDichotomyRebuild.NativePSUThreeWeightedRootMatrices
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! The actual field units provide enough even, nonreciprocal
multiplicative root characters for the rank-one argument. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

/-- Taking even powers of a faithful character makes every weight
fixed by additive inversion. The exponent range excludes reciprocal
pairs even when both indices are equal. -/
theorem exists_psu_three_reciprocal_free_even_weights (F : Type) [Field F] [Fintype F]
    (q : ℕ) (hq : Fintype.card F=q) (hq8 : 8 ≤ q) :
    ∃ η : Fin ((q-2)/4) → MulChar F ℂ,
      (∀ i, η i ≠ 1) ∧ (∀ i, η i (-1)=1) ∧
      Function.Injective η ∧ (∀ i j, η i ≠ (η j)⁻¹) := by
  classical
  let n := q-1
  have hcard : Nat.card Fˣ=n := by rw [Nat.card_eq_fintype_card,Fintype.card_units,hq]
  have hn0 : 0<n := by dsimp [n]; omega
  haveI : NeZero (Nat.card Fˣ) := ⟨hcard.symm ▸ hn0.ne'⟩
  let e : Fˣ ≃* rootsOfUnity (Nat.card Fˣ) ℂ :=
    mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity _).symm
  let ν : Fˣ →* ℂˣ := (rootsOfUnity (Nat.card Fˣ) ℂ).subtype.comp e.toMonoidHom
  have hν : Function.Injective ν := Subtype.val_injective.comp e.injective
  obtain ⟨c,hc⟩ := IsCyclic.exists_generator (α:=Fˣ)
  have hcord : orderOf (ν c)=n :=
    (orderOf_injective ν hν c).trans ((orderOf_eq_card_of_forall_mem_zpowers hc).trans hcard)
  let I := Fin ((q-2)/4)
  let k (i : I) : ℕ := 2*(i.val+1)
  have hk (i : I) : 0<k i ∧ 2*k i<n := by
    have hi := i.isLt
    dsimp [k,n]
    omega
  have hsum (i j : I) : 0<k i+k j ∧ k i+k j<n := by
    have hi := hk i
    have hj := hk j
    omega
  let η (i : I) : MulChar F ℂ := MulChar.ofUnitHom (ν^(k i))
  have hEta (i : I) : (η i).toUnitHom=ν^(k i) := by
    simpa only [η,MulChar.toUnitHom_eq,MulChar.ofUnitHom_eq] using
      MulChar.equivToUnitHom.apply_symm_apply (ν^(k i))
  have hEval (i : I) (t : Fˣ) : (η i).toUnitHom t=(ν t)^(k i) := by
    rw [hEta,MonoidHom.pow_apply]
  have horder : IsOfFinOrder (ν c) := orderOf_pos_iff.mp (hcord ▸ hn0)
  refine ⟨η,?_,?_,?_,?_⟩
  · intro i h
    have he := hEval i c
    rw [h] at he
    have hone : (1 : MulChar F ℂ).toUnitHom c=1 := by
      apply Units.ext
      exact MulChar.one_apply_coe _
    rw [hone] at he
    have hd := orderOf_dvd_of_pow_eq_one he.symm
    rw [hcord] at hd
    exact Nat.not_dvd_of_pos_of_lt (hk i).1 (by have := hk i; omega) hd
  · intro i
    have hp : (ν (-1:Fˣ))^2=1 := by rw [←map_pow,neg_one_sq,map_one]
    have h := hEval i (-1:Fˣ)
    rw [show k i=2*(i.val+1) from rfl,pow_mul,hp,one_pow] at h
    simpa only [MulChar.coe_toUnitHom,Units.val_one,Units.val_neg] using
      congrArg (fun u : ℂˣ => (u:ℂ)) h
  · intro i j h
    have he : (η i).toUnitHom c=(η j).toUnitHom c := by rw [h]
    rw [hEval,hEval] at he
    have hk' := horder.pow_eq_pow_iff_modEq.mp he
    change k i % orderOf (ν c)=k j % orderOf (ν c) at hk'
    have hi : k i<n := by have := hk i; omega
    have hj : k j<n := by have := hk j; omega
    rw [hcord,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hk'
    apply Fin.ext
    dsimp [k] at hk'
    omega
  · intro i j h
    have he : (η i).toUnitHom c=((η j).toUnitHom c)⁻¹ := by
      rw [h]
      apply Units.ext
      simp only [MulChar.coe_toUnitHom,MulChar.inv_apply_eq_inv',Units.val_inv_eq_inv_val]
    rw [hEval,hEval] at he
    have hp : (ν c)^(k i+k j)=1 := by rw [pow_add,he,inv_mul_cancel]
    have hd := orderOf_dvd_of_pow_eq_one hp
    rw [hcord] at hd
    exact Nat.not_dvd_of_pos_of_lt (hsum i j).1 (hsum i j).2 hd

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
