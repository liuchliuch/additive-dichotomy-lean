import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenWeightDimension

/-! Half of the nontrivial multiplicative characters can be selected
without selecting two reciprocal line characters. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

/-- The literal field units supply the largest elementary family of
pairwise nonreciprocal weights. -/
theorem exists_even_reciprocal_free_root_weights (F : Type) [Field F] [Fintype F] [CharP F 2]
    (q : ℕ) (hq : Fintype.card F=q) (hq4 : 4 ≤ q) (hqeven : Even q) :
    ∃ η : Fin ((q-2)/2) → MulChar F ℂ,
      (∀ i, η i ≠ 1) ∧
      (∀ i, ∃ s : Fˣ, (evenPointCharacter (η i) s)^2 ≠ 1) ∧
      Function.Injective (fun i => evenPointCharacter (η i)) ∧
      (∀ i j, i ≠ j → evenPointCharacter (η i) ≠ (evenPointCharacter (η j))⁻¹) := by
  classical
  let n := q-1
  have hcard : Nat.card Fˣ=n := by rw [Nat.card_eq_fintype_card,Fintype.card_units,hq]
  have hn0 : 0 < n := by dsimp [n]; omega
  have hnOdd : Odd n := by
    dsimp [n]
    exact Nat.Even.sub_odd (by omega : 1≤q) hqeven odd_one
  have hcop : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hnOdd
  haveI : NeZero (Nat.card Fˣ) := ⟨hcard.symm ▸ hn0.ne'⟩
  let e : Fˣ ≃* rootsOfUnity (Nat.card Fˣ) ℂ :=
    mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity _).symm
  let ν : Fˣ →* ℂˣ := (rootsOfUnity (Nat.card Fˣ) ℂ).subtype.comp e.toMonoidHom
  have hν : Function.Injective ν := Subtype.val_injective.comp e.injective
  obtain ⟨c,hc⟩ := IsCyclic.exists_generator (α:=Fˣ)
  have hcord : orderOf (ν c)=n :=
    (orderOf_injective ν hν c).trans ((orderOf_eq_card_of_forall_mem_zpowers hc).trans hcard)
  let I := Fin ((q-2)/2)
  let k (i : I) : ℕ := i.val+1
  have hkb (i : I) : 0<k i ∧ 2*k i<n := by
    dsimp [k,n]
    have := i.isLt
    omega
  have hksum (i j : I) : 0<k i+k j ∧ k i+k j<n := by
    obtain ⟨hi0,hi⟩ := hkb i
    obtain ⟨hj0,hj⟩ := hkb j
    omega
  let η (i : I) : MulChar F ℂ := MulChar.ofUnitHom (ν^(k i))
  have hEval (i : I) : evenPointCharacter (η i) c=(ν c)^(2*k i) := by
    change (η i).toUnitHom (c^2)=(ν c)^(2*k i)
    rw [show (η i).toUnitHom=ν^(k i) from by
      simpa only [η,MulChar.toUnitHom_eq,MulChar.ofUnitHom_eq] using
        MulChar.equivToUnitHom.apply_symm_apply (ν^(k i)),
      MonoidHom.pow_apply,map_pow,←pow_mul]
  have hPowNe (i : I) : (evenPointCharacter (η i) c)^2 ≠ 1 := by
    intro h
    rw [hEval,←pow_mul] at h
    have he := orderOf_dvd_of_pow_eq_one h
    rw [hcord] at he
    have hk' := hcop.dvd_of_dvd_mul_right he
    exact (Nat.not_dvd_of_pos_of_lt
      (Nat.mul_pos (by decide : 0<2) (hkb i).1) (hkb i).2) hk'
  refine ⟨η,?_,fun i => ⟨c,hPowNe i⟩,?_,?_⟩
  · intro i h
    have hs : evenPointCharacter (η i) c=1 := by
      rw [h]
      apply Units.ext
      exact MulChar.one_apply_coe _
    exact hPowNe i (by rw [hs,one_pow])
  · intro i j h
    have h' := DFunLike.congr_fun h c
    rw [hEval,hEval] at h'
    have ho : IsOfFinOrder (ν c) := orderOf_pos_iff.mp (hcord ▸ hn0)
    have he := ho.pow_eq_pow_iff_modEq.mp h'
    change (2*k i) % orderOf (ν c)=(2*k j) % orderOf (ν c) at he
    rw [hcord,Nat.mod_eq_of_lt (hkb i).2,Nat.mod_eq_of_lt (hkb j).2] at he
    apply Fin.ext
    dsimp [k] at he
    omega
  · intro i j _ h
    have he := DFunLike.congr_fun h c
    rw [MonoidHom.inv_apply,hEval,hEval] at he
    have hpow : (ν c)^(2*(k i+k j))=1 := by
      rw [mul_add,pow_add,he,inv_mul_cancel]
    have hdiv := orderOf_dvd_of_pow_eq_one hpow
    rw [hcord] at hdiv
    have hdiv' := hcop.dvd_of_dvd_mul_left hdiv
    exact (Nat.not_dvd_of_pos_of_lt (hksum i j).1 (hksum i j).2) hdiv'

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
