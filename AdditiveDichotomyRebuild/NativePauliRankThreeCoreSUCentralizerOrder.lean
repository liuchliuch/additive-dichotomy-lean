import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSUNormalizerField

/-! In the invertible binary centralizer the scalar is a field unit, so
its order divides three. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

abbrev suCentralizer (K : Type) [Field K] [Finite K] [CharP K 2] (n : ℕ) :
    Subgroup (BinaryAutomorphism K n) := Subgroup.centralizer (suImage K n)

theorem suCentralizer_card_dvd_three (hK : Fintype.card K = 4) (hn : 4 ≤ n) :
    Nat.card (suCentralizer K n) ∣ 3 := by
  let i : Fin n := ⟨0,by omega⟩
  let e : Fin n → K := Pi.single i 1
  have he : e ≠ 0 := fun h => by simpa [e] using congrFun h i
  let c (f : suCentralizer K n) : K := f.val.toAdd e i
  have hscalar (f : suCentralizer K n) (x : Fin n → K) : f.val.toAdd x = c f • x := by
    obtain ⟨a,ha⟩ := naturalSU_commuting_addMonoidHom_eq_scalar hK hn f.val.toAdd.toAddMonoidHom
      (fun g y => by
        have hh := (Subgroup.mem_centralizer_iff.mp f.property)
          (naturalSUAction K n g) ⟨g,rfl⟩
        exact congrArg (fun k : BinaryAutomorphism K n => k.toAdd y) hh.symm)
    have hc : c f = a := by
      simpa [c,e] using congrFun (ha e) i
    exact hc ▸ ha x
  have hne (f : suCentralizer K n) : c f ≠ 0 := fun h => by
    have hz := hscalar f e
    rw [h,zero_smul,← f.val.toAdd.map_zero] at hz
    exact he (f.val.toAdd.injective hz)
  let ρ : suCentralizer K n →* Kˣ :=
    { toFun := fun f => Units.mk0 (c f) (hne f)
      map_one' := Units.ext (by change e i = 1; simp [e])
      map_mul' := fun f g => Units.ext (by
        change f.val.toAdd (g.val.toAdd e) i = c f * c g
        rw [hscalar f,hscalar g]
        simp [e]) }
  have hρ : Function.Injective ρ := by
    intro f g h
    have hc : c f = c g := congrArg (fun a : Kˣ => (a:K)) h
    apply Subtype.ext
    change f.val.toAdd = g.val.toAdd
    ext x
    rw [hscalar f,hscalar g,hc]
  have hcard : Nat.card Kˣ = 3 := by rw [Nat.card_units,Nat.card_eq_fintype_card,hK]
  exact hcard ▸ Subgroup.card_dvd_of_injective ρ hρ

/-- The centralizer in any actual ambient subgroup has odd order at most
three, by the full binary centralizer divisibility statement. -/
theorem subgroup_suCentralizer_card_dvd_three (hK : Fintype.card K = 4) (hn : 4 ≤ n)
    (Q : Subgroup (BinaryAutomorphism K n)) : Nat.card ((suCentralizer K n).subgroupOf Q) ∣ 3 := by
  let ρ : (suCentralizer K n).subgroupOf Q →* suCentralizer K n :=
    { toFun := fun f => ⟨f.val.val,f.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hρ : Function.Injective ρ := by
    intro f g h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : suCentralizer K n => x.val) h
  exact (Subgroup.card_dvd_of_injective ρ hρ).trans (suCentralizer_card_dvd_three hK hn)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
