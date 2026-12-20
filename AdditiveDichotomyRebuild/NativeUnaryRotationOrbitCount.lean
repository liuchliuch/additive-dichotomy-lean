import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.IntervalCases

/-! Orbital incidence count for finite projective rotation groups. -/
namespace AdditiveDichotomyRebuild.NativeUnaryRotationOrbitCount

open MulAction
open scoped BigOperators

noncomputable section

variable (G X : Type*) [Group G] [MulAction G X]

/-- Points with a nonidentity element in their stabilizer. -/
def Exceptional := {x : X // ∃ g : G, g ≠ 1 ∧ g • x = x}

instance exceptionalMulAction : MulAction G (Exceptional G X) where
  smul a x := ⟨a • x.val, by
    obtain ⟨g,hg,hx⟩ := x.property
    refine ⟨a * g * a⁻¹,?_,?_⟩
    · intro h
      apply hg
      have h' := congrArg (fun b : G => a⁻¹ * b * a) h
      simpa [mul_assoc] using h'
    · rw [mul_smul, inv_smul_smul, mul_smul, hx]⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul a b x := Subtype.ext (mul_smul a b x.val)

private def exceptionalFixedEquiv (g : G) (hg : g ≠ 1) :
    fixedBy (Exceptional G X) g ≃ fixedBy X g where
  toFun z := ⟨z.val.val, congrArg (fun x : Exceptional G X => x.val) z.property⟩
  invFun z := ⟨⟨z.val,⟨g,hg,z.property⟩⟩, Subtype.ext z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Finite G]

/-- The exceptional points are finite even when the full projective line is infinite. -/
theorem finite_exceptional
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2) : Finite (Exceptional G X) := by
  let (g : {g : G // g ≠ 1}) : Finite (fixedBy X g.val) :=
    Nat.finite_of_card_ne_zero ((hfix g.val g.property).trans_ne (by decide))
  let f : (Σ g : {g : G // g ≠ 1}, fixedBy X g.val) → Exceptional G X :=
    fun ⟨g,x⟩ => ⟨x.val,⟨g.val,g.property,x.property⟩⟩
  apply Finite.of_surjective f
  rintro ⟨x,⟨g,hg,hx⟩⟩
  exact ⟨⟨⟨g,hg⟩,⟨x,hx⟩⟩,rfl⟩

private theorem exceptional_stabilizer_card (x : Exceptional G X)
    (hcyc : ∀ x : X, IsCyclic (stabilizer G x)) (horder : ∀ g : G, orderOf g ≤ 3) :
    Nat.card (stabilizer G x) = 2 ∨ Nat.card (stabilizer G x) = 3 := by
  have he : stabilizer G x = stabilizer G x.val := by
    ext g
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [he]
  let U := stabilizer G x.val
  let : IsCyclic U := hcyc x.val
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := U)
  have hle : Nat.card U ≤ 3 := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hg, ← Subgroup.orderOf_coe]
    exact horder g.val
  have hp : 1 < Nat.card U := by
    obtain ⟨g,hg,hx⟩ := x.property
    have hn : U ≠ ⊥ := fun h => hg (Subgroup.mem_bot.mp (h ▸ hx))
    have hpos : 0 < Nat.card U := Nat.card_pos
    by_contra! hc
    exact hn (Subgroup.card_eq_one.mp (by omega))
  change Nat.card U = 2 ∨ Nat.card U = 3
  omega

/-- Double counting gives the exact orbit equation, with one contribution
per exceptional orbit having stabilizer order two or three. -/
theorem rotation_orbit_count
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (hcyc : ∀ x : X, IsCyclic (stabilizer G x)) (horder : ∀ g : G, orderOf g ≤ 3) :
    ∃ s₂ s₃ : ℕ, 12 * (Nat.card G - 1) = Nat.card G * (3*s₂ + 4*s₃) := by
  classical
  let E := Exceptional G X
  let : Fintype G := Fintype.ofFinite G
  let : Finite E := finite_exceptional G X hfix
  let : Fintype E := Fintype.ofFinite E
  let O := Quotient (orbitRel G E)
  let : Fintype O := Fintype.ofFinite O
  let (g : G) : Fintype (fixedBy E g) := Fintype.ofFinite _
  let n := Fintype.card G
  let cardFixed (g : G) := Fintype.card (fixedBy E g)
  have hf2 (g : G) (hg : g ≠ 1) : cardFixed g = 2 := by
    change Fintype.card (fixedBy E g) = 2
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (exceptionalFixedEquiv G X g hg)]
    exact hfix g hg
  have hf1 : cardFixed 1 = Fintype.card E := by
    let e : fixedBy E (1 : G) ≃ E :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x,one_smul G x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr e
  have hNonid : (∑ g ∈ Finset.univ.erase (1 : G), cardFixed g) = 2 * (n-1) := by
    calc
      _ = ∑ _g ∈ Finset.univ.erase (1 : G), (2 : ℕ) :=
        Finset.sum_congr rfl fun g hg => hf2 g (Finset.mem_erase.mp hg).1
      _ = _ := by simp [n,Nat.mul_comm]
  have hBurn : Fintype.card E + 2*(n-1) = Fintype.card O * n := by
    have h := sum_card_fixedBy_eq_card_orbits_mul_card_group G E
    change (∑ g : G, cardFixed g) = Fintype.card O * n at h
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : G)), hNonid, hf1, add_comm] at h
    exact h
  let (ω : O) : Fintype (orbit G ω.out) := Fintype.ofFinite _
  let (ω : O) : Fintype (stabilizer G ω.out) := Fintype.ofFinite _
  let a (ω : O) := Fintype.card (orbit G ω.out)
  let k (ω : O) := Fintype.card (stabilizer G ω.out)
  let w (ω : O) := (if k ω = 2 then 3 else 0) + (if k ω = 3 then 4 else 0)
  let s₂ := (Finset.univ.filter (fun ω : O => k ω = 2)).card
  let s₃ := (Finset.univ.filter (fun ω : O => k ω = 3)).card
  have hk (ω : O) : k ω = 2 ∨ k ω = 3 := by
    simpa only [k,Nat.card_eq_fintype_card] using
      exceptional_stabilizer_card G X ω.out hcyc horder
  have ha : (∑ ω : O, a ω) = Fintype.card E := by
    rw [Fintype.card_congr (selfEquivSigmaOrbits G E), Fintype.card_sigma]
  have hw : (∑ ω : O, w ω) = 3*s₂ + 4*s₃ := by
    simp only [w, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change s₂*3 + s₃*4 = _
    ac_rfl
  have hEach (ω : O) : 6*a ω + n*w ω = 6*n := by
    have h := card_orbit_mul_card_stabilizer_eq_card_group (G := G) ω.out
    change a ω * k ω = n at h
    rcases hk ω with he | he <;> rw [he] at h <;> simp only [w,he] <;> norm_num <;> omega
  have hWeighted : 6 * Fintype.card E + n * (3*s₂ + 4*s₃) = 6*(Fintype.card O * n) := by
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset O)) rfl (fun ω _ => hEach ω)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, ha, hw] at h
    exact h.trans (by ac_rfl)
  refine ⟨s₂,s₃,?_⟩
  rw [Nat.card_eq_fintype_card]
  change 12*(n-1) = n * (3*s₂ + 4*s₃)
  omega

/-- The exact two-fixed-point count forces the six possible group orders. -/
theorem rotation_card_choices
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (hcyc : ∀ x : X, IsCyclic (stabilizer G x)) (horder : ∀ g : G, orderOf g ≤ 3) :
    Nat.card G ∈ ({1,2,3,4,6,12} : Finset ℕ) := by
  obtain ⟨s₂,s₃,h⟩ := rotation_orbit_count G X hfix hcyc horder
  generalize hn : Nat.card G = n at h ⊢
  have hpos : 0 < n := hn ▸ Nat.card_pos
  have hd : n ∣ 12 := by
    have hdiv : n ∣ 12*(n-1) := ⟨_,h⟩
    have ht := Nat.dvd_sub (dvd_mul_left n 12) hdiv
    rwa [show 12*n - 12*(n-1) = 12 by omega] at ht
  have hle : n ≤ 12 := Nat.le_of_dvd (by decide) hd
  interval_cases n <;> simp_all

end
end AdditiveDichotomyRebuild.NativeUnaryRotationOrbitCount
