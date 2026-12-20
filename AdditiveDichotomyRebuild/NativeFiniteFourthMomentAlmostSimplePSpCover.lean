import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUCover
import CFSG.LieType.Steinberg.CentralExt.SpThree

/-! A central cover of the standard simple symplectic model is pulled
back to its standard Sp group. The CFSG central-section theorems for
odd prime fields then give the actual lift homomorphism.
For the perfect layer, this homomorphism is onto with central kernel of
order dividing two. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.Steinberg.CentralExt
open NativeResidualAlmostSimple
open scoped commutatorElement
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

private theorem surjective_of_central_projection {S E Q : Type*}
    [Group S] [Group E] [Group Q] [Group.IsPerfect E]
    (b : S →* E) (f : E →* Q) (hbc : Function.Surjective (f.comp b))
    (hc : f.ker ≤ Subgroup.center E) : Function.Surjective b := by
  have hdec (x : E) : ∃ s : S, ∃ z : E, z ∈ f.ker ∧ x = b s * z := by
    obtain ⟨s, hs⟩ := hbc (f x)
    change f (b s) = f x at hs
    refine ⟨s, (b s)⁻¹ * x, ?_, by simp⟩
    exact MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hs, inv_mul_cancel])
  have hcomm (x y : E) : ⁅x,y⁆ ∈ b.range := by
    obtain ⟨s,z,hz,rfl⟩ := hdec x
    obtain ⟨t,w,hw,rfl⟩ := hdec y
    rw [TorusLift.commutatorElement_mul_central_left (hc hz),
      TorusLift.commutatorElement_mul_central_right (hc hw), ← map_commutatorElement]
    exact ⟨_, rfl⟩
  have hrank : commutator E ≤ b.range := by
    rw [commutator_def, Subgroup.commutator_le]
    exact fun x _ y _ => hcomm x y
  rw [Group.IsPerfect.commutator_eq_top] at hrank
  exact fun x => hrank (Subgroup.mem_top x)

private theorem lift_from_stated_sp {F : Type} [Field F] [Finite F] {a : ℕ}
    (ha : 2 ≤ a) (hF : (3 ≤ a ∧ Nat.card F = 3) ∨ 5 ≤ Nat.card F)
    {E : Type*} [Group E] (f : E →* StatedProj (StatedSp a F))
    (hf : Function.Surjective f) (hc : f.ker ≤ Subgroup.center E) :
    ∃ b : StatedSp a F →* E, f.comp b = QuotientGroup.mk' _ := by
  let S := StatedSp a F
  let q : S →* StatedProj S := QuotientGroup.mk' _
  let D := (q.comp (MonoidHom.fst S E)).eqLocus (f.comp (MonoidHom.snd S E))
  let π : D →* S := (MonoidHom.fst S E).comp D.subtype
  have hπ : Function.Surjective π := by
    intro s
    obtain ⟨e, he⟩ := hf (q s)
    exact ⟨⟨(s,e), he.symm⟩, rfl⟩
  have hπc : π.ker ≤ Subgroup.center D := by
    rintro ⟨⟨s,e⟩, h⟩ hker
    change q s = f e at h
    change s = 1 at hker
    subst s
    have he : e ∈ f.ker := MonoidHom.mem_ker.mpr (by simpa using h.symm)
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply Subtype.ext
    apply Prod.ext
    · change x.val.1 * 1 = 1 * x.val.1
      simp
    · exact Subgroup.mem_center_iff.mp (hc he) x.val.2
  obtain ⟨σ, hσ⟩ : ∃ σ : S →* D, ∀ g, π (σ g) = g := by
    rcases hF with hF | hF
    · exact SpThree.sp_three_exists_section_of_central hF.2 hF.1 hπ hπc
    · exact SpClosed.sp_exists_section_of_central ha hF hπ hπc
  refine ⟨(MonoidHom.snd S E).comp (D.subtype.comp σ), MonoidHom.ext fun s => ?_⟩
  have h : q (π (σ s)) = f (σ s).val.2 := (σ s).property
  rw [hσ] at h
  exact h.symm

/-- The original perfect layer of an actual PSp over a field of odd order
is a quotient of the standard Sp group over the model field. The diagram
commutes with the actual projective projection. -/
theorem psp_actual_odd_field_perfect_lift {G : Type*} [Group G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p f : ℕ} (ha : 2 ≤ a)
    (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f)
    (hsmall : p^f = 3 → 3 ≤ a) (hK : LieModel K .PSp a p f) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = p^f ∧
      ∃ (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
        (b : StatedSp a F →* socleLift A),
        Function.Surjective b ∧
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _ ∧
        b.ker ≤ SymplecticHigher.spScalars a F ∧ Nat.card b.ker ∣ 2 := by
  obtain ⟨-,F,_,_,hF,⟨eF⟩⟩ := hK.statedClassicalModel (by decide)
  let u := e.trans eF
  let π := u.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := u.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker = (socleLiftProjection A).ker := by
    ext x
    exact u.map_eq_one_iff
  have hc : π.ker ≤ Subgroup.center (socleLift A) := by
    rw [hker]
    exact socleLiftProjection_ker_central A
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ p^f := hp3.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hf)
  have hodd : Odd (p^f) := (hp.odd_of_ne_two hp2).pow
  have hF_range : (3 ≤ a ∧ Nat.card F = 3) ∨ 5 ≤ Nat.card F := by
    by_cases he : p^f = 3
    · exact Or.inl ⟨hsmall he, hF.trans he⟩
    · obtain ⟨k,hk⟩ := hodd
      exact Or.inr (by omega)
  obtain ⟨b, hb⟩ := lift_from_stated_sp ha hF_range π hπ hc
  have : Group.IsPerfect (socleLift A) := socleLift_perfect A
  have hbs : Function.Surjective b := surjective_of_central_projection b π
    (hb.symm ▸ QuotientGroup.mk'_surjective _) hc
  have hbk : b.ker ≤ SymplecticHigher.spScalars a F := by
    intro x hx
    have hx' : (π.comp b) x = 1 := by rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
    rw [hb] at hx'
    exact (QuotientGroup.eq_one_iff _).mp hx'
  have hc2 : Nat.card (SymplecticHigher.spScalars a F) = 2 := by
    rw [card_spScalars_eq_gcd F (by omega), hF]
    obtain ⟨k,hk⟩ := hodd
    exact Nat.gcd_eq_left (show 2 ∣ p^f-1 from ⟨k,by omega⟩)
  exact ⟨F, inferInstance, inferInstance, hF, u, b, hbs, hb, hbk,
    hc2 ▸ Subgroup.card_dvd_of_le hbk⟩

/-- The same represented cover over the prime field. -/
theorem psp_actual_odd_prime_perfect_lift {G : Type*} [Group G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 2 ≤ a)
    (hp : p.Prime) (hp2 : p ≠ 2) (hsmall : p = 3 → 3 ≤ a) (hK : LieModel K .PSp a p 1) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = p ∧
      ∃ (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
        (b : StatedSp a F →* socleLift A),
        Function.Surjective b ∧
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _ ∧
        b.ker ≤ SymplecticHigher.spScalars a F ∧ Nat.card b.ker ∣ 2 := by
  obtain ⟨F,hfield,hfinite,hF,hrest⟩ :=
    psp_actual_odd_field_perfect_lift A e ha hp hp2 (f := 1) le_rfl
      (by simpa only [pow_one] using hsmall) hK
  exact ⟨F,hfield,hfinite,by simpa only [pow_one] using hF,hrest⟩

/-- The perfect-layer cover in ranks at least three. -/
theorem psp_higher_actual_odd_prime_perfect_lift {G : Type*} [Group G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a)
    (hp : p.Prime) (hp2 : p ≠ 2) (hK : LieModel K .PSp a p 1) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = p ∧
      ∃ (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
        (b : StatedSp a F →* socleLift A),
        Function.Surjective b ∧
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _ ∧
        b.ker ≤ SymplecticHigher.spScalars a F ∧ Nat.card b.ker ∣ 2 :=
  psp_actual_odd_prime_perfect_lift A e (by omega) hp hp2 (fun _ => ha) hK

/-- The perfect-layer cover in defining prime three or five. -/
theorem psp_higher_actual_perfect_lift {G : Type*} [Group G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a)
    (hp : p = 3 ∨ p = 5) (hK : LieModel K .PSp a p 1) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = p ∧
      ∃ (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
        (b : StatedSp a F →* socleLift A),
        Function.Surjective b ∧
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _ ∧
        b.ker ≤ SymplecticHigher.spScalars a F ∧ Nat.card b.ker ∣ 2 :=
  psp_higher_actual_odd_prime_perfect_lift A e ha (by rcases hp with rfl|rfl <;> decide)
    (by omega) hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
