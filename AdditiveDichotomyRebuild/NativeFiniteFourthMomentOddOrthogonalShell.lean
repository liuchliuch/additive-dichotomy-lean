import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalWeights

/-! Two orthogonal hyperbolic pairs give two disjoint patches of
nonzero vectors on any prescribed quadratic level. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalShell

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open NativeFiniteFourthMomentEvenOrthogonalWeights

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K W : Type} [Field K] [Finite K] [AddCommGroup W]
  [Module K W] [FiniteDimensional K W]

/-- Every level of a finite quadratic space containing two orthogonal
hyperbolic pairs has the displayed family of distinct nonzero vectors. -/
theorem exists_nonzero_orthogonal_level_embedding
    {Q : QuadraticForm K W} (L : HypPair Q) {L' : HypPair Q}
    (hLL' : L.Orth L') (r : K) :
    ∃ f : Fin ((Nat.card K-1)*(Nat.card K+1)*Nat.card K^(finrank K W-3)) ↪ W,
      ∀ i, f i ≠ 0 ∧ Q (f i) = r := by
  classical
  let T := Q.restrict L.perp
  let N := L'.restrict (HypPair.mem_perp.mpr ⟨hLL'.ee,hLL'.fe⟩)
    (HypPair.mem_perp.mpr ⟨hLL'.ef,hLL'.ff⟩)
  letI : Finite L.perp := Module.finite_of_finite K
  letI : Finite N.perp := Module.finite_of_finite K
  let I₁ := Kˣ × L.perp
  let I₂ := K × (Kˣ × N.perp)
  let u : I₁ → W := levelPatch Q L r
  let v : I₂ → W := fun z => z.1 • L.f + (levelPatch T N r z.2 : L.perp)
  have hvₑ (z : I₂) : polar Q L.e (v z) = z.1 := by
    change polar Q L.e (z.1 • L.f + (levelPatch T N r z.2 : L.perp)) = _
    rw [polar_add_right,polar_smul_right_eq,L.polar_ef,mul_one,
      (HypPair.mem_perp.mp (levelPatch T N r z.2).property).1,add_zero]
  have hvf (z : I₂) : polar Q L.f (v z) = 0 := by
    change polar Q L.f (z.1 • L.f + (levelPatch T N r z.2 : L.perp)) = _
    rw [polar_add_right,polar_smul_right_eq,L.polar_ff,mul_zero,
      (HypPair.mem_perp.mp (levelPatch T N r z.2).property).2,add_zero]
  have hu₀ (z : I₁) : u z ≠ 0 := by
    intro h
    have he := polar_levelPatch Q L r z
    change polar Q L.f (u z) = (z.1 : K) at he
    rw [h,polar_zero_right] at he
    exact z.1.ne_zero he.symm
  have hv₀ (z : I₂) : v z ≠ 0 := by
    intro h
    have he := hvₑ z
    rw [h,polar_zero_right] at he
    have ht : levelPatch T N r z.2 = 0 := by
      apply Subtype.ext
      change z.1 • L.f + ((levelPatch T N r z.2 : L.perp) : W) = 0 at h
      rwa [← he,zero_smul,zero_add] at h
    have hp := polar_levelPatch T N r z.2
    rw [ht,polar_zero_right] at hp
    exact z.2.1.ne_zero hp.symm
  have hvr (z : I₂) : Q (v z) = r := by
    change Q (z.1 • L.f + (levelPatch T N r z.2 : L.perp)) = _
    rw [QuadraticMap.map_add Q,QuadraticMap.map_smul,L.Q_f,smul_zero,zero_add,
      polar_smul_left_eq,(HypPair.mem_perp.mp (levelPatch T N r z.2).property).2,mul_zero,add_zero]
    exact levelPatch_value T N r z.2
  have hvinj : Function.Injective v := by
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    have hbc := (hvₑ ⟨b,x⟩).symm.trans ((congrArg (polar Q L.e) h).trans (hvₑ ⟨c,y⟩))
    change b = c at hbc
    subst c
    change b • L.f + ((levelPatch T N r x : L.perp) : W) =
      b • L.f + ((levelPatch T N r y : L.perp) : W) at h
    exact Prod.ext rfl (levelPatch_injective T N r (Subtype.ext (add_left_cancel h)))
  let I := I₁ ⊕ I₂
  let patch : I → W := Sum.elim u v
  have hpatch : Function.Injective patch := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (levelPatch_injective Q L r h)
    · exfalso
      exact x.1.ne_zero ((polar_levelPatch Q L r x).symm.trans
        ((congrArg (polar Q L.f) h).trans (hvf y)))
    · exfalso
      exact y.1.ne_zero ((polar_levelPatch Q L r y).symm.trans
        ((congrArg (polar Q L.f) h.symm).trans (hvf x)))
    · exact congrArg Sum.inr (hvinj h)
  have hgood (i : I) : patch i ≠ 0 ∧ Q (patch i) = r := by
    cases i with
    | inl x => exact ⟨hu₀ x,levelPatch_value Q L r x⟩
    | inr x => exact ⟨hv₀ x,hvr x⟩
  letI : Fintype K := Fintype.ofFinite K
  have hUnits : Nat.card Kˣ = Nat.card K-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_units,← Nat.card_eq_fintype_card]
  have hL := L.finrank_perp_add_two_of_polar
  have hN := N.finrank_perp_add_two_of_polar
  have hd₁ : finrank K L.perp = finrank K W-2 := by omega
  have hd₂ : finrank K N.perp = finrank K W-4 := by omega
  have hc₁ : Nat.card L.perp = Nat.card K ^ finrank K L.perp := Module.natCard_eq_pow_finrank
  have hc₂ : Nat.card N.perp = Nat.card K ^ finrank K N.perp :=
    Module.natCard_eq_pow_finrank (K := K) (V := ↥N.perp)
  have hI : Nat.card I = (Nat.card K-1)*(Nat.card K+1)*Nat.card K^(finrank K W-3) := by
    change Nat.card (I₁ ⊕ I₂) = _
    rw [Nat.card_sum]
    change Nat.card (Kˣ × L.perp)+Nat.card (K × (Kˣ × N.perp)) = _
    simp only [Nat.card_prod,hUnits,hc₁,hc₂,hd₁,hd₂]
    rw [show finrank K W-2 = (finrank K W-4)+2 by omega,
      show finrank K W-3 = (finrank K W-4)+1 by omega,pow_add,pow_add]
    ring
  letI : Fintype I := Fintype.ofFinite I
  let e := Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card (α := I)).symm.trans hI)
  exact ⟨⟨patch ∘ e.symm,hpatch.comp e.symm.injective⟩,fun i => hgood (e.symm i)⟩

end

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalShell
