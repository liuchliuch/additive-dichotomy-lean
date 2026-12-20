import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalRootSpectrum

/-! Using two orthogonal hyperbolic pairs gives two disjoint charts
on every nonzero quadratic weight level. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalWeights

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K V : Type} [Field K] [Finite K] [CharP K 2]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Two charts in the actual weight orbit supply this strengthened
degree lower bound over a small even field. -/
theorem degree_ge_even_orthogonal_two_level_patches
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate)
    (P : HypPair Q) {L L' : HypPair (Q.restrict P.perp)} (hLL' : L.Orth L')
    (hDim : 6 ≤ finrank K V)
    {E M : Type} [Group E] [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hOdd : Nat.Coprime 2 (Nat.card π.ker))
    (σ : E →* Module.End ℂ M) (hσ : Function.Injective σ) :
    (Nat.card K-1)*(Nat.card K+1)*Nat.card K^(finrank K V-5) ≤ finrank ℂ M := by
  classical
  let W := P.perp
  let R := Q.restrict W
  let T := R.restrict L.perp
  let N := L'.restrict (HypPair.mem_perp.mpr ⟨hLL'.ee,hLL'.fe⟩)
    (HypPair.mem_perp.mpr ⟨hLL'.ef,hLL'.ff⟩)
  letI : Finite W := Module.finite_of_finite K
  letI : Finite L.perp := Module.finite_of_finite K
  letI : Finite N.perp := Module.finite_of_finite K
  have hR : (polarBilin R).Nondegenerate :=
    nondegenerate_polarBilin_restrict (P.polarNondegOn_perp hQ)
  let U := evenOrthogonalPointLift P π hπ hC hOdd
  obtain ⟨r,hr⟩ := exists_evenOrthogonalPointLift_weight_level hQ P hLL' π hπ hC hOdd σ hσ
  let I₁ := Kˣ × L.perp
  let I₂ := K × (Kˣ × N.perp)
  let p₁ : I₁ → W := levelPatch R L r
  let p₂ : I₂ → W := fun z => z.1 • L.f + (levelPatch T N r z.2 : L.perp)
  have h₂e (z : I₂) : polar R L.e (p₂ z) = z.1 := by
    change polar R L.e (z.1 • L.f + (levelPatch T N r z.2 : L.perp)) = _
    rw [polar_add_right,polar_smul_right_eq,L.polar_ef,mul_one,
      (HypPair.mem_perp.mp (levelPatch T N r z.2).property).1,add_zero]
  have h₂f (z : I₂) : polar R L.f (p₂ z) = 0 := by
    change polar R L.f (z.1 • L.f + (levelPatch T N r z.2 : L.perp)) = _
    rw [polar_add_right,polar_smul_right_eq,L.polar_ff,mul_zero,
      (HypPair.mem_perp.mp (levelPatch T N r z.2).property).2,add_zero]
  have h₁₀ (z : I₁) : p₁ z ≠ 0 := by
    intro h
    have hp := polar_levelPatch R L r z
    change polar R L.f (p₁ z) = (z.1 : K) at hp
    rw [h,polar_zero_right] at hp
    exact z.1.ne_zero hp.symm
  have h₂₀ (z : I₂) : p₂ z ≠ 0 := by
    intro h
    have hs := h₂e z
    rw [h,polar_zero_right] at hs
    have ht : levelPatch T N r z.2 = 0 := by
      apply Subtype.ext
      change z.1 • L.f + ((levelPatch T N r z.2 : L.perp) : W) = 0 at h
      rwa [← hs,zero_smul,zero_add] at h
    have hp := polar_levelPatch T N r z.2
    rw [ht,polar_zero_right] at hp
    exact z.2.1.ne_zero hp.symm
  have h₂r (z : I₂) : R (p₂ z) = r := by
    change R (z.1 • L.f + (levelPatch T N r z.2 : L.perp)) = _
    rw [QuadraticMap.map_add R,QuadraticMap.map_smul,L.Q_f,smul_zero,zero_add,
      polar_smul_left_eq,(HypPair.mem_perp.mp (levelPatch T N r z.2).property).2,mul_zero,add_zero]
    exact levelPatch_value T N r z.2
  have h₂inj : Function.Injective p₂ := by
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    have hbc := (h₂e ⟨b,x⟩).symm.trans ((congrArg (polar R L.e) h).trans (h₂e ⟨c,y⟩))
    change b = c at hbc
    subst c
    change b • L.f + ((levelPatch T N r x : L.perp) : W) =
      b • L.f + ((levelPatch T N r y : L.perp) : W) at h
    exact Prod.ext rfl (levelPatch_injective T N r (Subtype.ext (add_left_cancel h)))
  let I := I₁ ⊕ I₂
  let p : I → W := Sum.elim p₁ p₂
  have hp : Function.Injective p := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (levelPatch_injective R L r h)
    · exfalso
      exact x.1.ne_zero ((polar_levelPatch R L r x).symm.trans ((congrArg (polar R L.f) h).trans (h₂f y)))
    · exfalso
      exact y.1.ne_zero ((polar_levelPatch R L r y).symm.trans ((congrArg (polar R L.f) h.symm).trans (h₂f x)))
    · exact congrArg Sum.inr (h₂inj h)
  have hWeights (i : I) : ∃ v : M, v ≠ 0 ∧ ∀ z : W,
      σ (U (Multiplicative.ofAdd z)) v = polarCharacter R (p i) z • v := by
    cases i with
    | inl x => exact hr _ (h₁₀ x) (levelPatch_value R L r x)
    | inr x => exact hr _ (h₂₀ x) (h₂r x)
  choose w hw hEig using hWeights
  let B : W → Module.End ℂ M := fun z => σ (U (Multiplicative.ofAdd z))
  have hB (a b : W) : Commute (B a) (B b) :=
    (Commute.all (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)).map (σ.comp U)
  have hc : Function.Injective (fun i : I => fun z : W => polarCharacter R (p i) z) := by
    intro i j h
    exact hp (polarCharacter_injective hR (DFunLike.ext _ _ fun z => congrFun h z))
  have hdeg := natCard_le_finrank (linearIndependent_of_eigen B hB _ hc w hEig hw)
  letI : Fintype K := Fintype.ofFinite K
  have hUnits : Nat.card Kˣ = Nat.card K-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_units,← Nat.card_eq_fintype_card]
  have hP := P.finrank_perp_add_two_of_polar
  have hL := L.finrank_perp_add_two_of_polar
  have hN := N.finrank_perp_add_two_of_polar
  have hd₁ : finrank K L.perp = finrank K V-4 := by omega
  have hd₂ : finrank K N.perp = finrank K V-6 := by omega
  have hc₁ : Nat.card L.perp = Nat.card K ^ finrank K L.perp := Module.natCard_eq_pow_finrank
  have hc₂ : Nat.card N.perp = Nat.card K ^ finrank K N.perp :=
    Module.natCard_eq_pow_finrank (K := K) (V := ↥N.perp)
  have hI : Nat.card I = (Nat.card K-1)*(Nat.card K+1)*Nat.card K^(finrank K V-5) := by
    change Nat.card (I₁ ⊕ I₂) = _
    rw [Nat.card_sum]
    change Nat.card (Kˣ × L.perp)+Nat.card (K × (Kˣ × N.perp)) = _
    simp only [Nat.card_prod,hUnits,hc₁,hc₂,hd₁,hd₂]
    rw [show finrank K V-4 = (finrank K V-6)+2 by omega,
      show finrank K V-5 = (finrank K V-6)+1 by omega,pow_add,pow_add]
    ring
  exact hI ▸ hdeg

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalWeights
