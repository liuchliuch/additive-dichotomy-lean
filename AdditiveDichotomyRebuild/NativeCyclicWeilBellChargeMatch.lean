import AdditiveDichotomyRebuild.NativeCyclicWeilBellExchange

/-! One nonreal comparison and the identity comparison suffice. Both
actual conjugate-charge identifications intertwine on the perfect core. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilBellExchange

open GateSemantics ProjectiveTower UnaryCharacterExactification Representation
open NativeCyclicActualGauge NativeCyclicWeilFusion NativeCyclicChargeNormalizer
open NativeCanonicalWeilTypes NativeCanonicalWeilCenter NativeCanonicalWeilOrbits
open NativeCanonicalWeilTrace NativeCanonicalPauliFrame NativeCanonicalWeilCentralizer
open NativePauliNormalizerTrace NativeExtraspecialOperatorBasis
open NativeBellCharacterBridge NativeFiniteTowerActualC3Reduction
open TensorSquareReduction
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

section Semilinear

variable {Γ V V' W W' : Type} [Group Γ]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- A projective linear match transports across equivariant conjugate
partners, with the scalar conjugated by the two semilinear maps. -/
theorem projective_match_of_semilinear_partners
    (σ : Representation ℂ Γ V) (σ' : Representation ℂ Γ V')
    (ρ : Representation ℂ Γ W) (ρ' : Representation ℂ Γ W')
    (J : V ≃ₛₗ[starRingEnd ℂ] V') (T : W ≃ₛₗ[starRingEnd ℂ] W')
    (hJ : ∀ g x, J (σ g x) = σ' g (J x))
    (hT : ∀ g x, T (ρ g x) = ρ' g (T x))
    (E : V ≃ₗ[ℂ] W) (hE : ∀ g : Γ, ∃ c : ℂˣ, ∀ x : V, E (σ g x) = (c:ℂ) • ρ g (E x)) :
    ∃ F : V' ≃ₗ[ℂ] W', ∀ g : Γ, ∃ c : ℂˣ, ∀ x : V', F (σ' g x) = (c:ℂ) • ρ' g (F x) := by
  let F : V' ≃ₗ[ℂ] W' :=
    { toFun := fun x => T (E (J.symm x))
      invFun := fun x => J (E.symm (T.symm x))
      left_inv := fun _ => by
        dsimp only
        rw [T.symm_apply_apply,E.symm_apply_apply,J.apply_symm_apply]
      right_inv := fun _ => by
        dsimp only
        rw [J.symm_apply_apply,E.apply_symm_apply,T.apply_symm_apply]
      map_add' := fun _ _ => by rw [map_add,map_add,map_add]
      map_smul' := fun z x => by
        rw [map_smulₛₗ,map_smul,map_smulₛₗ,starRingEnd_apply,starRingEnd_apply,star_star]
        rfl }
  refine ⟨F,fun g => ?_⟩
  obtain ⟨c,hc⟩ := hE g
  have hJ' (x : V') : J.symm (σ' g x) = σ g (J.symm x) := by
    apply J.injective
    rw [J.apply_symm_apply,hJ,J.apply_symm_apply]
  refine ⟨Units.map (starRingEnd ℂ).toMonoidHom c,fun x => ?_⟩
  change T (E (J.symm (σ' g x))) = star (c:ℂ) • ρ' g (T (E (J.symm x)))
  rw [hJ',hc,map_smulₛₗ,hT] <;> rfl

end Semilinear

section Canonical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

/-- Spin fixes the ordinary canonical cubic representation in the
literal binary frame. Its projective action on every Pauli ray is the
identity, and the perfect lift has no residual phase. -/
theorem canonical_cubic_spin_fixes (hK : Nat.card K = 4) (hn : 4 ≤ n)
    (w : Kˣ) (hw : w ≠ 1) (T : StandardSU K n ≃* SUid (unitaryInvolution K 2 1) n)
    (ρ : StandardSU K n →* AmbientGroup n)
    (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hK w hw T g)) :
    (spinOnUnits n).comp ρ = ρ := by
  let s := standardSystem n
  let D := cubicChargeUnit n
  let τ := canonicalCubicBinaryAction hK w hw n
  let α := canonicalWeilBinaryAction hK w hw T
  let e := binaryFieldLabelEquiv hK w hw n
  have hfree (p : BinaryLabel n) (hp : τ p = p) : p = 1 := by
    apply e.injective
    rw [map_one]
    apply scalarLabel_fixedFree w hw
    have hm := congrArg e hp
    change e (e.symm (linearLabelAction (scalarLinearAction w) (e p))) = e p at hm
    rwa [e.apply_symm_apply] at hm
  have hFix (p : BinaryLabel n) : project (spinOnUnits n (s.representative p)) = project (s.representative p) := by
    let p₀ := PauliSamplingCoordinates.maskLabel p.1.bits p.2.bits
    let c := Units.mk0 (1 / PauliSamplingCoordinates.pauliPhase p₀)
      (div_ne_zero one_ne_zero (PauliSamplingCoordinates.pauliPhase_ne_zero p₀))
    apply spinOnUnits_fixes_pauli_ray _ p₀ c
    change (standardRepresentative p : QubitMatrix n) = _
    rw [standardRepresentative_val,PauliSamplingCoordinates.normalMatrix_eq_scalar_pauli] <;> rfl
  apply lift_eq_of_projective_eq hK hn
  intro g
  change project (spinOnUnits n (ρ g)) = project (ρ g)
  have hAct' : RealizesAction s (spinOnUnits n (ρ g)) (α g) := by
    apply (realizesAction_iff s _ _).mpr
    intro p
    have h₀ := spinOnUnits_preserves_projective_eq ((realizesAction_iff s _ _).mp (hAct g) p)
    simp only [MulAut.conj_apply,map_mul,map_inv,hFix] at h₀ ⊢
    exact h₀
  have hQ := (hρ g).symm.map (spinOnUnits n)
  have hQeq : spinOnUnits n D = D := spinOnUnits_collective canonicalCubicUnary
    canonicalCubicUnary_unitary canonicalCubicUnary_det
  rw [hQeq] at hQ
  exact commuting_lift_unique s _ _ D (α g) τ hAct' (hAct g)
    (canonicalCubicBinaryAction_realized hK w hw) (hQ.map project) ((hρ g).symm.map project) hfree

private theorem canonical_spin_intertwines_charge (hK : Nat.card K = 4) (hn : 4 ≤ n) (he : Even n)
    (w : Kˣ) (hw : w ≠ 1) (T : StandardSU K n ≃* SUid (unitaryInvolution K 2 1) n)
    (ρ : StandardSU K n →* AmbientGroup n)
    (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hK w hw T g))
    (ζ : ℂ) (g : StandardSU K n) (x : cubicChargeEigenspace n ζ) :
    spinEigenspaceEquiv he canonicalCubicUnary canonicalCubicUnary_unitary canonicalCubicUnary_det ζ
      (actualCubicChargeAction ρ hρ ζ g x) =
    actualCubicChargeAction ρ hρ (star ζ) g
      (spinEigenspaceEquiv he canonicalCubicUnary canonicalCubicUnary_unitary canonicalCubicUnary_det ζ x) := by
  apply Subtype.ext
  exact spinAction_commutes_of_fixed (ρ g)
    (DFunLike.congr_fun (canonical_cubic_spin_fixes hK hn w hw T ρ hρ hAct) g) x.val

end Canonical

/-- The actual Bell form and a moment-two realization of a nonreal
charge make its conjugate charge comparison a consequence of the same
ordinary graph parameterization. -/
theorem cubicGraphWeilMatch_of_bell_and_two_charges
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (hK : Nat.card K = 4) (G : GateLibrary) (hexact : HasExactUnaryCharacters G)
    (B : NativeBellForm G) (hH : FramedCyclic G)
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g)))
    {n m : ℕ} [Fintype (widthGroup G n)] (hn : 8 ≤ n) (he : Even n)
    (a : ℂ) (ha : IsPrimitiveRoot a 3)
    (u : StandardSU K n →* widthGroup G n)
    (hRange : ((widthGroup G n).subtype.comp u).range =
      (derivedSeries (widthGroup G n) m).map (widthGroup G n).subtype)
    (hQ : ∀ g : widthGroup G n, Commute (cubicChargeUnit n) g.val)
    {ι : Type} [Fintype ι] [DecidableEq ι] (hd : 3 ≤ Fintype.card ι)
    (A : widthGroup G n →* Matrix.unitaryGroup ι ℂ)
    (hA : Representation.Equiv (actualCubicChargeAction (widthGroup G n).subtype hQ a)
      (MultiplicityBellForms.representation A))
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (w : Kˣ) (hw : w ≠ 1) (T : StandardSU K n ≃* SUid (unitaryInvolution K 2 1) n)
    (ρ : StandardSU K n →* AmbientGroup n)
    (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g) (canonicalWeilBinaryAction hK w hw T g))
    (hIdentity : ∃ E : cubicChargeEigenspace n 1 ≃ₗ[ℂ] cubicChargeEigenspace n 1,
      ∀ g : StandardSU K n, ∃ c : ℂˣ, ∀ x : cubicChargeEigenspace n 1,
        E (actualCubicChargeAction ((widthGroup G n).subtype.comp u) (fun g => hQ (u g)) 1 g x) =
          (c:ℂ) • actualCubicChargeAction ρ hρ 1 g (E x))
    (hNonreal : ∃ E : cubicChargeEigenspace n a ≃ₗ[ℂ] cubicChargeEigenspace n a,
      ∀ g : StandardSU K n, ∃ c : ℂˣ, ∀ x : cubicChargeEigenspace n a,
        E (actualCubicChargeAction ((widthGroup G n).subtype.comp u) (fun g => hQ (u g)) a g x) =
          (c:ℂ) • actualCubicChargeAction ρ hρ a g (E x)) :
    Nonempty (CubicGraphWeilMatch G n a ρ hρ) := by
  letI := standardSU_isPerfect hK (by omega : 4 ≤ n)
  let σ := (widthGroup G n).subtype.comp u
  have hσ (g : StandardSU K n) : Commute (cubicChargeUnit n) (σ g) := hQ (u g)
  have hB := bellTwistedCubic_eq_of_moment_two hexact B hH symmetry ha.pow_eq_one hQ hd A hA hM
  let J := bellChargeSemilinearEquiv B hB n a
  let S := spinEigenspaceEquiv he canonicalCubicUnary canonicalCubicUnary_unitary canonicalCubicUnary_det a
  have hNonreal_copy := hNonreal
  obtain ⟨E,hE⟩ := hNonreal_copy
  have hPartner := projective_match_of_semilinear_partners (actualCubicChargeAction σ hσ a)
    (actualCubicChargeAction σ hσ (star a)) (actualCubicChargeAction ρ hρ a)
    (actualCubicChargeAction ρ hρ (star a)) J S
    (bellChargeSemilinearEquiv_intertwines_core hexact B hB u hσ a)
    (canonical_spin_intertwines_charge hK (by omega) he w hw T ρ hρ hAct a) E hE
  let Matches (ζ : ℂ) : Prop :=
    ∃ E : cubicChargeEigenspace n ζ ≃ₗ[ℂ] cubicChargeEigenspace n ζ,
      ∀ g : StandardSU K n, ∃ c : ℂˣ, ∀ x : cubicChargeEigenspace n ζ,
        E (actualCubicChargeAction σ hσ ζ g x) =
          (c:ℂ) • actualCubicChargeAction ρ hρ ζ g (E x)
  have hOne : Matches 1 := hIdentity
  have hFirst : Matches a := hNonreal
  have hSecond : Matches (a^2) := by
    rw [←cubic_conj_eq_square ha.pow_eq_one]
    exact hPartner
  refine ⟨⟨m,σ,hRange,fun _ i => ?_⟩⟩
  change Matches (a^(i:ℕ))
  fin_cases i
  · simpa only [Fin.val_zero,pow_zero] using hOne
  · simpa only [Fin.val_one,pow_one] using hFirst
  · exact hSecond

end
end AdditiveDichotomyRebuild.NativeCyclicWeilBellExchange
