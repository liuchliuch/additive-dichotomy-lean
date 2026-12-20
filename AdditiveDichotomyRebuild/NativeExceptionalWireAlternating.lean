import AdditiveDichotomyRebuild.NativeFiniteLocalMomentWireAlternating
import AdditiveDichotomyRebuild.NativeDefiningGroupCentralQuotient
import CFSG.Blueprint.Catalog
import CFSG.Blueprint.ChevalleyRootArtifact

/-! Every exceptional catalogue model has a uniformly bounded
defining matrix degree. This rules out the actual alternating wires. -/
namespace AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.Open
open NativePauliTransitiveCore
open Module
open scoped MatrixGroups commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem finrank_exceptional_rootModule_le (τ : Tag) (K : Type) [Field K] :
    finrank K (RootModule τ K) ≤ 248 := by
  classical
  let R := {v : Fin τ.rank → ℤ // IsRoot τ v}
  let A := τ.artifactRoots.toFinset
  let f : R → A := fun x => ⟨List.ofFn x.val,List.mem_toFinset.mpr
    (isRoot_iff_mem_artifactRoots.mp x.property)⟩
  have hf : Function.Injective f := fun x y h =>
    Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
  have hR : Fintype.card R ≤ τ.rootCount := by
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe] at hc
    exact hc.trans (τ.artifactRoots.toFinset_card_le.trans_eq τ.length_artifactRoots)
  change finrank K ((Fin τ.rank ⊕ R) →₀ K) ≤ 248
  rw [Module.finrank_finsupp_self,Fintype.card_sum,Fintype.card_fin]
  exact (Nat.add_le_add_left hR _).trans (by cases τ <;> decide)

private theorem no_bigWireAlternating_in_small_quotient
    {S H V K : Type} [Group S] [Group H] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h : BigWireAlternating S) (e : S ≃* H ⧸ Subgroup.center H)
    (u : H →* (Module.End K V)ˣ) (hu : Function.Injective u) (hd : finrank K V ≤ 248) : False := by
  obtain ⟨a,ha⟩ := h
  exact no_big_alternating_in_small_central_quotient (e.toMonoidHom.comp a)
    (e.injective.comp ha) u hu hd

private theorem no_bigWireAlternating_untwisted
    {S : Type} [Group S] {τ : Tag} {q : ℕ}
    (hA : BigWireAlternating S) (h : UntwistedChevalleyModel S τ q) : False := by
  obtain ⟨K,hK,hFin,_,⟨e⟩⟩ := h
  letI : Field K := hK
  letI : Finite K := hFin
  exact no_bigWireAlternating_in_small_quotient hA e (adjointGroup τ K).subtype
    (adjointGroup τ K).subtype_injective (finrank_exceptional_rootModule_le τ K)

private theorem no_bigWireAlternating_derived
    {S K : Type} [Group S] [Field K] {τ : Tag}
    (hA : BigWireAlternating S) {H : Subgroup (ModGL τ K)}
    (e : S ≃* DerivedCentralQuotient H) : False :=
  no_bigWireAlternating_in_small_quotient hA e (⁅H,H⁆).subtype
    (⁅H,H⁆).subtype_injective (finrank_exceptional_rootModule_le τ K)

private theorem no_bigWireAlternating_twisted
    {S : Type} [Group S] {t : TwistTag} {q : ℕ}
    (hA : BigWireAlternating S) (h : TwistedChevalleyModel S t q) : False := by
  obtain ⟨K,hK,hFin,_,σ,_,⟨e⟩⟩ := h
  letI : Field K := hK
  letI : Finite K := hFin
  exact no_bigWireAlternating_derived hA e

private theorem no_bigWireAlternating_ree
    {S : Type} [Group S] {τ : Tag} {ρ : Equiv.Perm (Fin τ.rank)}
    {L : Finset (Fin τ.rank)} {p f a : ℕ}
    (hA : BigWireAlternating S) (h : ReeTitsRelationModel S τ ρ L p f a) : False := by
  obtain ⟨K,hK,hFin,_,⟨e⟩⟩ := h
  letI : Field K := hK
  letI : Finite K := hFin
  exact no_bigWireAlternating_derived hA e

private theorem no_bigWireAlternating_suzuki
    {S : Type} [Group S] {p f : ℕ} (hA : BigWireAlternating S)
    (h : SuzukiModel S p f) : False := by
  obtain ⟨_,a,_,K,hK,hFin,_,_,⟨e⟩⟩ := h
  letI : Field K := hK
  letI : Finite K := hFin
  obtain ⟨u,hu⟩ := hA
  let R := (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp (suzukiGroup a K).subtype)
  let P := (Units.coeHom _).comp R
  have hP : Function.Injective P := Units.val_injective.comp
    (Matrix.GeneralLinearGroup.toLin.injective.comp (suzukiGroup a K).subtype_injective)
  have hd : finrank K (Fin 4 → K) ≤ (248:ℕ)^2 := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    decide
  exact no_big_alternating_in_small_defining_degree (e.toMonoidHom.comp u) (e.injective.comp hu)
    P hP hd

/-- An exceptional catalogue model cannot contain the alternating
group of a sufficiently wide physical register. -/
theorem no_bigWireAlternating_exceptional_lieModel
    {S : Type} [Group S] {t : StatedLieTag} {n p f : ℕ}
    (ht : t ∉ classicalTags) (h : LieModel S t n p f) : ¬ BigWireAlternating S := by
  intro hA
  rcases h with ⟨hc,_⟩ | ⟨rfl,hC,h⟩ | ⟨rfl,hR,h⟩ | ⟨rfl,rfl,h⟩
  · exact ht hc
  · cases t with
    | G2 | F4 | E6 | E7 | E8 => exact no_bigWireAlternating_untwisted hA h.2
    | twistedE6 | trialityD4 => exact no_bigWireAlternating_twisted hA h.2
    | PSL | PSU | PSp | POmegaOdd | POmegaPlus | POmegaMinus | twistedB2 | twistedG2 | twistedF4 | Tits =>
      simp [chevalleyExceptionalTags] at hC
  · obtain ⟨_,a,_,h⟩ := h
    cases t with
    | twistedG2 | twistedF4 | Tits => exact no_bigWireAlternating_ree hA h
    | PSL | PSU | PSp | POmegaOdd | POmegaPlus | POmegaMinus | G2 | F4 | E6 | E7 | E8 | twistedE6
      | trialityD4 | twistedB2 => simp [reeTitsTags] at hR
  · exact no_bigWireAlternating_suzuki hA h

end
end AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing
