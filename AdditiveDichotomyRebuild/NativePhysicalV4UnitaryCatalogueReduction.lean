import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryOddCatalogue
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryEvenPSUExclusion
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryOrdinaryExceptional
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryTwistedExceptional
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryLinearTorus
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryPlusOrthogonal
import AdditiveDichotomyRebuild.NativePhysicalV4UnitarySymplecticFactor
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryG2Exclusion
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSporadic

/-! Catalogue reduction of the factor selected by the original
transitive V4 action. The remaining orthogonal models retain their
exact forced parameters. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativePauliTransitiveCore NativeParitySymplecticRefinements
open GateSemantics ProjectiveTower NativePauliEvenToUnary NativeParityTranspositionTrace
open NativeParityOrthogonalGraph NativeParitySubdirect NativeCentralFittingResidualSocle
open NativeSocleSimpleFactorsProduct NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear QuadraticMap
open NativePauliTwoBlockModuleBounds Representation
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsProjectiveOrderBound)
open CFSG.Blueprint CFSG.Open CFSG.Timmesfeld

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- The exact remaining possible models for the selected actual factor. -/
def DyadicTransitiveFactorProfile (S : Type) [Group S] (d : ℕ) : Prop :=
  (∃ a f : ℕ, LieModel S .PSp a 2 f) ∨
    (∃ f : ℕ, LieModel S .PSL 2 2 f) ∨
    (∃ (a f : ℕ) (split : Bool), (if split then f*(a-1) else f*a) = d ∧
      (split = true → 2 ≤ f) ∧
      LieModel S (if split then .POmegaPlus else .POmegaMinus) a 2 f)

private theorem catalogue_lie_model {S : Type} [Group S]
    (h : CFSG.Milestones.ClassicalRep S ∨ ExceptionalRep S) :
    ∃ (t : StatedLieTag) (n p f : ℕ), LieModel S t n p f := by
  rcases h with ⟨t,n,p,f,h⟩ | ⟨t,p,f,ht,h⟩ | ⟨t,p,f,ht,h⟩ | ⟨p,f,h⟩
  · have hs := CFSG.Milestones.statedClassicalModel_tag_mem S t n p f h
    have ht : t ∈ classicalTags := by cases t <;> simp [classicalTags] at hs ⊢
    exact ⟨t,n,p,f,Or.inl ⟨ht,h⟩⟩
  · exact ⟨t,0,p,f,Or.inr (Or.inl ⟨rfl,ht,h⟩)⟩
  · exact ⟨t,0,p,f,Or.inr (Or.inr (Or.inl ⟨rfl,ht,h⟩))⟩
  · exact ⟨.twistedB2,0,p,f,Or.inr (Or.inr (Or.inr ⟨rfl,rfl,h⟩))⟩

private theorem exceptional_model_rank_zero {S : Type} [Group S]
    {t : StatedLieTag} {n f : ℕ} (ht : t ∉ classicalTags) (h : LieModel S t n 2 f) : n = 0 := by
  rcases h with ⟨hc,_⟩ | ⟨hn,_,_⟩ | ⟨hn,_,_⟩ | ⟨hn,_,_⟩
  · exact False.elim (ht hc)
  all_goals exact hn

/-- Given the finite catalogue for the actual factor, its physical wire
automorphisms and primitive period leave the stated exact profiles. -/
theorem dyadic_transitive_factor_profile_of_catalogue {S : Type} [Group S] [Finite S]
    [IsSimpleGroup S] (hNA : ¬ IsMulCommutative S)
    {d e q : ℕ} (hd : 994 < d) (hpow : ∃ a : ℕ, d = 2^a)
    (hde : d ≤ e+1)
    (hSporadic : sporadicProjectiveOrderBound < d) (hTits : titsProjectiveOrderBound < d)
    (hq : IsPrimitivePrimeDivisor q (2*d)) (hAut : q ∣ Nat.card (MulAut S))
    (ρ : S →* HyperbolicLinear d) (hρ : Function.Injective ρ)
    (hPolar : ∀ g, ρ g ∈ hyperbolicSymplectic d)
    (w : alternatingGroup (Fin (e+1)) →* MulAut S) (hw : Function.Injective w)
    (hCat : Catalog S) : DyadicTransitiveFactorProfile S d := by
  have hFour : 4 ∣ d := by
    obtain ⟨a,ha⟩ := hpow
    have ha₂ : 2 ≤ a := by
      by_contra! h
      have hle := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : a ≤ 1)
      omega
    rw [ha,show (4:ℕ) = 2^2 by decide]
    exact Nat.pow_dvd_pow 2 ha₂
  have hSp := card_dvd_statedSp_of_binary_symplectic_embedding ρ hρ hPolar
  have hLarge := primitive_prime_gt_binary_dimension (by omega : 0 < d) hq
  have hLie {t : StatedLieTag} {n p f : ℕ} (hM : LieModel S t n p f) :
      DyadicTransitiveFactorProfile S d := by
    by_cases hp : p = 2
    · subst p
      cases t with
      | PSL =>
          have hn := hM.admissible.2.2.1
          by_cases ht : n = 2
          · subst n
            exact Or.inr (Or.inl ⟨f,hM⟩)
          · have hn3 : 3 ≤ n := by omega
            exact (no_even_linear_higher_of_full_dyadic_primitive (by omega) hpow hn3
              hM hq hAut ρ hρ hPolar).elim
      | PSp => exact Or.inl ⟨n,f,hM⟩
      | PSU => exact (no_even_psu_of_full_dyadic_primitive (by omega) hpow hM hq hAut ρ hρ).elim
      | POmegaOdd =>
          have h2 : (2:ℕ) ≠ 2 := hM.admissible.2.2.2
          exact (h2 rfl).elim
      | POmegaPlus =>
          have he := even_orthogonal_rank_field_of_full_period (by omega)
            (split := true) hM hq hAut hSp
          have hf : 2 ≤ f := by
            by_contra! hlt
            have hfpos := hM.admissible.2.1
            have hf₁ : f = 1 := by omega
            subst f
            exact no_binary_even_split_orthogonal_of_full_period (by omega) hpow hM hq hAut hSp
          exact Or.inr (Or.inr ⟨n,f,true,he,fun _ => hf,hM⟩)
      | POmegaMinus =>
          have he := even_orthogonal_rank_field_of_full_period (by omega)
            (split := false) hM hq hAut hSp
          exact Or.inr (Or.inr ⟨n,f,false,he,fun h => Bool.noConfusion h,hM⟩)
      | G2 =>
          have hn := exceptional_model_rank_zero (by decide) hM
          subst n
          have he := even_g2_rank_eq_three_mul_field_of_primitive_period (by omega)
            hq hM hAut ρ hρ
          exact (no_odd_prime_dvd_full_dyadic_period hpow Nat.prime_three (by decide)
            (by decide : 3 ∣ 6) (by omega : f*6 = 2*d)).elim
      | F4 =>
          have hn := exceptional_model_rank_zero (by decide) hM
          subst n
          exact (no_even_F4_of_full_dyadic_primitive (by omega) hpow hM hq hAut ρ hρ).elim
      | E6 =>
          have hn := exceptional_model_rank_zero (by decide) hM
          subst n
          exact (no_even_ordinary_E_of_full_dyadic_primitive (by omega) hpow
            (by simp) hM hq hAut ρ hρ).elim
      | E7 =>
          have hn := exceptional_model_rank_zero (by decide) hM
          subst n
          exact (no_even_ordinary_E_of_full_dyadic_primitive (by omega) hpow
            (by simp) hM hq hAut ρ hρ).elim
      | E8 =>
          have hn := exceptional_model_rank_zero (by decide) hM
          subst n
          exact (no_even_ordinary_E_of_full_dyadic_primitive (by omega) hpow
            (by simp) hM hq hAut ρ hρ).elim
      | twistedE6 =>
          have hn := exceptional_model_rank_zero (by decide) hM
          subst n
          exact (no_even_twisted_E6_of_full_dyadic_primitive (by omega) hpow hM hq hAut ρ hρ).elim
      | trialityD4 =>
          have hn := exceptional_model_rank_zero (by decide) hM
          subst n
          exact (no_even_triality_of_full_dyadic_primitive (by omega) hpow
            (hM.chevalleyExceptionalModel (by decide)) hq hAut ρ hρ).elim
      | twistedB2 =>
          have hSuz : SuzukiModel S 2 f := by
            rcases hM with ⟨ht,_⟩ | ⟨_,ht,_⟩ | ⟨_,ht,_⟩ | ⟨_,_,h⟩
            · exact False.elim ((by decide : StatedLieTag.twistedB2 ∉ classicalTags) ht)
            · exact False.elim ((by decide : StatedLieTag.twistedB2 ∉ chevalleyExceptionalTags) ht)
            · exact False.elim ((by decide : StatedLieTag.twistedB2 ∉ reeTitsTags) ht)
            · exact h
          exact (no_suzuki_of_full_dyadic_primitive (by omega) hpow hSuz hq hAut ρ hρ).elim
      | twistedG2 =>
          have hp3 : (2:ℕ) = 3 := hM.admissible.2.2.2.1
          omega
      | twistedF4 =>
          exact (no_even_large_ree_of_full_dyadic_primitive (by omega) hpow
            (hM.reeTitsModel (by decide)).2 hq hAut ρ hρ).elim
      | Tits =>
          have hc := autOrder_le_tits_bound (hM.reeTitsModel (by decide)).2
          let : Finite (MulAut S) :=
            Finite.of_injective (fun g : MulAut S => (g : S → S)) DFunLike.coe_injective
          have hle := Nat.le_of_dvd (Nat.card_pos (α := MulAut S)) hAut
          omega
    · exact (no_odd_lie_model_of_dyadic_wire_automorphism hNA hd hde hFour hSp w hw hp hM).elim
  rcases hCat with ⟨p,_,⟨e⟩⟩ | ⟨n,hn,he⟩ | hc | hEx | hsp
  · apply False.elim
    apply hNA
    exact IsMulCommutative.of_comm fun a b => e.injective (by rw [map_mul,map_mul,mul_comm])
  · exact (no_alternating_model_of_dyadic_full_period (by omega) hpow hn hq hAut hSp he).elim
  · obtain ⟨t,n,p,f,h⟩ := catalogue_lie_model (Or.inl hc)
    exact hLie h
  · obtain ⟨t,n,p,f,h⟩ := catalogue_lie_model (Or.inr hEx)
    exact hLie h
  · have hc := autOrder_le_sporadic_bound hsp
    let : Finite (MulAut S) :=
      Finite.of_injective (fun g : MulAut S => (g : S → S)) DFunLike.coe_injective
    have hle := Nat.le_of_dvd (Nat.card_pos (α := MulAut S)) hAut
    omega


/-- An actual dyadic transitive binary subgroup with radical zero and
the physical alternating group has the simple core required for the
two-block theorem. The number of wires may be the half-dimension or
one greater. -/
theorem dyadic_transitive_normal_core_of_catalogue {d e : ℕ}
    (hd : 994 < d) (hpow : ∃ b : ℕ, d = 2^b) (he : d ≤ e+1)
    (hSporadic : sporadicProjectiveOrderBound < d) (hTits : titsProjectiveOrderBound < d)
    (catalogue : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (Q : Subgroup (HyperbolicLinear d)) (hQ : Q ≤ hyperbolicSymplectic d)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ g : Q, g.val x = y)
    (hRad : CFSG.solvableRadical Q = ⊥)
    (w : alternatingGroup (Fin (e+1)) →* Q) (hw : Function.Injective w) :
    ∃ N : Subgroup Q, N.Normal ∧ IsSimpleGroup N ∧ Subgroup.center N = ⊥ ∧
      CoreDegreeBounds N (2*d) := by
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  obtain ⟨N,hMin,hPerf,i,a,ha⟩ := actual_alternating_detects_simple_factor
    (by omega) (by omega) he Q hRad w hw
  let : N.Normal := hMin.1
  let : Group.IsPerfect N := hPerf
  have hF := factorization_of_perfect_minimal_normal N hMin
  let : IsSimpleGroup i.val := (hF.2.1 i).2.1
  have hNA := (hF.2.1 i).2.2
  obtain ⟨q,hq,g,hg⟩ := exists_primitive_period_element_of_transitive (by omega) Q hT
  have hAut := primitive_period_divides_factor_aut (by omega) hq Q N hF g hg i
  let ρ := Q.subtype.comp (N.subtype.comp i.val.subtype)
  have hρ : Function.Injective ρ :=
    Q.subtype_injective.comp (N.subtype_injective.comp i.val.subtype_injective)
  have hPolar (x : i.val) : ρ x ∈ hyperbolicSymplectic d := hQ x.val.val.property
  have hSp := card_dvd_statedSp_of_binary_symplectic_embedding ρ hρ hPolar
  have hProfile := dyadic_transitive_factor_profile_of_catalogue hNA hd hpow he hSporadic
    hTits hq hAut ρ hρ hPolar a ha (catalogue i.val)
  refine ⟨N,hMin.1,?_⟩
  rcases hProfile with ⟨a,f,h⟩ | ⟨f,h⟩ | ⟨a,f,split,_,_,h⟩
  · exact actual_transitive_even_symplectic_factor_core_degrees (by omega) Q hT N hMin i h
  · exact actual_transitive_even_psl_two_factor_core_degrees (by omega) Q hT N hMin i h
  cases split with
  | true => exact (no_even_plus_orthogonal_factor_of_full_orbit
      (by omega) Q hT N hMin i h hq hAut hSp).elim
  | false => exact (no_even_minus_orthogonal_factor_of_full_orbit
      (by omega) Q hT N hMin i h hq hAut hSp).elim

/-- From the original odd-sector unitary moment and a literal Pauli
system, select an actual simple factor with the stated dyadic profiles. -/
theorem oddLogical_unitary_factor_profile_of_catalogue {d : ℕ}
    (hd : 994 < d) (hpow : ∃ a : ℕ, d = 2^a)
    (hSporadic : sporadicProjectiveOrderBound < d) (hTits : titsProjectiveOrderBound < d)
    (catalogue : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    [Fintype (widthGroup G (d+1))]
    (s : System (Label d) (parityLabels (d+1) 0)) :
    let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
    ∀ (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)),
      (∀ p q : Label d, binaryValue s p q = polar (hyperbolicForm d) p.toAdd q.toAdd) →
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (d+1) g).val) = 2 →
      let Q := canonicalLabelQuotient s u hn
      ∃ N : Subgroup Q, MinimalNormal N ∧ Group.IsPerfect N ∧
        ∃ i : Factor N,
          (∃ a f : ℕ, LieModel i.val .PSp a 2 f) ∨ (∃ f : ℕ, LieModel i.val .PSL 2 2 f) := by
  intro u hn hPair hM Q
  obtain ⟨N,hmin,hPerf,i,w,hw⟩ := oddLogical_alternating_detects_simple_factor
    (by omega) G hG s hn hPair hM
  let : N.Normal := hmin.1
  let : Group.IsPerfect N := hPerf
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  let : Fact (∀ p : Label d, p*p = 1) :=
    ⟨fun p => congrArg Multiplicative.ofAdd
      (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩
  have hF := factorization_of_perfect_minimal_normal N hmin
  let : IsSimpleGroup i.val := (hF.2.1 i).2.1
  have hNA := (hF.2.1 i).2.2
  have hQ : Q ≤ hyperbolicSymplectic d :=
    canonicalLabelAction_symplectic s u hn (fun x y => by
      have hp := hPair (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
      change binaryValue s (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) =
        polar (hyperbolicForm d) x y at hp
      rw [← hp,sign_binaryValue])
  have hu : NativeMultiplicityMoments.matrixUnits (oddLogicalUnitary G hG (d+1)) = u :=
    oddLogicalUnitary_matrixUnits G hG (d+1)
  have hU (g : widthGroup G (d+1)) : FiniteFormExtension.IsUnitaryMatrix
      (u g : Mat (parityLabels (d+1) 0)) := by
    rw [← hu]
    exact (oddLogicalUnitary G hG (d+1) g).property
  have hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 2 := by
    rw [← hu]
    exact hM
  obtain ⟨q,hq,g,hg⟩ := exists_primitive_period_element_of_transitive (by omega) Q
    (canonical_nonzero_transitive_of_moment_two s u hn hU hm)
  have hA := primitive_period_divides_factor_aut (by omega) hq Q N hF g hg i
  let ρ := Q.subtype.comp (N.subtype.comp i.val.subtype)
  have hρ : Function.Injective ρ :=
    Q.subtype_injective.comp (N.subtype_injective.comp i.val.subtype_injective)
  have hPolar (a : i.val) : ρ a ∈ hyperbolicSymplectic d := hQ a.val.val.property
  have hProfile := dyadic_transitive_factor_profile_of_catalogue hNA hd hpow (by omega) hSporadic
    hTits hq hA ρ hρ hPolar w hw (catalogue i.val)
  refine ⟨N,hmin,hPerf,i,?_⟩
  rcases hProfile with h | h | ⟨a,f,split,he,hTwo,h⟩
  · exact Or.inl h
  · exact Or.inr h
  have hSp := card_dvd_statedSp_of_binary_symplectic_embedding ρ hρ hPolar
  have hT := canonical_nonzero_transitive_of_moment_two s u hn hU hm
  cases split with
  | true => exact (no_even_plus_orthogonal_factor_of_full_orbit
      (by omega) Q hT N hmin i h hq hA hSp).elim
  | false => exact (no_even_minus_orthogonal_factor_of_full_orbit
      (by omega) Q hT N hmin i h hq hA hSp).elim


/-- Completing the catalogue on the literal odd block supplies the
degree bounds for the original joint-sector two-block argument. -/
theorem library_clifford_of_dyadic_v4_unitary_catalogue
    {d : ℕ} (hd : 994 < d) (hpow : ∃ a : ℕ, d = 2^a) (hk : Odd (d+1))
    (hSporadic : sporadicProjectiveOrderBound < d) (hTits : titsProjectiveOrderBound < d)
    (catalogue : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    (hWidth : ∀ g, G.arity g+2 ≤ (d+1)+(d+1))
    [Fintype (widthGroup G (d+1))]
    {a b : Bit} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Module.Basis ι ℂ (jointSector ((d+1)+(d+1)) a b))
    (s : System (Label (2*d)) ι) (t : System (Label d) (parityLabels (d+1) 0)) :
    let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
    let v := jointWidthRepresentation G hG B
    ∀ (ht : ∀ p, labelProjective t p ∈ sectorImage u)
      (hnt : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
      (hs : ∀ p, labelProjective s p ∈ sectorImage v)
      (hns : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)),
      (∀ p q : Label d, binaryValue t p q = polar (hyperbolicForm d) p.toAdd q.toAdd) →
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (d+1) g).val) = 2 →
      SatisfiesCliffordCondition G := by
  intro u v ht hnt hs hns hPair hM
  let Q := canonicalLabelQuotient t u hnt
  obtain ⟨N,hMin,hPerf,i,hModel⟩ := oddLogical_unitary_factor_profile_of_catalogue
    hd hpow hSporadic hTits catalogue G hG t hnt hPair hM
  let : N.Normal := hMin.1
  let : Group.IsPerfect N := hPerf
  let : Finite Q := Finite.of_surjective (canonicalLabelProjection t u hnt)
    (canonicalLabelProjection_surjective t u hnt)
  let : Finite N := Subtype.finite
  have hu : NativeMultiplicityMoments.matrixUnits (oddLogicalUnitary G hG (d+1)) = u :=
    oddLogicalUnitary_matrixUnits G hG (d+1)
  have hU (g : widthGroup G (d+1)) : FiniteFormExtension.IsUnitaryMatrix
      (u g : Mat (parityLabels (d+1) 0)) := by
    rw [← hu]
    exact (oddLogicalUnitary G hG (d+1) g).property
  have hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 2 := by
    rw [← hu]
    exact hM
  have hT := canonical_nonzero_transitive_of_moment_two t u hnt hU hm
  have hI := canonicalLabel_irr_of_moment_two (by omega : 0 < d) t u hnt hU hm
  have hD : IsSimpleGroup N ∧ Subgroup.center N = ⊥ ∧ CoreDegreeBounds N (2*d) := by
    rcases hModel with ⟨r,f,hM⟩ | ⟨f,hM⟩
    · exact actual_transitive_even_symplectic_factor_core_degrees (by omega) Q hT N hMin i hM
    · exact actual_transitive_even_psl_two_factor_core_degrees (by omega) Q hT N hMin i hM
  obtain ⟨hSimple,hCenter,hDeg⟩ := hD
  let : IsSimpleGroup N := hSimple
  exact library_clifford_of_actual_v4_normalCore G hG (by omega) hk hWidth B s t
    ht hnt hs hns hI N hCenter hDeg

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
