import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicTwisted
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicLinearExclusion
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicOrthogonalAutomatic
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicSymplecticAutomatic
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicOuterExceptional
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicSUAutomatic
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreCatalogue
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSuzuki

/-! Catalogue dispatcher for the original split dyadic Pauli quotient. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeBinaryGLCocycle NativeParitySubdirect NativeParityOrthogonalGraph NativePauliEvenToUnary
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeCentralFittingResidualSocle NativeSocleSimpleFactorsProduct NativePauliTransitiveCore
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.Timmesfeld
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.RankThreeCoreUniqueness.Helpers QuadraticMap
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsProjectiveOrderBound)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem centralizer_le_conj_ker {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] :
    Subgroup.centralizer (N : Set G) ≤ (MulAut.conjNormal (H := N)).ker := by
  intro g hg
  change MulAut.conjNormal g = 1
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  change g*x.val*g⁻¹ = x.val
  exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hg x.val x.property).symm

private theorem exceptional_rank_zero {N : Type} [Group N] {t : StatedLieTag}
    {n p f : ℕ} (ht : t ∉ classicalTags) (h : LieModel N t n p f) : n = 0 := by
  rcases h with ⟨hc,_⟩ | ⟨h0,_,_⟩ | ⟨h0,_,_⟩ | ⟨h0,_,_⟩
  · exact (ht hc).elim
  all_goals exact h0

/-- Dispatch the catalogue of an actual split dyadic simple normal
subgroup, using its irreducible label action and literal wire group. -/
theorem split_dyadic_alternatives_of_actual_simple_catalogue
    {K : Type} [Field K] [Fintype K] [CharP K 2] (hK : Fintype.card K = 4)
    {d wires a : ℕ} (hPow : d = 2^(a+1))
    (hd : 994 < d) (hWires : d ≤ wires)
    (hBound : max sporadicProjectiveOrderBound titsProjectiveOrderBound < d)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d))
    (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (W : Equiv.Perm (Fin wires) →* Q) (hW : Function.Injective W)
    (N : Subgroup Q) [N.Normal] [IsSimpleGroup N] (hNA : ¬ IsMulCommutative N)
    (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3)
    (hI : Representation.IsIrreducible ((labelRepresentation Q).comp N.subtype))
    (hCat : Catalog N) : RankThreeAlternatives K A d Q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  change k+1 = 2^(a+1) at hPow
  let : Finite Q := Finite.of_injective (fun g : Q => (g.val : HyperbolicSpace (k+1) → HyperbolicSpace (k+1)))
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  have hEven : Even (k+1) := ⟨2^a, by rw [hPow,pow_succ]; ring⟩
  have hWireBound : 4*((k+1+1)/4) ≤ wires := by
    obtain ⟨b,hb⟩ := hEven
    omega
  have hOddModel {t : StatedLieTag} {n p f : ℕ} (hp2 : p ≠ 2) : ¬ LieModel N t n p f := by
    have altIn (hS : Group.IsSolvable (Outer N)) :
        ∃ φ : alternatingGroup (Fin wires) →* N, Function.Injective φ := by
      let : Group.IsSolvable (Outer N) := hS
      exact rank_three_wire_alt_of_small_ker (by omega) W hW N hC
    have hWire := Subgroup.card_dvd_of_injective W hW
    rw [Nat.card_perm,Nat.card_eq_fintype_card (α := Fin wires),Fintype.card_fin] at hWire
    have h16Q := (by decide : 16 ∣ (6 : ℕ).factorial).trans
      ((Nat.factorial_dvd_factorial (by omega : 6 ≤ wires)).trans hWire)
    have h16Aut := dvd_aut_of_coprime_ker N ((by decide : Nat.Coprime 16 3).of_dvd_right hC) h16Q
    exact no_rank_three_odd_model_of_sufficient_wire_order (by omega) hWireBound (by omega)
      (card_normal_subgroup_dvd_ambient_sp (by omega) hA hO N) altIn h16Aut hp2
  let : Finite N := Subtype.finite
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  obtain ⟨q,hq,hqLarge,hqQ⟩ := dyadic_orbit_large_prime (by omega : 16 ≤ k+1) hPow A hA Q hO hT
  have hqAut := prime_dvd_conjugation_order_of_kernel_card_dvd_three N hC hq (by omega) hqQ
  have hAutLarge : k+1 < Nat.card (MulAut N) :=
    (show k+1 < q by omega).trans_le (Nat.le_of_dvd Nat.card_pos hqAut)
  have hSp := card_normal_subgroup_dvd_ambient_sp (by omega) hA hO N
  have hCent := (Subgroup.card_dvd_of_le (centralizer_le_conj_ker N)).trans hC
  obtain ⟨⟨r,hr,hrAut⟩,⟨p,hPrim,hPrimAut⟩⟩ :=
    split_rank_three_primitive_pair_aut_of_small_ker (by omega : 16 ≤ k+1) A hA Q hO hT N hC
  have hDim : finrank (ZMod 2) (HyperbolicSpace (k+1)) = 2*(k+1) := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  let ρ := Q.subtype.comp N.subtype
  have hρ : Function.Injective ρ := Q.subtype_injective.comp N.subtype_injective
  have hLie (h : CFSG.Milestones.ClassicalRep N ∨ ExceptionalRep N) : RankThreeAlternatives K A (k+1) Q := by
    obtain ⟨t,n,p,f,h⟩ := lie_model_of_catalogue_classical_or_exceptional h
    by_cases hp : p = 2
    swap
    · exact (hOddModel hp h).elim
    subst p
    have hOrth (b : Bool) (hm : LieModel N (if b then .POmegaPlus else .POmegaMinus) n 2 f) :
        RankThreeAlternatives K A (k+1) Q := by
      have he := (dyadic_rank_three_even_orthogonal_of_small_centralizer
        (by omega : 16 ≤ k+1) hPow hA hO hT N hNA hCent hm).2.2.2
      exact Or.inl (he ▸ Subgroup.map_subtype_le N)
    cases t with
    | PSU =>
      exact dyadic_rank_three_alternatives_of_even_psu_actual hK (by omega : 16 ≤ k+1)
        ⟨a+1,hPow⟩ A hA Q hO hT N h
    | POmegaPlus => exact hOrth true h
    | POmegaMinus => exact hOrth false h
    | POmegaOdd => exact (h.admissible.2.2.2 rfl).elim
    | Tits =>
      have hSmall := autOrder_le_tits_bound ((h.reeTitsModel (by decide)).2)
      have := (max_lt_iff.mp hBound).2
      omega
    | twistedG2 =>
      have hBad : (2 : ℕ) = 3 := h.admissible.2.2.2.1
      contradiction
    | twistedB2 =>
      have hm := h.suzukiModel.2
      let : IsCyclic (Outer N) :=
        (CFSG.LieType.Suzuki.Suzuki_model_and_perfect_cover_outer_cyclicity.{0} N 2 f hm).1.1
      let : Group.IsSolvable (Outer N) :=
        Group.isSolvable_of_comm ((inferInstance : IsMulCommutative (Outer N)).is_comm.comm)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : wires ≠ 0)
      obtain ⟨z,hz⟩ := rank_three_wire_alt_of_small_ker (by omega) W hW N hC
      have hE := Subgroup.card_subgroup_dvd_card (CFSG.SectionRank.sylowThreeAlt (by omega : 6 ≤ j+1))
      rw [CFSG.SectionRank.card_sylowThreeAlt] at hE
      exact (not_three_dvd_suzuki_model hm
        ((by decide : 3 ∣ 3^2).trans (hE.trans (Subgroup.card_dvd_of_injective z hz)))).elim
    | G2 | F4 =>
      have hn0 := exceptional_rank_zero (by decide) h
      subst n
      exact (no_even_G2_or_F4_of_split_period_pair (by omega : 32 ≤ k+1) hDim ρ hρ hr hrAut hPrim hPrimAut
        (by first | exact Or.inl h | exact Or.inr h)).elim
    | E6 | E7 | E8 =>
      have hn0 := exceptional_rank_zero (by decide) h
      subst n
      exact (no_even_ordinary_E_of_split_period_pair (by omega : 32 ≤ k+1) hDim ρ hρ hr hrAut hPrim hPrimAut
        (by simp) h).elim
    | trialityD4 =>
      exact (no_even_triality_of_split_period_pair (by omega : 32 ≤ k+1)
        hSp (h.chevalleyExceptionalModel (by decide)) hr hrAut hPrim hPrimAut).elim
    | twistedF4 =>
      exact (no_even_largeRee_of_split_period_pair (by omega : 32 ≤ k+1)
        hSp (h.reeTitsModel (by decide)).2 hr hrAut hPrim hPrimAut).elim
    | twistedE6 =>
      exact (no_even_twisted_E6_of_split_period_pair (by omega : 32 ≤ k+1)
        hSp (h.chevalleyExceptionalModel (by decide)) hr hrAut hPrim hPrimAut).elim
    | PSL =>
      exact (split_dyadic_no_even_linear_of_wire_action (by omega : 16 ≤ k+1) (by omega : 6 ≤ wires)
        A hA Q hO hT W hW N hC h).elim
    | PSp =>
      exact Or.inl (split_dyadic_orthogonal_of_even_symplectic_model
        (by omega : 16 ≤ k+1) hPow A hA Q hO hT N hC hI h)
  rcases hCat with ⟨p,_,⟨j⟩⟩ | ⟨m,hm,hj⟩ | h | h | h
  · exact (hNA (IsMulCommutative.of_comm fun x y => j.injective (by
      rw [map_mul,map_mul,mul_comm]))).elim
  · obtain ⟨j⟩ := hj
    exact (no_dyadic_alternating_model (by omega) hm hq hqLarge j hSp hqAut).elim
  · exact hLie (Or.inl h)
  · exact hLie (Or.inr h)
  · have hSmall := autOrder_le_sporadic_bound h
    have := (max_lt_iff.mp hBound).1
    omega

/-- Parity-sector specialization of the literal split classifier. -/
theorem canonical_split_dyadic_alternatives_of_catalogue
    {K : Type} [Field K] [Fintype K] [CharP K 2] (hK : Fintype.card K = 4)
    (G : GateLibrary) {k a : ℕ} (hPow : k+1 = 2^(a+1))
    (hd : 994 < k+1) (hBound : max sporadicProjectiveOrderBound titsProjectiveOrderBound < k+1)
    {e : Bit} [Fintype (widthGroup G (k+2))]
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace true A (k+1))
    (s : System (Label (k+1)) (parityLabels (k+2) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+2) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn ≤
      TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace (k+1), x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn, g.val x = y)
    (N : Subgroup (canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn))
    [N.Normal] [IsSimpleGroup N] (hNA : ¬ IsMulCommutative N)
    (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3)
    (hI : Representation.IsIrreducible ((labelRepresentation _).comp N.subtype))
    (hCat : Catalog N) :
    RankThreeAlternatives K A (k+1)
      (canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn) :=
  split_dyadic_alternatives_of_actual_simple_catalogue hK hPow hd (by omega) hBound A hA
    _ hO hT (canonicalRankThreeWireAction G hP s hn)
    (canonicalRankThreeWireAction_injective G (by omega) hP s hn) N hNA hC hI hCat

/-- At the large split orbit prime, only the Lie rows of the intrinsic
factor catalogue need an outer-order calculation. -/
theorem no_nearSinger_outer_from_lie_rows
    {S : Type} [Group S] [Finite S] {q d a : ℕ}
    (hd : 16 ≤ d) (hPow : d = 2^(a+1)) (hBound : sporadicProjectiveOrderBound < d)
    (hr : IsPrimitivePrimeDivisor q (2*(d-1))) (hNA : ¬ IsMulCommutative S)
    (hCat : Catalog S)
    (hLie : ∀ t n p f, LieModel S t n p f → ¬ q ∣ Nat.card (Outer S)) :
    ¬ q ∣ Nat.card (Outer S) := by
  have hq := dyadic_singular_primitive_ge hd hPow (ε := true) hr
  rcases hCat with ⟨p,_,⟨E⟩⟩ | ⟨m,hm,⟨E⟩⟩ | h | h | h
  · exact (hNA (IsMulCommutative.of_comm fun x y => E.injective (by
      rw [map_mul,map_mul,mul_comm]))).elim
  · have hSmall : Nat.card (Outer S) ≤ 4 := by
      by_cases he : m = 6
      · subst m
        exact CFSG.ComponentClassification.CatalogueSchreierAlternating.DegreeSix.outer_card_le_four_of_equiv E
      · exact (Nat.le_of_dvd (by decide : 0 < 2)
          (CFSG.ComponentClassification.CatalogueSchreierAlternating.outer_card_dvd_two_of_equiv_outside_six
            (by omega) E)).trans (by decide)
    exact fun h => (not_le_of_gt (by omega : Nat.card (Outer S) < q)) (Nat.le_of_dvd Nat.card_pos h)
  · obtain ⟨t,n,p,f,h⟩ := lie_model_of_catalogue_classical_or_exceptional (Or.inl h)
    exact hLie t n p f h
  · obtain ⟨t,n,p,f,h⟩ := lie_model_of_catalogue_classical_or_exceptional (Or.inr h)
    exact hLie t n p f h
  · let : Finite (MulAut S) := Finite.of_injective (fun a : MulAut S => (a : S → S))
      DFunLike.coe_injective
    have hAut := autOrder_le_sporadic_bound h
    have hOuter : Nat.card (Outer S) ≤ Nat.card (MulAut S) := Nat.card_le_card_of_surjective
      (QuotientGroup.mk' (inner S)) (QuotientGroup.mk'_surjective _)
    exact fun h => (not_le_of_gt (by omega : Nat.card (Outer S) < q)) (Nat.le_of_dvd Nat.card_pos h)

/- The actual split physical quotient supplies the perfect minimal
subgroup. Catalogue and remaining model inputs are applied directly
to it, after deriving simplicity and the scalar-kernel bound. -/
/-- Recognition from a literal binary wire action at either a parity
width or the full physical width. -/
theorem split_dyadic_alternatives_of_wire_action_catalogue
    {K : Type} [Field K] [Fintype K] [CharP K 2] (hK : Fintype.card K = 4)
    (classify : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    {k wires a : ℕ} (hPow : k+1 = 2^(a+1)) (hd : 994 < k+1) (hWires : k+1 ≤ wires)
    (hBound : max sporadicProjectiveOrderBound titsProjectiveOrderBound < k+1)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace true A (k+1))
    (Q : Subgroup (HyperbolicLinear (k+1))) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace (k+1), x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (W : Equiv.Perm (Fin wires) →* Q) (hW : Function.Injective W)
    (g : Q) (hg : g^2 = 1)
    (hgRank : finrank (ZMod 2) (g.val.toLinearMap - LinearMap.id).range = 2) :
    RankThreeAlternatives K A (k+1) Q := by
  let : Finite Q := Finite.of_injective (fun x : Q =>
    (x.val : HyperbolicSpace (k+1) → HyperbolicSpace (k+1)))
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  have h3 : ¬ 3 ∣ k+1 := by
    rw [hPow]
    exact (Nat.prime_three.coprime_iff_not_dvd.mp ((by decide : Nat.Coprime 3 2).pow_right _))
  let : Finite (HyperbolicSpace (k+1)) := Module.finite_of_finite (ZMod 2)
  have hV : Module.finrank (ZMod 2) (HyperbolicSpace (k+1)) = 2*(k+1) := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  have hnd : A.polarBilin.Nondegenerate := by
    obtain ⟨E,hE⟩ := hA
    exact (isometry_plus_facts E hE).2.2
  have hPolar : PolarNondeg A :=
    PolarNondeg.of_forall fun x hx =>
      hnd.1 x (fun y => by simpa only [QuadraticMap.polarBilin_apply_apply] using hx y)
  have hSolv : ¬ Group.IsSolvable Q := by
    intro hS
    let : Group.IsSolvable Q := hS
    exact Equiv.Perm.not_isSolvable (Fin wires) (by rw [Cardinal.mk_fin]; exact_mod_cast
      (show 5 ≤ wires by omega)) (Group.isSolvable_of_isSolvable_injective hW)
  let R := perfectResidual Q
  let : R.Characteristic := perfectResidual_characteristic
  let : Group.IsPerfect R := finite_perfectResidual_isPerfect
  have hR : R ≠ ⊥ := fun he => hSolv (finite_perfectResidual_eq_bot_iff_solvable.mp he)
  obtain ⟨N,hN,hPef,hNA⟩ := rank_three_exists_perfect_minimal_in_residual A hPolar
    (by omega : 2 < k+1) h3 hV Q hT g hg hgRank R hR
  let : N.Normal := hN.1
  let : Group.IsPerfect N := hPef
  have hF := NativePhysicalV4Sector.factorization_of_perfect_minimal_normal N hN
  have hSp := card_normal_subgroup_dvd_ambient_sp (by omega) hA hO N
  have hOut (i : Factor N) q (hr : IsPrimitivePrimeDivisor q (2*((k+1)-1))) :
      ¬ q ∣ Nat.card (Outer i.val) := by
    let : IsSimpleGroup i.val := (hF.2.1 i).2.1
    have hqLarge := dyadic_singular_primitive_ge (by omega : 16 ≤ k+1) hPow (ε := true) hr
    have hFactorSp :=
      (Subgroup.card_dvd_of_injective i.val.subtype i.val.subtype_injective).trans hSp
    exact no_nearSinger_outer_from_lie_rows (by omega) hPow (max_lt_iff.mp hBound).1
      hr (hF.2.1 i).2.2 (classify i.val)
      (fun _ _ _ _ hLie => intrinsic_lie_outer_excludes_large_prime (by omega) hr
        (by omega) (max_lt_iff.mp hBound).2 hLie hFactorSp)
  obtain ⟨hS,hI⟩ := simple_of_split_perfect_minimal_no_nearSinger_outer (by omega)
    A hA Q hO hT N hN hOut
  let : IsSimpleGroup N := hS
  have hC := (conjugation_kernel_card_dvd_three_of_rank_two (by omega) Q g hg hgRank N hI).1
  exact split_dyadic_alternatives_of_actual_simple_catalogue hK hPow hd hWires hBound A hA
    Q hO hT W hW N hNA hC hI (classify N)

/-- Specialize the literal wire classification to a parity sector. -/
theorem canonical_split_dyadic_alternatives_of_simple_group_catalogue
    {K : Type} [Field K] [Fintype K] [CharP K 2] (hK : Fintype.card K = 4)
    (classify : ∀ (N : Type) [Group N] [Finite N] [IsSimpleGroup N], Catalog N)
    (G : GateLibrary) {k a : ℕ} (hPow : k+1 = 2^(a+1))
    (hd : 994 < k+1) (hBound : max sporadicProjectiveOrderBound titsProjectiveOrderBound < k+1)
    {e : Bit} [Fintype (widthGroup G (k+2))]
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace true A (k+1))
    (s : System (Label (k+1)) (parityLabels (k+2) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+2) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn ≤
      TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace (k+1), x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn, g.val x = y) :
    let Q := canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn
    RankThreeAlternatives K A (k+1) Q := by
  intro Q
  obtain ⟨g,hg,hgRank⟩ := canonical_physical_swap_rank_two (by omega : 2 ≤ k+1) G hP s hn
  exact split_dyadic_alternatives_of_wire_action_catalogue hK classify hPow hd (by omega) hBound
    A hA Q hO hT (canonicalRankThreeWireAction G hP s hn)
    (canonicalRankThreeWireAction_injective G (by omega) hP s hn) g hg hgRank

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
