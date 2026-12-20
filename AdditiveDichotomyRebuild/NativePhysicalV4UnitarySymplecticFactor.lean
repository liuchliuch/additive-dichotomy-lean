import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryFactorPeriod
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryLabelRadical
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryActualCore
import CFSG.ClassicalInvolution.Models.SymplecticPairs.RootSp2
import CFSG.LocalAnalysis.ComponentInitial.LinearModelOuterTwoPart

/-! A single actual simple factor with even symplectic model forces its
whole perfect minimal normal subgroup to be a simple block core. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativePauliEvenToUnary
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect NativeParitySymplecticRefinements
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliTwoBlockCoreInclusion NativePauliTwoBlockModuleBounds Representation
open NativePauliTransitiveCore NativeCentralFittingResidualSocle NativeSocleSimpleFactorsProduct
open CFSG.Blueprint CFSG.Open CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification.OuterAutomorphisms (Outer equivalence)
open CFSG.Timmesfeld
open CFSG.ClassicalInvolution.Models.SymplecticPairs (longBlockEquivOne)
open Module

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem normal_core_degrees_of_primitive_symplectic_factor
    {d a f q : ℕ} (hd : 3 < d) (hq : IsPrimitivePrimeDivisor q (2*d))
    (Q : Subgroup (HyperbolicLinear d))
    (N : Subgroup Q) [N.Normal] [Group.IsPerfect N] (hmin : MinimalNormal N)
    (i : Factor N) (hqN : q ∣ Nat.card N)
    {K : Type} [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 2^f)
    (e : i.val ≃* StatedSp a K) (hdim : a*f = d) :
    IsSimpleGroup N ∧ Subgroup.center N = ⊥ ∧ CoreDegreeBounds N (2*d) := by
  let hSimple := simple_of_perfect_minimal_normal_of_primitive_period (by omega) hq Q N
    hmin.2.1 hmin.2.2 hqN
  let : IsSimpleGroup N := hSimple
  let : i.val.Normal := i.property.1
  have hiTop : i.val = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal i.val).resolve_left i.property.2.1
  let E : N ≃* StatedSp a K :=
    (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hiTop).symm).trans
      e
  have hlarge : 4 ≤ a*f := by omega
  refine ⟨hSimple,?_,?_⟩
  · rw [← Subgroup.map_center_eq E.symm, NativeCFSGSymplecticModularDegrees.statedSp_center_eq_bot,
      Subgroup.map_bot]
  · have hm : 2*d = 2*a*f := by rw [← hdim,mul_assoc]
    exact Eq.mpr (congrArg (CoreDegreeBounds N) hm)
      (coreDegreeBounds_of_mulEquiv E (symplectic_core_degrees hK hlarge))

/-- The primitive period of the actual binary action detects a
characteristic-two symplectic factor and forces the entire minimal
normal subgroup to be the required centerless simple core. -/
theorem actual_transitive_even_symplectic_factor_core_degrees {d a f : ℕ} (hd : 3 < d)
    (Q : Subgroup (HyperbolicLinear d))
    (hTrans : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ q : Q, q.val x = y)
    (N : Subgroup Q) [N.Normal] [Group.IsPerfect N] (hmin : MinimalNormal N)
    (i : Factor N) (h : LieModel i.val .PSp a 2 f) :
    IsSimpleGroup N ∧ Subgroup.center N = ⊥ ∧ CoreDegreeBounds N (2*d) := by
  obtain ⟨-,hf,ha,-⟩ := h.admissible
  obtain ⟨-,K,hKfield,hKfin,hK,⟨e⟩⟩ := h.statedClassicalModel_of_ne_zero (by omega)
  let : Field K := hKfield
  let : Finite K := hKfin
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two hf hK
  let : Finite (HyperbolicSpace d) := Module.finite_of_finite (ZMod 2)
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  have hV : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  obtain ⟨q,hq,g,hg⟩ := exists_primitive_period_element_of_transitive hd Q hTrans
  have hF := factorization_of_perfect_minimal_normal N hmin
  have hqa := primitive_period_divides_factor_aut (by omega) hq Q N hF g hg i
  let ρ := Q.subtype.comp (N.subtype.comp i.val.subtype)
  have hρ : Function.Injective ρ :=
    Q.subtype_injective.comp (N.subtype_injective.comp i.val.subtype_injective)
  have hdim := even_symplectic_product_rank ha hf hK hd hq e hqa ρ hρ hV
  have hOut : ¬ q ∣ Nat.card (Outer i.val) := by
    intro hqOut
    rw [Nat.card_congr (equivalence e).toEquiv] at hqOut
    have hout := (SymplecticHigher.outer_card_dvd Nat.prime_two hf hK ha).1
    have h4 := (hqOut.trans hout).trans (Nat.mul_dvd_mul_left (2*f) (Nat.gcd_dvd_left 2 _))
    have hle := Nat.le_of_dvd (by omega : 0 < 2*f*2) h4
    have hlt := primitive_prime_gt_binary_dimension (by omega : 0 < d) hq
    have hfd := Nat.mul_le_mul_right f ha
    omega
  have hqi := outer_prime_in_group hq.prime hOut hqa
  have hqN := hqi.trans (Subgroup.card_dvd_of_injective i.val.subtype Subtype.val_injective)
  exact normal_core_degrees_of_primitive_symplectic_factor hd hq Q N hmin i hqN hK
    (e.trans (char_two_statedSp_equiv_proj a).symm) hdim

/-- A characteristic-two PSL₂ factor is the rank-one symplectic
case. Its field exponent is exactly the logical half-dimension. -/
theorem actual_transitive_even_psl_two_factor_core_degrees {d f : ℕ} (hd : 3 < d)
    (Q : Subgroup (HyperbolicLinear d))
    (hTrans : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ q : Q, q.val x = y)
    (N : Subgroup Q) [N.Normal] [Group.IsPerfect N] (hmin : MinimalNormal N)
    (i : Factor N) (h : LieModel i.val .PSL 2 2 f) :
    IsSimpleGroup N ∧ Subgroup.center N = ⊥ ∧ CoreDegreeBounds N (2*d) := by
  have hf := h.admissible.2.1
  obtain ⟨K,hKField,hKFinite,hK,⟨e⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel h
  let : Field K := hKField
  let : Finite K := hKFinite
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two hf hK
  let E : i.val ≃* StatedSp 1 K :=
    e.trans ((LinearCover.projectiveSLTwoEquivSL K).trans (longBlockEquivOne K))
  let : Finite (HyperbolicSpace d) := Module.finite_of_finite (ZMod 2)
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  have hV : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  obtain ⟨q,hq,g,hg⟩ := exists_primitive_period_element_of_transitive hd Q hTrans
  have hF := factorization_of_perfect_minimal_normal N hmin
  have hqa := primitive_period_divides_factor_aut (by omega) hq Q N hF g hg i
  let ρ := Q.subtype.comp (N.subtype.comp i.val.subtype)
  have hρ : Function.Injective ρ :=
    Q.subtype_injective.comp (N.subtype_injective.comp i.val.subtype_injective)
  have hupper := symplectic_product_rank_le_of_faithful hK hd (ρ.comp E.symm.toMonoidHom)
    (hρ.comp E.symm.injective) hV
  have hOut : ¬ q ∣ Nat.card (Outer i.val) := by
    intro hqOut
    have hout := (linear_model_outer_two_part_bound i.val 2 2 f
      (h.statedClassicalModel_of_ne_zero (by decide))).2.2.2.1 rfl
    have h2 := (hqOut.trans hout).trans (Nat.mul_dvd_mul_left f (Nat.gcd_dvd_left 2 _))
    have hle := Nat.le_of_dvd (by omega : 0 < f*2) h2
    have hlt := primitive_prime_gt_binary_dimension (by omega : 0 < d) hq
    omega
  have hqi := outer_prime_in_group hq.prime hOut hqa
  have hqN := hqi.trans (Subgroup.card_dvd_of_injective i.val.subtype Subtype.val_injective)
  have hdim := even_symplectic_product_rank_of_order hf hK hd hq E hqi ρ hρ hV
  exact normal_core_degrees_of_primitive_symplectic_factor hd hq Q N hmin i hqN hK E hdim

/-- The actual odd V4 block constructs its own minimal normal group.
A catalogue identification of one simple factor as even symplectic
or rank-one PSL₂ then yields the literal original-width Clifford conclusion. -/
theorem library_clifford_of_v4_unitary_even_symplectic_or_psl_two_factor
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    {d : ℕ} (hd : 3 < d) (hk : Odd (d+1))
    (hWidth : ∀ g, G.arity g + 2 ≤ (d+1)+(d+1))
    [Fintype (widthGroup G (d+1))]
    {a b : Bit} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Module.Basis ι ℂ (jointSector ((d+1)+(d+1)) a b))
    (s : System (Label (2*d)) ι) (t : System (Label d) (parityLabels (d+1) 0)) :
    let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
    let v := jointWidthRepresentation G hG B
    ∀ (_ht : ∀ p, labelProjective t p ∈ sectorImage u)
      (hnt : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
      (_hs : ∀ p, labelProjective s p ∈ sectorImage v)
      (_hns : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)),
      (∀ p q : Label d, NativeExtraspecialPauliFrameBilinear.binaryValue t p q =
        QuadraticMap.polar (hyperbolicForm d) p.toAdd q.toAdd) →
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (d+1) g).val) = 2 →
      let Q := canonicalLabelQuotient t u hnt
      (∀ N : Subgroup Q, MinimalNormal N → Group.IsPerfect N →
        ∃ i : Factor N,
          (∃ r f : ℕ, LieModel i.val .PSp r 2 f) ∨ (∃ f : ℕ, LieModel i.val .PSL 2 2 f)) →
      SatisfiesCliffordCondition G := by
  intro u v ht hnt hs hns hPair hM Q hModel
  let i : Fin (d+1) := ⟨0,by omega⟩
  let j : Fin (d+1) := ⟨1,by omega⟩
  let c : Fin (d+1) := ⟨2,by omega⟩
  have hij : i ≠ j := fun h => by cases congrArg Fin.val h
  have hic : i ≠ c := fun h => by cases congrArg Fin.val h
  have hjc : j ≠ c := fun h => by cases congrArg Fin.val h
  obtain ⟨_,N,hN,hne,hPerfect,hMin⟩ := oddLogical_unitary_pauli_perfect_minimal_normal
    (by omega) G hG t i j c hij hic hjc hnt hPair hM
  let hmin : MinimalNormal N := ⟨hN,hne,hMin⟩
  obtain ⟨p,hFactor⟩ := hModel N hmin hPerfect
  let : N.Normal := hN
  let : Group.IsPerfect N := hPerfect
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
    rcases hFactor with ⟨r,f,hs⟩ | ⟨f,hs⟩
    · exact actual_transitive_even_symplectic_factor_core_degrees hd Q hT N hmin p hs
    · exact actual_transitive_even_psl_two_factor_core_degrees hd Q hT N hmin p hs
  obtain ⟨hSimple,hCenter,hDeg⟩ := hD
  let : IsSimpleGroup N := hSimple
  let : Finite Q := Finite.of_surjective (canonicalLabelProjection t u hnt)
    (canonicalLabelProjection_surjective t u hnt)
  let : Finite N := Finite.of_injective N.subtype Subtype.val_injective
  exact library_clifford_of_actual_v4_normalCore G hG (by omega) hk hWidth B s t
    ht hnt hs hns hI N hCenter hDeg

/-- The higher-rank symplectic model suffices by itself. -/
theorem library_clifford_of_v4_unitary_even_symplectic_factor
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    {d : ℕ} (hd : 3 < d) (hk : Odd (d+1))
    (hWidth : ∀ g, G.arity g + 2 ≤ (d+1)+(d+1))
    [Fintype (widthGroup G (d+1))]
    {a b : Bit} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Module.Basis ι ℂ (jointSector ((d+1)+(d+1)) a b))
    (s : System (Label (2*d)) ι) (t : System (Label d) (parityLabels (d+1) 0)) :
    let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
    let v := jointWidthRepresentation G hG B
    ∀ (_ht : ∀ p, labelProjective t p ∈ sectorImage u)
      (hnt : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
      (_hs : ∀ p, labelProjective s p ∈ sectorImage v)
      (_hns : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)),
      (∀ p q : Label d, NativeExtraspecialPauliFrameBilinear.binaryValue t p q =
        QuadraticMap.polar (hyperbolicForm d) p.toAdd q.toAdd) →
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (d+1) g).val) = 2 →
      let Q := canonicalLabelQuotient t u hnt
      (∀ N : Subgroup Q, MinimalNormal N → Group.IsPerfect N →
        ∃ (i : Factor N) (r f : ℕ), LieModel i.val .PSp r 2 f) →
      SatisfiesCliffordCondition G := by
  intro u v ht hnt hs hns hPair hM Q hModel
  apply library_clifford_of_v4_unitary_even_symplectic_or_psl_two_factor G hG hd hk hWidth B s t
    ht hnt hs hns hPair hM
  intro N hMin hPerfect
  obtain ⟨i,r,f,hi⟩ := hModel N hMin hPerfect
  exact ⟨i,Or.inl ⟨r,f,hi⟩⟩

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
