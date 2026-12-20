import AdditiveDichotomyRebuild.NativePhysicalV4OrthogonalLabelLevels
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEndpoints
import AdditiveDichotomyRebuild.NativePauliTwoBlockOrthogonalInclusion

/-! On the actual split orthogonal block, the two rank-three core models
supply the defining-characteristic degree bounds and the Clifford conclusion. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliTwoBlockModuleBounds (CoreDegreeBounds Sees)
open NativePauliRankThreeCore
open NativePauliTwoBlockOrthogonalInclusion (omega_plus_core_data)
open NativePauliTwoBlockSUInclusion (su_core_degrees)
open NativePauliTwoBlockSUCore (simple_centerless_su)
open NativePauliTwoBlockOrthogonalEmbedding (StandardOmegaPlus)
open NativeCFSGUnitaryModularDegrees (StandardSU)
open CFSG.Open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Unitary
open CFSG.LocalAnalysis.GLTheoremB CFSG.LieType.BorelTits
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open Representation

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

local instance v4OrthogonalPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem coreDegreeBounds_of_mulEquiv {S T : Type} [Group S] [Group T] {m : ℕ}
    (e : S ≃* T) (D : CoreDegreeBounds T m) : CoreDegreeBounds S m := by
  constructor
  · intro V _ _ _ ρ h
    obtain ⟨g,w,hw⟩ := h
    apply D.single (ρ.comp e.symm.toMonoidHom)
    refine ⟨e g,w,?_⟩
    change ρ (e.symm (e g)) w ≠ w
    simpa only [MulEquiv.symm_apply_apply] using hw
  · intro V _ _ _ ρ hl hr
    let f := e.symm.toMonoidHom
    let π := f.prodMap f
    obtain ⟨g,u,hu⟩ := hl
    obtain ⟨h,v,hv⟩ := hr
    apply D.product (ρ.comp π)
    · refine ⟨e g,u,?_⟩
      change ρ (e.symm (e g),e.symm 1) u ≠ u
      simpa only [MulEquiv.symm_apply_apply,map_one] using hu
    · refine ⟨e h,v,?_⟩
      change ρ (e.symm 1,e.symm (e h)) v ≠ v
      simpa only [MulEquiv.symm_apply_apply,map_one] using hv

private theorem center_eq_bot_of_simple_noncomm {S : Type} [Group S]
    [IsSimpleGroup S] (h : ∃ x y : S, x*y ≠ y*x) : Subgroup.center S = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with hb | ht
  · exact hb
  · obtain ⟨x,y,hxy⟩ := h
    have hy : y ∈ Subgroup.center S := by rw [ht]; trivial
    exact (hxy (Subgroup.mem_center_iff.mp hy x)).elim

/-- The checked rank-three reduction gives a normal, centerless simple
core with the required (2d,4d) degree bounds. This transports the
existing CFSG model bounds to the actual binary subgroup. -/
theorem actual_split_rank_three_core_degrees
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (hK : Fintype.card K = 4) {d : ℕ} (hd : 16 ≤ d) (hPow : ∃ n : ℕ, d = 2^n)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hTrans : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ q : Q, q.val x = y)
    (hAlt : RankThreeAlternatives K A d Q) :
    ∃ (S : Subgroup Q) (_ : S.Normal), IsSimpleGroup S ∧
      Subgroup.center S = ⊥ ∧ CoreDegreeBounds S (2*d) := by
  have hr : ∃ n : ℕ, 4 ≤ n ∧ d = 2^n := by
    obtain ⟨n,hn⟩ := hPow
    refine ⟨n,?_,hn⟩
    by_contra! h
    have hn' : 2^n ≤ (2:ℕ)^3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h3 : ¬ 3 ∣ d := by
    obtain ⟨n,rfl⟩ := hPow
    intro h
    have he := Nat.prime_eq_prime_of_dvd_pow Nat.prime_three Nat.prime_two h
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨S,hS,hModel,hSimple,hNC,_,_,_⟩ :=
    simple_core_of_rank_three_alternatives hK (by omega : 4 ≤ k) (Or.inr hr) hA hO hTrans hAlt
  let : IsSimpleGroup S := hSimple
  refine ⟨S,hS,hSimple,center_eq_bot_of_simple_noncomm hNC,?_⟩
  rcases hModel with hΩ | hSU
  · obtain ⟨e⟩ : Nonempty (S ≃* StandardOmegaPlus (k+1)) := hΩ
    exact coreDegreeBounds_of_mulEquiv e (omega_plus_core_data hd hPow).2.2
  · obtain ⟨e⟩ := hSU
    have hcard : Nat.card K = 4 := (Nat.card_eq_fintype_card).trans hK
    have hcard' : Nat.card K = (2^1)^2 := hcard
    obtain ⟨W,hW⟩ := exists_wittMatrix (p := 2) (f := 1) hcard' (k+1)
    let i : StandardSU K (k+1) ≃* naturalSU K (k+1) := conjEquiv W hW
    let : IsSimpleGroup (StandardSU K (k+1)) :=
      (simple_centerless_su hcard (by omega) h3).1
    exact coreDegreeBounds_of_mulEquiv (e.trans i.symm) (su_core_degrees hcard (by omega))

/-- At the original widths (d+1) and (2(d+1)), an actual symmetric
block of fourth moment three takes its Clifford conclusion through the
recognized rank-three alternatives. No binary action, kernel, degree
bound, or physical placement compatibility is supplied separately. -/
theorem library_clifford_of_v4_orthogonal_rank_three_alternatives
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (hK : Fintype.card K = 4)
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    {d : ℕ} (hd : 16 ≤ d) (hPow : ∃ n : ℕ, d = 2^n) (hk : Odd (d+1))
    (hWidth : ∀ g, G.arity g + 2 ≤ (d+1)+(d+1))
    [Fintype (widthGroup G (d+1))]
    {a b : Bit} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Module.Basis ι ℂ (jointSector ((d+1)+(d+1)) a b))
    (s : System (Label (2*d)) ι) (t : System (Label d) (parityLabels (d+1) 0)) :
    let u := NativePauliEvenToUnary.parityWidthRepresentation G (d+1) 0
      (widthGroup_preserves_evenParity G hG (d+1))
    let v := jointWidthRepresentation G hG B
    ∀ (_ht : ∀ p, labelProjective t p ∈ sectorImage u)
      (hnt : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective t).range : Set _))
      (_hs : ∀ p, labelProjective s p ∈ sectorImage v)
      (_hns : ∀ g, project (v g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
      (F : SourceFormNormalization.SourceData (widthGroup G (d+1)) (parityLabels (d+1) 0)),
      F.representation = u → FiniteMoment.IsSymmetricForm F.form →
      FiniteMoment.IsNondegenerateForm F.form →
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (d+1) g).val) = 3 →
      (∀ A : QuadraticForm (ZMod 2) (HyperbolicSpace d), IsStdSpace true A d →
        canonicalLabelQuotient t u hnt ≤ TauCeti.QuadraticMap.orthogonalGroup A →
        (∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
          ∃ q : canonicalLabelQuotient t u hnt, q.val x = y) →
        RankThreeAlternatives K A d (canonicalLabelQuotient t u hnt)) →
      SatisfiesCliffordCondition G := by
  dsimp only
  intro ht hnt hs hns F hF hSym hnd hM hAlt
  let u := NativePauliEvenToUnary.parityWidthRepresentation G (d+1) 0
    (widthGroup_preserves_evenParity G hG (d+1))
  let Q := canonicalLabelQuotient t u hnt
  have hu : NativeMultiplicityMoments.matrixUnits (oddLogicalUnitary G hG (d+1)) = u :=
    oddLogicalUnitary_matrixUnits G hG (d+1)
  have hU (g : widthGroup G (d+1)) : FiniteFormExtension.IsUnitaryMatrix
      (u g : Mat (parityLabels (d+1) 0)) := by
    rw [← hu]
    exact (oddLogicalUnitary G hG (d+1) g).property
  have hM' : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3 := by
    rw [← hu]
    exact hM
  obtain ⟨A,hA,hO,hTrans,hI⟩ := canonical_split_label_levels_of_symmetric_moment
    (by omega : 2 ≤ d) t u ht hnt F hF hSym hnd (card_parityLabels d 0) hU hM'
  obtain ⟨S,hS,hSimple,hcenter,hD⟩ := actual_split_rank_three_core_degrees hK hd hPow A hA Q hO
    hTrans (hAlt A hA hO hTrans)
  let : S.Normal := hS
  let : IsSimpleGroup S := hSimple
  let : Finite Q := Finite.of_surjective (canonicalLabelProjection t u hnt)
    (canonicalLabelProjection_surjective t u hnt)
  let : Finite S := Finite.of_injective S.subtype Subtype.val_injective
  exact library_clifford_of_actual_v4_normalCore G hG (by omega) hk hWidth B s t
    ht hnt hs hns hI S hcenter hD

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
