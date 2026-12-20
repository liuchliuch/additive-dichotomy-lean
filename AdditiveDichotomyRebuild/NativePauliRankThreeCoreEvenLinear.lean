import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOddSocle
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSingularDivisor
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinear
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSingerOrder

/-! Even-field linear models for the actual rank-three Pauli socle. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliTransitiveCore NativePauliEvenToUnary
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open CFSG.Timmesfeld CFSG.Timmesfeld.Bang QuadraticMap
open scoped BigOperators MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

/-- The actual two quadratic levels and the ambient polar isometries
exclude even-field linear models of degree at least three at prime width. -/
theorem canonical_rank_three_no_even_linear_higher
    {k : ℕ} (hk : 4 ≤ k) (hp : (k+1).Prime) {ε : Bool}
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N)))
    {m f : ℕ} (hm3 : 3 ≤ m) (hmodel : LieModel N .PSL m 2 f) : False := by
  classical
  let d := k+1
  let Q := canonicalLabelQuotient s u hn
  let : Fintype Q := Fintype.ofSurjective (canonicalLabelProjection s u hn)
    (canonicalLabelProjection_surjective s u hn)
  let : Finite N := Subtype.finite
  have hpres (g : Q) (v : HyperbolicSpace d) : A (g.val v) = A v :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) v
  have hT := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k)
    hA s u hn hO hU hm
  have htrans (x y : HyperbolicSpace d) (hx : A x ≠ 0) (hy : A y ≠ 0) :
      ∃ g : Q, g.val x = y :=
    hT x y (fun h => hx (h ▸ map_zero A)) (fun h => hy (h ▸ map_zero A))
      (((zero_or_one_zmod (A x)).resolve_left hx).trans
        ((zero_or_one_zmod (A y)).resolve_left hy).symm)
  have hAut := (sign_factor_dvd_card_of_nonsingular_transitive hA Q.subtype hpres htrans).trans
    (Subgroup.card_dvd_of_injective _ hfaith)
  let B := polarBilin A
  have hB : B.Nondegenerate := standard_quadratic_nondegenerate (by omega : 1 ≤ k) hA
  have hAlt : B.IsAlt := by
    intro v
    change polarBilin A v v = 0
    rw [polarBilin_apply_apply,polar_self]
    exact (show ∀ t : ZMod 2, 2 • t = 0 by decide) (A v)
  let J := TauCeti.BilinForm.isometryGroup B
  have hle : Q ≤ J := by
    intro g hg
    apply TauCeti.BilinForm.mem_isometryGroup_iff.mpr
    intro v w
    have he := TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO hg)
    simp only [B,polarBilin_apply_apply,polar,← map_add g,he]
  have hdim : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [d,BinarySpace,two_mul]
  obtain ⟨EJ⟩ := BinaryStabilizer.nonempty_isometryGroup_mulEquiv_statedSp hAlt hB hdim
  let j := (Subgroup.inclusion hle).comp N.subtype
  have hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)) := by
    rw [← Nat.card_congr EJ.toEquiv]
    exact Subgroup.card_dvd_of_injective j ((Subgroup.inclusion_injective hle).comp N.subtype_injective)
  have hf := hmodel.admissible.2.1
  have hparams : f = 2 ∧ m = d := by
    cases ε
    · obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
      have hrdvd := (hr.dvd_add_one_iff (by omega : 0 < 2*d) d).mpr
        ⟨dvd_refl _,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
      exact even_linear_parameters_of_primitive_aut_divisor hp (by omega) hm3 hf hmodel hSp hr
        (hrdvd.trans (by simpa using hAut))
    · have hd6 : d ≠ 6 := fun he => (by decide : ¬ Nat.Prime 6) (he ▸ hp)
      obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := d) (by omega) hd6
      obtain ⟨z,hz⟩ := exists_isPrimitivePrimeDivisor (k := 2*k) (by omega) (by omega)
      have hsing (x y : HyperbolicSpace d) (hx : x ≠ 0) (hy : y ≠ 0)
          (hxA : A x = 0) (hyA : A y = 0) : ∃ g : Q, g.val x = y :=
        hT x y hx hy (hxA.trans hyA.symm)
      have hprev := (preceding_rank_factor_dvd_card_of_singular_transitive (by omega) hA
        Q.subtype hpres hsing).trans (Subgroup.card_dvd_of_injective _ hfaith)
      have hzdvd := (hz.dvd_add_one_iff (by omega : 0 < 2*k) k).mpr
        ⟨dvd_refl _,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
      have hz' : IsPrimitivePrimeDivisor z (2*(d-1)) := by simpa [d] using hz
      exact even_linear_parameters_of_split_primitive_divisors hp (by omega) hm3 hf hmodel hSp hr
        (hr.dvd.trans (by simpa using hAut)) hz' (hzdvd.trans (by simpa using hprev))
  obtain ⟨rfl,hm'⟩ := hparams
  subst m
  obtain ⟨r,t,hr,ht,g,hg⟩ := exists_primitive_pair_order_of_linear_four hp (by omega) hmodel
  let E := LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (HyperbolicSpace d)
  let ρ := E.symm.toMonoidHom.comp (Q.subtype.comp N.subtype)
  have hρ : Function.Injective ρ := E.symm.injective.comp
    (Q.subtype_injective.comp N.subtype_injective)
  have hc : ∀ x y, B ((ρ g).val x) ((ρ g).val y) = B x y := by
    intro x y
    change B (g.val.val x) (g.val.val y) = B x y
    exact TauCeti.BilinForm.mem_isometryGroup_iff.mp (hle g.val.property) x y
  exact binary_symplectic_excludes_primitive_pair (by omega) hdim hr ht B hB (ρ g) hc
    ((orderOf_injective ρ hρ g).trans hg)

/-- The alternating wire action excludes the even degree-two linear models. -/
theorem no_even_psl_two_of_alternating_wire {N : Type} [Group N] [Finite N]
    {d f : ℕ} (hd : 5 ≤ d) (hmodel : LieModel N .PSL 2 2 f)
    (a : alternatingGroup (Fin (d+1)) →* N) (ha : Function.Injective a) : False := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨K,hKfield,hKfinite,hK,⟨e⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel hmodel
  let : Field K := hKfield
  let : Finite K := hKfinite
  have hf := hmodel.admissible.2.1
  have hsmall := hmodel.admissible.2.2.2.1
  have hf2 : 2 ≤ f := by
    by_contra h
    have h1 : f = 1 := by omega
    exact hsmall (by simp [h1])
  by_cases hf3 : 3 ≤ f
  · have hK7 : 7 ≤ Nat.card K := by
      rw [hK]
      exact (by decide : 7 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) hf3)
    have hcop : Nat.Coprime 3 (Nat.card K) := by
      rw [hK]
      exact (by decide : Nat.Coprime 3 2).pow_right _
    let T := CFSG.BenderSuzuki.MatrixGroups.PSL2MatrixGroup K
    let b : N ≃* T := e.trans (LinearCover.projectiveSpecialLinearEquivProjectiveSL 2 K).symm
    let R := (default : Sylow 3 T)
    have hc : IsCyclic R := CFSG.GorensteinWalter.psl2_sylow_isCyclic_of_coprime_field_card
      K hK hK7 3 (by decide) hcop R
    have hr : CFSG.Open.pRank 3 (R : Subgroup T) ≤ 1 :=
      CFSG.SectionRank.pRank_le_one_of_isCyclic Nat.prime_three hc
    rw [(CFSG.SectionRank.pRank_sylow R).1] at hr
    have hl := CFSG.SectionRank.pRank_top_le_of_injective (by decide : 1 < 3)
      (b.toMonoidHom.comp a) (b.injective.comp ha)
    have hAlt : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup (alternatingGroup (Fin (d+1)))) :=
      CFSG.SectionRank.le_pRank (by decide : 1 < 3) le_top
        (CFSG.SectionRank.isElemAbelian_sylowThreeAlt (by omega))
        (CFSG.SectionRank.card_sylowThreeAlt (by omega))
    omega
  have h2 : f = 2 := by omega
  subst f
  have hN := (linear_model_outer_two_part_bound N 2 2 2
    (hmodel.statedClassicalModel_of_ne_zero (by decide))).1
  have hN60 : Nat.card N = 60 := by
    rw [hN,show Finset.Icc 2 2 = {2} from Finset.Icc_self 2]
    decide
  let T := CFSG.SectionRank.sylowThreeAlt (n := d+1) (by omega)
  have hTdvd := Subgroup.card_dvd_of_injective (a.comp T.subtype) (ha.comp T.subtype_injective)
  rw [show Nat.card T = 3^2 from CFSG.SectionRank.card_sylowThreeAlt (by omega),hN60] at hTdvd
  exact (by decide : ¬ (9:ℕ) ∣ 60) hTdvd

/-- In the original physical parity sector the alternating wire subgroup
also rules out the remaining degree-two even linear models. -/
theorem canonical_physical_rank_three_no_even_linear
    (G : GateLibrary) {k : ℕ} (hk : 4 ≤ k) (hp : (k+1).Prime) {ε : Bool} {e : Bit}
    [Fintype (widthGroup G (k+2))]
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) (parityLabels (k+2) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+2) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn ≤
      TauCeti.QuadraticMap.orthogonalGroup A)
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue
      (parityWidthRepresentation G (k+2) e hP)) = 3)
    (N : Subgroup (canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn)) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N)))
    {m f : ℕ} : ¬ LieModel N .PSL m 2 f := by
  intro hmodel
  let u := parityWidthRepresentation G (k+2) e hP
  by_cases hm3 : 3 ≤ m
  · have hU (g : widthGroup G (k+2)) : FiniteFormExtension.IsUnitaryMatrix (u g : Mat (parityLabels (k+2) e)) := by
      change FiniteFormExtension.IsUnitaryMatrix (parityWidthRepresentation G (k+2) e hP g : Mat (parityLabels (k+2) e))
      rw [← paritySectorUnitary_toUnits G hP g]
      let U := paritySectorUnitary G (k+2) e hP g
      change FiniteFormExtension.IsUnitaryMatrix U.val
      exact ⟨Matrix.mem_unitaryGroup_iff'.mp U.property,Matrix.mem_unitaryGroup_iff.mp U.property⟩
    exact canonical_rank_three_no_even_linear_higher hk hp A hA s u hn hO hU hm N hfaith hm3 hmodel
  have h2 := hmodel.admissible.2.2.1
  have hm2 : m = 2 := by omega
  subst m
  let Q := canonicalLabelQuotient s u hn
  let : Finite Q := Finite.of_surjective (canonicalLabelProjection s u hn)
    (canonicalLabelProjection_surjective s u hn)
  let : Finite N := Subtype.finite
  let : Group.IsSolvable (Outer N) :=
    CFSG.ComponentClassification.CatalogueSchreierAssembly.classical_model_outer_solvable
      (hmodel.statedClassicalModel_of_ne_zero (by decide))
  let W := canonicalRankThreeWireAction G hP s hn
  have hW := canonicalRankThreeWireAction_injective G (by omega : 4 ≤ k+1) hP s hn
  let Alt := alternatingGroup (Fin (k+2))
  let : Group.IsPerfect Alt := ⟨commutator_alternatingGroup_eq_top (by rw [Nat.card_fin]; omega)⟩
  let w := W.comp Alt.subtype
  have hw := perfect_image_le_faithful_normal hfaith w
  let a := w.codRestrict N (fun x => hw ⟨x,rfl⟩)
  have ha : Function.Injective a := fun x y he =>
    Alt.subtype_injective (hW (congrArg Subtype.val he))
  exact no_even_psl_two_of_alternating_wire (d := k+1) (by omega) hmodel a ha

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
