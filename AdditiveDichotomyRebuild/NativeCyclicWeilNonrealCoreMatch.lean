import AdditiveDichotomyRebuild.NativeCyclicWeilPairedClassifications
import AdditiveDichotomyRebuild.NativeCyclicWeilClassifiedSector
import AdditiveDichotomyRebuild.NativeCanonicalWeilGivenCharge

/-! Recognize one nonreal Weil constituent over the actual ordinary
residual cover, keeping the label of each original projective element. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilFusion

open Matrix GateSemantics ProjectiveTower Representation
open NativeCyclicChargeNormalizer NativeCanonicalWeilOrbits NativeCanonicalWeilTypes
open NativeCanonicalPauliFrame NativePauliNormalizerTrace NativeCanonicalWeilCenter
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeFiniteFourthMomentAlmostSimple NativeResidualAlmostSimple
open NativeResidualTensorFactorsCentral (simple_perfect)
open NativeResidualAlmostSimpleOuter (quotientOuterHom_injective)
open NativeDihedralSocleExtraction NativeWeilFusionCapacity NativePauliRankThreeCore
open CFSG.Quasithin CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open CFSG.Blueprint
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- The projective image of a genuine residual cover is the actual
simple socle of any surjective source image with the given Lie model. -/
theorem projective_range_of_residual_cover_of_almostSimple
    {Γ L H : Type} [Group Γ] [Finite Γ] [Group L] [Finite L] [Group H]
    (φ : Γ →* L) (hφ : Function.Surjective φ)
    (B : AlmostSimpleData (L ⧸ Subgroup.center L)) {n : ℕ} (hn : 8 ≤ n)
    (hModel : LieModel B.simpleSubgroup .PSU n 2 1)
    (u : H →* WidthResidual Γ) (hu : Function.Surjective u) :
    ((QuotientGroup.mk' (Subgroup.center L)).comp (φ.comp ((WidthResidual Γ).subtype.comp u))).range =
      B.simpleSubgroup := by
  let Q := L ⧸ Subgroup.center L
  let N := B.simpleSubgroup
  letI : N.Normal := B.minimalNormal.1
  letI : IsSimpleGroup N := B.simple
  letI : Group.IsPerfect N := simple_perfect N B.nonabelian
  have hClass := hModel.statedClassicalModel_of_ne_zero (by omega)
  letI : Group.IsSolvable (NativeResidualAlmostSimpleOuter.Outer B.simpleSubgroup) :=
    CFSG.ComponentClassification.CatalogueSchreierAssembly.classical_model_outer_solvable hClass
  letI : Group.IsSolvable (Q ⧸ N) :=
    Group.isSolvable_of_isSolvable_injective (quotientOuterHom_injective B)
  let f := (QuotientGroup.mk' (Subgroup.center L)).comp φ
  have hf : Function.Surjective f := (QuotientGroup.mk'_surjective _).comp hφ
  have hMap : (WidthResidual Γ).map f = N := by
    rw [WidthResidual,map_perfectCore,Subgroup.map_top_of_surjective f hf,←WidthResidual,
      widthResidual_eq_of_solvable_quotient N]
  change (f.comp ((WidthResidual Γ).subtype.comp u)).range = N
  rw [←hMap]
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨(u g).val,(u g).property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨g,hg⟩ := hu ⟨x,hx⟩
    exact ⟨g,congrArg (fun y : WidthResidual Γ => f y.val) hg⟩

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The original nonreal moment-two socle matches the given canonical
charge on the same standard SU parameters after one automorphism.
The final Jordan coordinates retain the two possibilities explicitly. -/
theorem moment_two_given_charge_jordan
    (hF : Nat.card F = 4) {Γ : Type} [Group Γ] [Fintype Γ] {n d : ℕ}
    (he : Even n) (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    (M : CyclicMomentTwoSocle A n)
    (u : StandardSU F n →* WidthResidual (Γ)) (hu : Function.Surjective u)
    (ζ : ℂ) (hζ : ζ^3 = 1) (hζ₀ : ζ ≠ 1)
    (w : Fˣ) (hw : w ≠ 1) (W : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw W g)) :
    let κ := cubicChargeIndex n ζ
    ∃ (β : MulAut (StandardSU F n)) (b : Module.Basis (Fin d) ℂ (κ → ℂ)) (D : MatUnit (Fin d)),
      (∀ g, jordanTargetCoordinates b (actualChargeMatrixHom ρ hρ ζ (β g)).val =
        D.val * (A (u g).val).val * (D⁻¹).val) ∨
      (∀ g, jordanTargetCoordinates b (actualChargeMatrixHom ρ hρ ζ (β g)).val =
        (D.val * (A (u g⁻¹).val).val * (D⁻¹).val).transpose) := by
  classical
  have he₀ := he
  obtain ⟨r,hr⟩ := he
  have hnEq : n = 2*r+0 := by omega
  clear hr
  subst n
  let h : UnitaryFieldData 2 1 F := fourField hF
  let B := M.image.projectiveGroup
  let φ := A.rangeRestrict
  let γ := φ.comp ((WidthResidual Γ).subtype.comp u)
  let L := A.range
  let η := L.subtype
  have hRank := M.rank_ge
  have hCard : 2 ≤ Fintype.card (Fin d) := by rw [Fintype.card_fin]; have := M.degree_ge; omega
  obtain ⟨e⟩ := psu_two_hypPSU_over_given_field (r:=r) (ε:=0) h hRank M.lieModel
  obtain ⟨T,ηRoot,hT,hηRoot,hInner,_⟩ := psu_two_actual_line_transvections_for_unitary_model B
    (MulEquiv.refl _) (by omega : 1≤r) (by decide : (0:ℕ)≤1) hRank M.lieModel h e
  let p : Placement 4 (2*r+0) := Fin.castLEEmb (by omega)
  obtain ⟨J,«Π»,U,hU,hC,b,D,S,hJ,_,hSAct,hS,_,hMatch⟩ :=
    psu_two_moment_two_canonical_socle η Subtype.val_injective hCard M.moment B (MulEquiv.refl _)
      h (by decide : (0:ℕ)≤1) hRank M.lieModel hF w hw p ζ hζ hζ₀ e T ηRoot
      (fun t => (hT t).1) (fun t => (hT t).2.1) (fun t => (hT t).2.2) hηRoot hInner
  letI := standardSU_isPerfect hF (by omega : 4≤2*r+0)
  have hγ := projective_range_of_residual_cover_of_almostSimple φ A.rangeRestrict_surjective
    B hRank M.lieModel u hu
  obtain ⟨ℓ,hℓ,hℓsurj⟩ := factor_given_perfect_cover_into_socleLift B γ hγ
  let q := e.toMonoidHom.comp ((socleLiftProjection B).comp ℓ)
  have hq : Function.Surjective q := e.surjective.comp hℓsurj
  have hs (g : StandardSU F (2*r+0)) (z : hypSU h r 0) (hz : hypProj h r 0 z = q g) :
      project ((S.comp γ) g) = cubicChargeProjectiveAction ζ «Π» U hU hC z := by
    have hh : (ℓ g).val = γ g := DFunLike.congr_fun hℓ g
    change project (S (γ g)) = _
    rw [←hh]
    exact hMatch (ℓ g) z hz
  obtain ⟨β,hβ⟩ := given_standardSU_charge_reparameterization h hRank he₀ hF w hw ζ J hJ «Π» U hU hC hSAct
    W ρ hρ hAct q hq (S.comp γ) hs
  refine ⟨β,b,D,?_⟩
  have hall (g : StandardSU F (2*r+0)) : S (γ g) = actualChargeMatrixHom ρ hρ ζ (β g) :=
    DFunLike.congr_fun hβ g
  rcases hS with hS | hS
  · exact Or.inl (fun g => by rw [←hall]; exact hS (γ g))
  · refine Or.inr (fun g => ?_)
    rw [←hall]
    have hh := hS (γ g)
    rw [←map_inv γ] at hh
    exact hh

/-- The specialization to the original even cyclic width. -/
theorem native_moment_two_given_charge_jordan
    (hF : Nat.card F = 4) (G : GateLibrary) {n d : ℕ} [Fintype (widthGroup G n)]
    (he : Even n) (A : widthGroup G n →* Matrix.unitaryGroup (Fin d) ℂ)
    (M : CyclicMomentTwoSocle A n)
    (u : StandardSU F n →* WidthResidual (widthGroup G n)) (hu : Function.Surjective u)
    (ζ : ℂ) (hζ : ζ^3 = 1) (hζ₀ : ζ ≠ 1)
    (w : Fˣ) (hw : w ≠ 1) (W : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw W g)) :
    let κ := cubicChargeIndex n ζ
    ∃ (β : MulAut (StandardSU F n)) (b : Module.Basis (Fin d) ℂ (κ → ℂ)) (D : MatUnit (Fin d)),
      (∀ g, jordanTargetCoordinates b (actualChargeMatrixHom ρ hρ ζ (β g)).val =
        D.val * (A (u g).val).val * (D⁻¹).val) ∨
      (∀ g, jordanTargetCoordinates b (actualChargeMatrixHom ρ hρ ζ (β g)).val =
        (D.val * (A (u g⁻¹).val).val * (D⁻¹).val).transpose)  :=
  moment_two_given_charge_jordan hF he A M u hu ζ hζ hζ₀ w hw W ρ hρ hAct

end
end AdditiveDichotomyRebuild.NativeCyclicWeilFusion
