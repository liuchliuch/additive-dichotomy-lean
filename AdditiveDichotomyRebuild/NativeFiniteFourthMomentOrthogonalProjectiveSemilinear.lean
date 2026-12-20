import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalProjectivePlane
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalSemilinearRoot
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherOrbit
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataNative
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataSemilinear

/-! The semilinear singular-plane stabilizer controls the long-root orbit in
the projected automorphisms of the original even-dimensional orthogonal socle. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativeExtraspecialOperatorBasis
open NativeFiniteFourthMomentEvenOrthogonalWeights NativeCoprimeCentralRootLift PSUOddHigher
open NativeFiniteFourthMomentOddOrthogonalWeights NativeFiniteFourthMomentOrthogonalProjectiveWeights
open NativeFiniteFourthMomentOrthogonalSemilinearRoot
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.ClassicalGroups.Orthogonal CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open CFSG.LieType.Universal.Spin QuadraticMap Module
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

section Geometry

variable {K : Type} [Field K] [Finite K] {m : ℕ}
variable {Q : QuadraticForm K (Fin m → K)}

private def planeMap (g : similarityPairs Q) (X : singularSubspaces Q 2) :
    singularSubspaces Q 2 := by
  let f := coordinateSemilinearLinearMap g.val
  let W := X.val.map f
  have hf : Function.Injective f := (coordinateSemilinearMap g.val).injective
  letI : Finite (Fin m → K) := inferInstance
  have hCard : Nat.card X.val = Nat.card W :=
    Nat.card_congr (Equiv.Set.image f (X.val : Set (Fin m → K)) hf)
  rw [Module.natCard_eq_pow_finrank (K := K) (V := X.val),
    Module.natCard_eq_pow_finrank (K := K) (V := W)] at hCard
  refine ⟨W,?_,?_⟩
  · exact (Nat.pow_right_injective (Finite.one_lt_card (α := K)) hCard).symm.trans X.property.1
  · rintro _ ⟨x,hx,rfl⟩
    change Q (coordinateSemilinearMap g.val x) = 0
    rw [multiplier_spec,X.property.2 x hx,map_zero,mul_zero]

private def planeAction (Q : QuadraticForm K (Fin m → K)) :
    MulAction (similarityPairs Q) (singularSubspaces Q 2) where
  smul := planeMap
  one_smul X := by
    apply Subtype.ext
    ext y
    change (∃ x ∈ X.val, coordinateSemilinearMap (1 : coordinateSemilinearGroup m K) x = y) ↔
      y ∈ X.val
    simp [coordinateSemilinearMap_one]
  mul_smul g h X := by
    apply Subtype.ext
    ext y
    change (∃ x ∈ X.val, coordinateSemilinearMap (g.val*h.val) x = y) ↔
      ∃ z ∈ (planeMap h X).val, coordinateSemilinearMap g.val z = y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨coordinateSemilinearMap h.val x,⟨x,hx,rfl⟩,
        (coordinateSemilinearMap_mul g.val h.val x).symm⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,coordinateSemilinearMap_mul g.val h.val x⟩

private def singularRootPlane {P L : HypPair Q} (h : P.Orth L) :
    singularSubspaces Q 2 := by
  refine ⟨Submodule.span K {P.e,L.e},?_,?_⟩
  · have hi : LinearIndependent K ![P.e,L.e] :=
      linearIndependent_pair_of_polar (z₁ := P.f) (z₂ := L.f)
        (by rw [P.polar_ef]; exact one_ne_zero)
        (by rw [polar_comm Q L.e P.f,h.fe]) (by rw [L.polar_ef]; exact one_ne_zero)
    rw [← Matrix.range_cons_cons_empty P.e L.e ![],finrank_span_eq_card hi,Fintype.card_fin]
  · intro x hx
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hx
    rw [QuadraticMap.map_add Q,QuadraticMap.map_smul,QuadraticMap.map_smul,P.Q_e,L.Q_e,
      polar_smul_left_eq,polar_smul_right_eq,h.ee]
    simp

/-- A semilinear similitude fixing the singular plane preserves its root line. -/
private theorem planeMap_conjugates_root {P L : HypPair Q} (h : P.Orth L)
    (g : similarityPairs Q) (hg : planeMap g (singularRootPlane h) = singularRootPlane h)
    (t : K) :
    ∃ s : K, matrixConjugation g.val (matrixLinearIso.symm (eichler Q P.e (t • L.e))) =
      matrixLinearIso.symm (eichler Q P.e (s • L.e)) := by
  let C := coordinateSemilinearMap g.val
  let W := (singularRootPlane h).val
  have hW : W.map (coordinateSemilinearLinearMap g.val) = W := congrArg Subtype.val hg
  have hu : C P.e ∈ W := by
    rw [← hW]
    exact ⟨P.e,Submodule.subset_span (by simp),rfl⟩
  have hv : C L.e ∈ W := by
    rw [← hW]
    exact ⟨L.e,Submodule.subset_span (by simp),rfl⟩
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hu
  obtain ⟨c,d,hcd⟩ := Submodule.mem_span_pair.mp hv
  let r : K := (multiplier Q g : K)⁻¹ * g.val.right t
  let s := (a*d-b*c)*r
  refine ⟨s,?_⟩
  rw [matrixConjugation_eichler Q g P.Q_e L.Q_e h.ee]
  apply congrArg matrixLinearIso.symm
  change eichler Q (C P.e) (r • C L.e) = eichler Q P.e (s • L.e)
  have hP : polar Q (C P.e) (r • C L.e) = 0 := by
    change polar Q (coordinateSemilinearMap g.val P.e) (r • coordinateSemilinearMap g.val L.e) = 0
    rw [polar_smul_right_eq,polar_semilinear_similarity Q g,h.ee,map_zero,mul_zero,mul_zero]
  have hP' : polar Q P.e (s • L.e) = 0 := by rw [polar_smul_right_eq,h.ee,mul_zero]
  have hU : Q (C P.e) = 0 := X_zero hu
  have hV : Q (r • C L.e) = 0 := X_zero (W.smul_mem r hv)
  have hV' : Q (s • L.e) = 0 := by rw [QuadraticMap.map_smul,L.Q_e,smul_zero]
  apply LinearEquiv.ext
  intro x
  rw [eichler_apply hU hP,eichler_apply P.Q_e hP',hV,hV',← hab,← hcd]
  simp only [polar_add_right,polar_smul_right_eq,zero_mul,add_zero]
  dsimp [s]
  module
where
  X_zero {x : Fin m → K} (hx : x ∈ (singularRootPlane h).val) :
      Q x = 0 := (singularRootPlane h).property.2 x hx

end Geometry

section Actual

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- When the actual projective socle has the full semilinear similarity
image, its long-root average is indexed by singular planes in the ambient group. -/
theorem projectiveOrthogonal_semilinear_plane_moment_bounds
    {p : ℕ} {K : Type} [Field K] [Finite K] [CharP K p] {m : ℕ}
    {Q : QuadraticForm K (Fin m → K)} (hQ : (polarBilin Q).Nondegenerate)
    {P P₁ P₂ : HypPair Q} (h₁ : P.Orth P₁) (h₂ : P.Orth P₂) (h₁₂ : P₁.Orth P₂)
    (hE : ⁅TauCeti.QuadraticMap.orthogonalGroup Q,TauCeti.QuadraticMap.orthogonalGroup Q⁆ =
      elementaryGroup Q) (r : ℕ) (hGeom : (matrixProjectiveImage Q).index≤r)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (e : A.simpleSubgroup ≃* matrixProjectiveDerived Q)
    (hd : 3 ≤ Fintype.card ι)
    (hp : p.Prime) (hp₂ : p ≠ 2) (hpC : Nat.Coprime p (Nat.card (socleLiftProjection A).ker))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    (Fintype.card ι*(Fintype.card ι-1)-2 ≤ 2*(r*Nat.card (singularSubspaces Q 2))) ∧
    (FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 →
      Fintype.card ι^2-1 ≤ r*Nat.card (singularSubspaces Q 2)) := by
  classical
  let M := matrixNativeElementaryEquiv Q hE
  let D := matrixNativeProjectiveEquiv Q hE
  let eN := e.trans D
  let E := socleLift A
  let πSoc := socleLiftProjection A
  let π := eN.toMonoidHom.comp πSoc
  have hπ : Function.Surjective π := eN.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker = πSoc.ker := by ext x; exact eN.map_eq_one_iff
  have hCent : π.ker ≤ Subgroup.center E := by rw [hker]; exact socleLiftProjection_ker_central A
  have hC : Nat.Coprime p (Nat.card π.ker) := by rwa [hker]
  let U := orthogonalProjectivePointLift P π hπ hCent hp hC
  have hU (z : P.perp) : π (U (Multiplicative.ofAdd z)) = projectivePointRoot P (Multiplicative.ofAdd z) ∧
      U (Multiplicative.ofAdd z)^p = 1 := orthogonalProjectivePointLift_spec P π hπ hCent hp hC z
  have h1e : P₁.e ∈ P.perp := HypPair.mem_perp.mpr ⟨h₁.ee,h₁.fe⟩
  have h1f : P₁.f ∈ P.perp := HypPair.mem_perp.mpr ⟨h₁.ef,h₁.ff⟩
  have h2e : P₂.e ∈ P.perp := HypPair.mem_perp.mpr ⟨h₂.ee,h₂.fe⟩
  have h2f : P₂.f ∈ P.perp := HypPair.mem_perp.mpr ⟨h₂.ef,h₂.ff⟩
  let L := P₁.restrict h1e h1f
  let L' := P₂.restrict h2e h2f
  have hLL' : L.Orth L' := h₁₂.restrict h1e h1f h2e h2f
  let β₀ := U.comp (scalarParameterLine (K := K) L.e)
  let β := E.subtype.comp β₀
  let σ := (MultiplicityBellForms.representation ρ).comp E.subtype
  have hσ : Function.Injective σ := by
    intro x y h
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective h
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨⟨v,hv,hFix⟩,hMove⟩ :=
    orthogonalProjectiveRootLine_has_fixed_and_moved hQ P hLL' π hπ hCent hp hp₂ hC σ hσ
  have hAvg : ∀ c : ℂ, representedRootAverage ρ β ≠ c • 1 :=
    representedRootAverage_nonscalar_of_fixed_and_moved ρ β v hv hFix hMove
  letI : A.simpleSubgroup.Normal := A.minimalNormal.1
  letI : E.Normal := inferInstance
  let φ := (conjugationModel A.simpleSubgroup e).comp (QuotientGroup.mk' (Subgroup.center G))
  let C := matrixProjectiveConjugationHom Q
  letI : Finite (MulAut (matrixProjectiveDerived Q)) := inferInstance
  letI : MulAction (similarityPairs Q) (singularSubspaces Q 2) := planeAction Q
  let X := singularRootPlane h₁
  let J₀ := MulAction.stabilizer (similarityPairs Q) X
  let J₁ := J₀.map C
  let J := J₁.comap φ
  letI : Finite (Submodule K (Fin m → K)) :=
    Finite.of_injective (fun W : Submodule K (Fin m → K) => (W : Set (Fin m → K)))
      SetLike.coe_injective
  have hJ₀ : J₀.index ≤ Nat.card (singularSubspaces Q 2) := by
    rw [MulAction.index_stabilizer,← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hJ₀pos : 0<J₀.index := by
    rw [MulAction.index_stabilizer,←Nat.card_coe_set_eq]
    letI : Nonempty (MulAction.orbit (similarityPairs Q) X) :=
      ⟨⟨X,MulAction.mem_orbit_self X⟩⟩
    exact Nat.card_pos
  have hJ₁ : J₁.index ≤ r*J₀.index := by
    change (J₀.map C).index≤_
    rw [Subgroup.index_map]
    have hRatio : (J₀ ⊔ C.ker).index ≤ J₀.index :=
      Nat.le_of_dvd hJ₀pos (Subgroup.index_dvd_of_le le_sup_left)
    exact (Nat.mul_le_mul hRatio hGeom).trans_eq (mul_comm _ _)
  have hIndex : J.index ≤ r*Nat.card (singularSubspaces Q 2) := by
    change (J₁.comap φ).index ≤ _
    rw [Subgroup.index_comap]
    have hrel : J₁.relIndex φ.range ≤ J₁.index := by
      simpa only [Subgroup.relIndex_top_right] using
        (Subgroup.relIndex_le_of_le_right (H := J₁) (K := φ.range) le_top
          (by simpa only [Subgroup.relIndex_top_right] using J₁.index_ne_zero_of_finite))
    exact hrel.trans (hJ₁.trans (Nat.mul_le_mul_left _ hJ₀))
  let pr (z : Multiplicative K) := e (πSoc (β₀ z))
  let B (z : Multiplicative K) := M.symm (pointRoot P (Multiplicative.ofAdd (z.toAdd • L.e)))
  have hpr (z) : pr z = matrixProjectiveProjection Q (B z) := by
    apply D.injective
    change D (e (πSoc (β₀ z))) = D (matrixProjectiveProjection Q (B z))
    rw [matrixNativeProjectiveEquiv_mk,show M (B z)=pointRoot P
      (Multiplicative.ofAdd (z.toAdd • L.e)) from M.apply_symm_apply _]
    exact (hU (z.toAdd • L.e)).1
  have hB (z) : (B z).val = matrixLinearIso.symm (eichler Q P.e (z.toAdd • P₁.e)) := by
    apply matrixLinearIso.injective
    have h := matrixNativeElementaryEquiv_val Q hE (B z)
    change (M (B z)).val = matrixLinearIso (B z).val at h
    rw [show M (B z) = pointRoot P (Multiplicative.ofAdd (z.toAdd • L.e)) from
      M.apply_symm_apply _] at h
    rw [MulEquiv.apply_symm_apply]
    exact h.symm
  have hpri : Function.Injective pr := by
    intro z z' hz
    have hq : π (β₀ z)=π (β₀ z') := congrArg D hz
    change π (U (Multiplicative.ofAdd (z.toAdd • L.e))) =
      π (U (Multiplicative.ofAdd (z'.toAdd • L.e))) at hq
    rw [(hU (z.toAdd • L.e)).1,(hU (z'.toAdd • L.e)).1] at hq
    have h := projectivePointRoot_injective hQ P hp hp₂ hq
    exact Multiplicative.toAdd.injective (smul_left_injective K L.e_ne_zero
      (congrArg Multiplicative.toAdd h))
  have hN : ∀ g ∈ J, ∃ κ : Equiv.Perm (Multiplicative K), ∀ z,
      g*β z*g⁻¹ = β (κ z) := by
    intro g hg
    obtain ⟨u,hu,huφ⟩ : ∃ u ∈ J₀, C u = φ g := hg
    have hPlane : planeMap u X = X := hu
    have he (z : Multiplicative K) : ∃ z' : Multiplicative K, pr z' = φ g (pr z) := by
      obtain ⟨s,hs⟩ := planeMap_conjugates_root h₁ u hPlane z.toAdd
      refine ⟨Multiplicative.ofAdd s,?_⟩
      rw [← huφ,hpr,hpr]
      change _ = matrixProjectiveConjugation Q u (matrixProjectiveProjection Q (B z))
      rw [matrixProjectiveConjugation_mk]
      apply congrArg (matrixProjectiveProjection Q)
      apply Subtype.ext
      change (B (Multiplicative.ofAdd s)).val = matrixConjugation u.val (B z).val
      simpa only [hB,_root_.toAdd_ofAdd] using hs.symm
    choose k hk using he
    have hki : Function.Injective k := by
      intro z z' hz
      exact hpri ((φ g).injective ((hk z).symm.trans ((congrArg pr hz).trans (hk z'))))
    let κ : Equiv.Perm (Multiplicative K) :=
      Equiv.ofBijective k ⟨hki,Finite.surjective_of_injective hki⟩
    refine ⟨κ,fun z => ?_⟩
    let x := MulAut.conjNormal (H := E) g (β₀ z)
    have hx : e (πSoc x) = φ g (pr z) := by
      simp only [φ,pr,conjugationModel,MonoidHom.comp_apply,MonoidHom.coe_mk,
        OneHom.coe_mk,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
      congr 1
    have hPow (z) : (β₀ z)^p = 1 := (hU (z.toAdd • L.e)).2
    have hxPow : x^p = 1 := by rw [← map_pow,hPow,map_one]
    exact congrArg Subtype.val (unique_pow_lift (socleLiftProjection_ker_central A) hpC
      (e.injective (hx.trans (hk z).symm)) hxPow (hPow (κ z)))
  exact ⟨(fourthMoment_degree_le_rootNormalizer_index ρ hd β J hN hAvg hm).trans
    (Nat.mul_le_mul_left 2 hIndex), fun h =>
      (ordinaryMoment_degree_sq_le_rootNormalizer_index ρ (by omega) β J hN hAvg h).trans hIndex⟩

end Actual
end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
