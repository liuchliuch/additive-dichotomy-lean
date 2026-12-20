import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalRootSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalPlaneCount
import CFSG.ClassicalGroups.Orthogonal.OmegaSiegelRoot
import Mathlib.LinearAlgebra.FixedSubmodule

/-! A singular two-plane stabilizer normalizes the actual long-root
subgroup of the perfect characteristic-two orthogonal lift. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativeExtraspecialOperatorBasis
open NativeFiniteFourthMomentEvenOrthogonalWeights NativeCoprimeCentralRootLift PSUOddHigher
open NativePauliTransitiveCore (even_orthogonal_minus_outer_control even_orthogonal_plus_outer_control)
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.ClassicalGroups.Orthogonal CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open CFSG.LieType.Universal.Spin QuadraticMap Module
open scoped Pointwise Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

section Plane

variable {K V : Type} [Field K] [Finite K] [CharP K 2]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- The two first singular directions from orthogonal hyperbolic pairs
span a literal singular two-plane. -/
private def rootPlane {P P₁ : HypPair Q} (h : P.Orth P₁) : singularSubspaces Q 2 :=
  ⟨Submodule.span K {P.e,P₁.e}, by
    constructor
    · have hli : LinearIndependent K ![P.e,P₁.e] :=
        linearIndependent_pair_of_polar (z₁ := P.f) (z₂ := P₁.f)
          (by rw [P.polar_ef]; exact one_ne_zero)
          (by rw [polar_comm Q P₁.e P.f,h.fe]) (by rw [P₁.polar_ef]; exact one_ne_zero)
      rw [← Matrix.range_cons_cons_empty P.e P₁.e ![],finrank_span_eq_card hli,Fintype.card_fin]
    · intro x hx
      obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hx
      rw [QuadraticMap.map_add Q,QuadraticMap.map_smul,QuadraticMap.map_smul,P.Q_e,P₁.Q_e,
        polar_smul_left_eq,polar_smul_right_eq,h.ee]
      simp⟩

private theorem plane_index_le_singular_plane_count (X : singularSubspaces Q 2) :
    (MulAction.stabilizer (Gom Q) X.val).index ≤ Nat.card (singularSubspaces Q 2) := by
  letI : Finite V := Module.finite_of_finite K
  letI : Finite (Submodule K V) :=
    Finite.of_injective (fun W : Submodule K V => (W : Set V)) SetLike.coe_injective
  have hm (g : Gom Q) : g • X.val ∈ singularSubspaces Q 2 := by
    change X.val.map (g.val : V →ₗ[K] V) ∈ singularSubspaces Q 2
    refine ⟨by rw [LinearEquiv.finrank_map_eq]; exact X.property.1,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    rw [LinearEquiv.coe_coe,map_of_mem (elementaryGroup_le_orthogonalGroup Q g.property)]
    exact X.property.2 v hv
  rw [MulAction.index_stabilizer,← Nat.card_coe_set_eq]
  let ψ : MulAction.orbit (Gom Q) X.val → singularSubspaces Q 2 := fun x =>
    ⟨x.val,by
      obtain ⟨g,hg⟩ := x.property
      change g • X.val = x.val at hg
      rw [← hg]
      exact hm g⟩
  exact Nat.card_le_card_of_injective ψ (by
    intro x y h
    apply Subtype.ext
    have hv := congrArg (fun z : singularSubspaces Q 2 => z.val) h
    change x.val = y.val at hv
    exact hv)

private theorem root_plane_conjugation
    (hQ : (polarBilin Q).Nondegenerate) {P P₁ : HypPair Q} (h : P.Orth P₁)
    (g : Gom Q) (hg : g ∈ MulAction.stabilizer (Gom Q) (rootPlane h).val) :
    ∃ c : K, c ≠ 0 ∧ ∀ t : K,
      g.val * eichler Q P.e (t • P₁.e) * g.val⁻¹ = eichler Q P.e ((c*t) • P₁.e) := by
  have hm : (rootPlane h).val.map (g.val : V →ₗ[K] V) = (rootPlane h).val := by
    change g • (rootPlane h).val = (rootPlane h).val
    exact hg
  have he : g.app P.e ∈ (rootPlane h).val := by
    rw [← hm]
    exact ⟨P.e,Submodule.subset_span (by simp),rfl⟩
  have hf : g.app P₁.e ∈ (rootPlane h).val := by
    rw [← hm]
    exact ⟨P₁.e,Submodule.subset_span (by simp),rfl⟩
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp he
  obtain ⟨c,d,hcd⟩ := Submodule.mem_span_pair.mp hf
  let Δ := a*d-b*c
  have hgO := elementaryGroup_le_orthogonalGroup Q g.property
  have hConj (t : K) :
      g.val * eichler Q P.e (t • P₁.e) * g.val⁻¹ = eichler Q P.e ((Δ*t) • P₁.e) := by
    rw [eichler_conj hgO,map_smul]
    have hge : Q (g.app P.e) = 0 := by rw [show g.app P.e = g.val P.e from rfl,map_of_mem hgO,P.Q_e]
    have hgf : Q (g.app P₁.e) = 0 := by rw [show g.app P₁.e = g.val P₁.e from rfl,map_of_mem hgO,P₁.Q_e]
    have hgpol : polar Q (g.app P.e) (g.app P₁.e) = 0 := by
      change polar Q (g.val P.e) (g.val P₁.e) = 0
      rw [polar_map_of_mem hgO,h.ee]
    change eichler Q (g.app P.e) (t • g.app P₁.e) = _
    have ht₀ : Q (t • g.app P₁.e) = 0 := by rw [QuadraticMap.map_smul,hgf,smul_zero]
    have ht₁ : polar Q (g.app P.e) (t • g.app P₁.e) = 0 := by
      rw [polar_smul_right_eq,hgpol,mul_zero]
    have ht₂ : Q ((Δ*t) • P₁.e) = 0 := by rw [QuadraticMap.map_smul,P₁.Q_e,smul_zero]
    have ht₃ : polar Q P.e ((Δ*t) • P₁.e) = 0 := by
      rw [polar_smul_right_eq,h.ee,mul_zero]
    apply LinearEquiv.ext
    intro v
    rw [eichler_apply hge ht₁,eichler_apply P.Q_e ht₃,ht₀,ht₂]
    rw [← hab,← hcd]
    simp only [polar_add_right,polar_smul_right_eq,zero_mul,add_zero]
    dsimp [Δ]
    module
  refine ⟨Δ,?_,hConj⟩
  intro hzero
  have h1 := hConj 1
  rw [hzero,zero_mul,zero_smul,one_smul,eichler_zero_right] at h1
  have h2 : eichler Q P.e P₁.e = 1 := by
    calc
      _ = g.val⁻¹*(g.val * eichler Q P.e P₁.e * g.val⁻¹)*g.val := by group
      _ = _ := by rw [h1,mul_one,inv_mul_cancel]
  let w : P.perp := ⟨P₁.e,HypPair.mem_perp.mpr ⟨h.ee,h.fe⟩⟩
  have hroot : pointRoot P (Multiplicative.ofAdd w) = pointRoot P 1 := by
    rw [map_one]
    exact Subtype.ext h2
  have hzeroW := congrArg Multiplicative.toAdd ((pointRoot_injective hQ P) hroot)
  exact P₁.e_ne_zero (congrArg Subtype.val hzeroW)

end Plane

section Actual

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The actual long-root average bounds the small fourth-moment
constituent by twice the singular-plane count times the actual socle index. -/
theorem evenOrthogonal_plane_moment_bounds
    {K V : Type} [Field K] [Finite K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate)
    {P P₁ P₂ : HypPair Q} (h₁ : P.Orth P₁) (h₂ : P.Orth P₂) (h₁₂ : P₁.Orth P₂)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (e : A.simpleSubgroup ≃* Gom Q)
    (hd : 3 ≤ Fintype.card ι)
    (hOdd : Odd (Nat.card (socleLiftProjection A).ker))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    (Fintype.card ι*(Fintype.card ι-1)-2 ≤
      2*(A.simpleSubgroup.index*Nat.card (singularSubspaces Q 2))) ∧
    (FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 →
      Fintype.card ι^2-1 ≤ A.simpleSubgroup.index*Nat.card (singularSubspaces Q 2)) := by
  classical
  let E := socleLift A
  let π := e.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := e.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker = (socleLiftProjection A).ker := by ext x; exact e.map_eq_one_iff
  have hCent : π.ker ≤ Subgroup.center E := by
    rw [hker]
    exact socleLiftProjection_ker_central A
  have hC : Nat.Coprime 2 (Nat.card π.ker) := by
    rw [hker]
    exact Nat.coprime_two_left.mpr hOdd
  let U := evenOrthogonalPointLift P π hπ hCent hC
  have hU (z : P.perp) : π (U (Multiplicative.ofAdd z)) = pointRoot P (Multiplicative.ofAdd z) ∧
      U (Multiplicative.ofAdd z)^2 = 1 := evenOrthogonalPointLift_spec P π hπ hCent hC z
  have h1e : P₁.e ∈ P.perp := HypPair.mem_perp.mpr ⟨h₁.ee,h₁.fe⟩
  have h1f : P₁.f ∈ P.perp := HypPair.mem_perp.mpr ⟨h₁.ef,h₁.ff⟩
  have h2e : P₂.e ∈ P.perp := HypPair.mem_perp.mpr ⟨h₂.ee,h₂.fe⟩
  have h2f : P₂.f ∈ P.perp := HypPair.mem_perp.mpr ⟨h₂.ef,h₂.ff⟩
  let L := P₁.restrict h1e h1f
  let L' := P₂.restrict h2e h2f
  have hLL' : L.Orth L' := h₁₂.restrict h1e h1f h2e h2f
  let β₀ := U.comp (scalarLine (K := K) L.e)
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
    evenOrthogonalRootLine_has_fixed_and_moved hQ P hLL' π hπ hCent hC σ hσ
  have hAvg : ∀ c : ℂ, representedRootAverage ρ β ≠ c • 1 :=
    representedRootAverage_nonscalar_of_fixed_and_moved ρ β v hv hFix hMove
  let X := rootPlane h₁
  let J₀ := MulAction.stabilizer (Gom Q) X.val
  let J₁ := J₀.comap e.toMonoidHom
  let q := QuotientGroup.mk' (Subgroup.center G)
  let J := (J₁.map A.simpleSubgroup.subtype).comap q
  have hIndex : J.index ≤ A.simpleSubgroup.index*Nat.card (singularSubspaces Q 2) := by
    have h := plane_index_le_singular_plane_count X
    change ((J₁.map A.simpleSubgroup.subtype).comap q).index ≤ _
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _),
      Subgroup.index_map_subtype,show J₁.index = J₀.index from
        Subgroup.index_comap_of_surjective _ e.surjective]
    exact (mul_comm J₀.index A.simpleSubgroup.index).le.trans (Nat.mul_le_mul_left _ h)
  have hN : ∀ g ∈ J, ∃ u : Equiv.Perm (Multiplicative K), ∀ z, g*β z*g⁻¹ = β (u z) := by
    intro g hg
    obtain ⟨x,hx,hxg⟩ : ∃ x ∈ J₁, (A.simpleSubgroup.subtype x) = q g := hg
    obtain ⟨t,ht⟩ := socleLiftProjection_surjective A x
    have htq : q t.val = q g := (congrArg Subtype.val ht).trans hxg
    have htπ : π t = e x := congrArg e ht
    obtain ⟨c,hc,hLine⟩ := root_plane_conjugation hQ h₁ (e x) hx
    let η : Equiv.Perm (Multiplicative K) :=
      { toFun := fun z => Multiplicative.ofAdd (c*z.toAdd)
        invFun := fun z => Multiplicative.ofAdd (c⁻¹*z.toAdd)
        left_inv := by intro z; exact congrArg Multiplicative.ofAdd (inv_mul_cancel_left₀ hc _)
        right_inv := by intro z; exact congrArg Multiplicative.ofAdd (mul_inv_cancel_left₀ hc _) }
    refine ⟨η,fun z => ?_⟩
    have htN : t*β₀ z*t⁻¹ = β₀ (η z) := by
      change t*U (Multiplicative.ofAdd (z.toAdd • L.e))*t⁻¹ =
        U (Multiplicative.ofAdd ((c*z.toAdd) • L.e))
      apply unique_pow_lift hCent hC
      · rw [map_mul,map_mul,map_inv,htπ,(hU _).1,(hU _).1]
        exact Subtype.ext (hLine z.toAdd)
      · calc
          (t*U (Multiplicative.ofAdd (z.toAdd • L.e))*t⁻¹)^2 =
            t*(U (Multiplicative.ofAdd (z.toAdd • L.e)))^2*t⁻¹ := by
              simp only [pow_two,mul_assoc,inv_mul_cancel_left]
          _ = 1 := by rw [(hU _).2,mul_one,mul_inv_cancel]
      · exact (hU _).2
    let z₀ := g * t.val⁻¹
    have hz₀ : z₀ ∈ Subgroup.center G := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (g*t.val⁻¹) = 1
      rw [map_mul,map_inv,htq,mul_inv_cancel]
    have hz₀g : z₀*t.val = g := by dsimp [z₀]; group
    have htG : t.val * β z * t.val⁻¹ = β (η z) := congrArg Subtype.val htN
    calc
      _ = z₀*(t.val*β z*t.val⁻¹)*z₀⁻¹ := by rw [← hz₀g]; group
      _ = t.val*β z*t.val⁻¹ := by
        rw [← (Subgroup.mem_center_iff.mp hz₀ _),mul_assoc,mul_inv_cancel,mul_one]
      _ = _ := htG
  exact ⟨(fourthMoment_degree_le_rootNormalizer_index ρ hd β J hN hAvg hm).trans
    (Nat.mul_le_mul_left 2 hIndex), fun h₂ =>
      (ordinaryMoment_degree_sq_le_rootNormalizer_index ρ (by omega) β J hN hAvg h₂).trans hIndex⟩

/-- The sign-uniform singular-plane dimension bound. -/
theorem fourthMoment_degree_le_evenOrthogonal_plane
    {K V : Type} [Field K] [Finite K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate)
    {P P₁ P₂ : HypPair Q} (h₁ : P.Orth P₁) (h₂ : P.Orth P₂) (h₁₂ : P₁.Orth P₂)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (e : A.simpleSubgroup ≃* Gom Q)
    (hd : 3 ≤ Fintype.card ι)
    (hOdd : Odd (Nat.card (socleLiftProjection A).ker))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    Fintype.card ι*(Fintype.card ι-1)-2 ≤
      2*(A.simpleSubgroup.index*Nat.card (singularSubspaces Q 2)) :=
  (evenOrthogonal_plane_moment_bounds hQ h₁ h₂ h₁₂ ρ hρ A e hd hOdd hm).1

private theorem no_large_evenOrthogonal_of_actual_plane
    {K V : Type} [Field K] [Finite K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate)
    {P P₁ P₂ : HypPair Q} (h₁ : P.Orth P₁) (h₂ : P.Orth P₂) (h₁₂ : P₁.Orth P₂)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (e : A.simpleSubgroup ≃* Gom Q)
    {a f : ℕ} {split : Bool} (hf : 18 ≤ f) (hd : 4 ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hCount : Nat.card (singularSubspaces Q 2) ≤ 64*(2^f)^(4*a-7))
    (hOuter : A.simpleSubgroup.index ≤ 6*f)
    (hOdd : Odd (Nat.card (socleLiftProjection A).ker))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) : False := by
  have ⟨_,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact hModel.admissible.2
  have hlo := degree_lower_even_orthogonal_of_actual_socle ρ hρ A (fun _ _ => by omega) hModel
  have hi := fourthMoment_degree_le_evenOrthogonal_plane hQ h₁ h₂ h₁₂ ρ hρ A e (by omega) hOdd hm
  exact even_orthogonal_degree_contradicts_plane_index ha hf hd hlo
    (Nat.mul_le_mul hOuter hCount) hi

/-- For sufficiently large even fields, neither sign is an actual
complex fourth-moment socle, with no dyadic or D3 constraint on the degree. -/
theorem no_large_even_orthogonal_socle_of_fourthMoment
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f : ℕ} {split : Bool}
    (hf : 18 ≤ f) (hd : 4 ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    False := by
  have ⟨_,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact hModel.admissible.2
  letI : Group.IsPerfect (socleLift A) := socleLift_perfect A
  have hTag : (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .PSp ∨
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .POmegaPlus ∨
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .POmegaMinus := by
    cases split <;> simp
  have hf1 : f ≠ 1 := by omega
  have hBoundary :
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus,a,f) ∉
        [(.PSp,3,1),(.POmegaPlus,4,1)] := by
    cases split <;> simp [hf1]
  have hStd := hModel.statedClassicalModel_of_ne_zero (by omega)
  have hOdd := even_symplectic_orthogonal_perfect_central_kernel_odd_off_two_boundaries
    (socleLiftProjection A) (socleLiftProjection_surjective A) (socleLiftProjection_ker_central A)
    hTag hStd hBoundary
  have hOuter : A.simpleSubgroup.index ≤ 6*f := by
    have h := Nat.le_of_dvd Nat.card_pos (index_dvd_card_outer A)
    cases split
    · exact h.trans ((even_orthogonal_minus_outer_control hStd).1.trans (by omega))
    · exact h.trans (even_orthogonal_plus_outer_control hStd).1
  cases split
  · obtain ⟨K,_,_,_,b,c,hK,_,hIrr,⟨e⟩⟩ := exists_mulEquiv_elementaryGroup_of_lieModel_POmegaMinus hModel
    let P (i : Fin (a-1)) := minusPair K b c i
    have hP (i j : Fin (a-1)) (hij : i.val ≠ j.val) : (P i).Orth (P j) :=
      minusPair_orth (fun h => hij (congrArg Fin.val h))
    have hc := nonsplit_singular_plane_count_le ha hIrr
    rw [hK] at hc
    exact no_large_evenOrthogonal_of_actual_plane (nondegenerate_polarBilin_quadMinus_of_finite a K hIrr)
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2)) ρ hρ A e hf hd hModel hc hOuter hOdd hm
  · obtain ⟨K,_,_,_,hK,_,⟨e⟩⟩ := OrthogonalSplit.exists_mulEquiv_elementaryGroup_of_lieModel hModel
    let P (i : Fin a) := plusPair K i
    have hP (i j : Fin a) (hij : i.val ≠ j.val) : (P i).Orth (P j) :=
      plusPair_orth (fun h => hij (congrArg Fin.val h))
    have hc := split_singular_plane_count_le (K := K) ha
    rw [hK] at hc
    exact no_large_evenOrthogonal_of_actual_plane (nondegenerate_polarBilin_quadPlus a K)
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2)) ρ hρ A e hf hd hModel hc hOuter hOdd hm

end Actual
end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
