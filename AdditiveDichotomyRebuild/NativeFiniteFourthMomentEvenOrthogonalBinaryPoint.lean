import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalFieldFour
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalWeights

/-! In the binary residual, the dimension of the constituent detected by a
point-radical average exceeds the orbit of its singular direction. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativeExtraspecialOperatorBasis
open NativeFiniteFourthMomentEvenOrthogonalWeights NativeCoprimeCentralRootLift PSUOddHigher
open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {K V : Type} [Field K] [Finite K] [CharP K 2]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- An Eichler operator is parameterized by the perpendicular to a
hyperbolic pair with its first singular vector. -/
theorem exists_pointRoot_parameter (P : HypPair Q) (x : Gom Q) (hx : x ∈ Lom Q P.e) :
    ∃ z : P.perp, pointRoot P (Multiplicative.ofAdd z) = x := by
  obtain ⟨w,hw,hwx⟩ := mem_rootGroup.mp (mem_Lom.mp hx)
  have hw' : polar Q w P.e = 0 := by rwa [polar_comm]
  have hwdec := P.eq_add_proj w
  rw [hw',zero_smul,add_zero] at hwdec
  have hwdec' : P.proj w + polar Q w P.f • P.e = w := (add_comm _ _).trans hwdec.symm
  refine ⟨⟨P.proj w,P.proj_mem_perp w⟩,Subtype.ext ?_⟩
  change eichler Q P.e (P.proj w) = x.val
  have he := eichler_add_smul_self P.Q_e (P.proj w) (polar Q w P.f)
  rw [hwdec'] at he
  exact he.symm.trans hwx

/-- The lift of the whole point radical is normalized by every preimage
of its vector stabilizer in the elementary group. -/
theorem evenOrthogonalPointLift_conj_of_point_fixed
    {E : Type} [Group E] (hQ : (polarBilin Q).Nondegenerate) (P : HypPair Q)
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hCent : π.ker ≤ Subgroup.center E)
    (hC : Nat.Coprime 2 (Nat.card π.ker))
    (g : E) (hg : (π g).app P.e = P.e) :
    ∃ κ : Equiv.Perm (Multiplicative P.perp), ∀ z,
      g * evenOrthogonalPointLift P π hπ hCent hC z * g⁻¹ =
        evenOrthogonalPointLift P π hπ hCent hC (κ z) := by
  let U := evenOrthogonalPointLift P π hπ hCent hC
  have hU (z : Multiplicative P.perp) : π (U z) = pointRoot P z ∧ U z ^ 2 = 1 :=
    evenOrthogonalPointLift_spec P π hπ hCent hC z.toAdd
  have hex (z : Multiplicative P.perp) : ∃ z' : Multiplicative P.perp,
      pointRoot P z' = π g * pointRoot P z * (π g)⁻¹ := by
    have hz : pointRoot P z ∈ Lom Q P.e := by
      exact Eom_mem_Lom (HypPair.mem_perp.mp z.toAdd.property).1
    have hz' := conj_mem_Lom (π g) hz
    rw [hg] at hz'
    obtain ⟨w,hw⟩ := exists_pointRoot_parameter P _ hz'
    exact ⟨Multiplicative.ofAdd w,hw⟩
  choose k hk using hex
  have hki : Function.Injective k := by
    intro z w he
    have h := ((hk z).symm.trans (congrArg (pointRoot P) he)).trans (hk w)
    exact (pointRoot_injective hQ P) ((MulAut.conj (π g)).injective h)
  letI : Finite P.perp := Module.finite_of_finite K
  let κ : Equiv.Perm (Multiplicative P.perp) :=
    Equiv.ofBijective k ⟨hki,Finite.surjective_of_injective hki⟩
  refine ⟨κ,fun z => ?_⟩
  apply unique_pow_lift hCent hC
  · rw [map_mul,map_mul,map_inv,(hU z).1,(hU (κ z)).1]
    exact (hk z).symm
  · calc
      (g * U z * g⁻¹)^2 = g * (U z)^2 * g⁻¹ := by
        simp only [pow_two]
        group
      _ = 1 := by rw [(hU z).2,mul_one,mul_inv_cancel]
  · exact (hU (κ z)).2

/-- In rank at least five the binary two-chart lower degree already
puts every point-radical stabilizer below the small moment constituent. -/
theorem binary_point_index_lt_small_moment_degree {a d I : ℕ}
    (ha : 5 ≤ a) (hI : I ≤ 2) (hD : 3*2^(2*a-5) ≤ d) :
    2*(I*2^(2*a)) < d*(d-1)-2 := by
  let s : ℕ := 2^(2*a-5)
  have hs : 32 ≤ s := (by decide : 32 ≤ 2^5).trans (Nat.pow_le_pow_right (by decide) (by omega))
  change 3*s ≤ d at hD
  have hd : 95 ≤ d-1 := by omega
  have hN : 285*s ≤ d*(d-1) := by
    calc
      _ = (3*s)*95 := by ring
      _ ≤ _ := Nat.mul_le_mul hD hd
  have hPow : 2^(2*a) = 32*s := by
    dsimp [s]
    rw [show 2*a = 5+(2*a-5) by omega,pow_add]
    norm_num
  have hj : 2*(I*2^(2*a)) ≤ 128*s := calc
    _ ≤ 2*(2*2^(2*a)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hI)
    _ = _ := by rw [hPow]; ring
  omega

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- A point radical has zero common fixed space whenever the square-degree
lower bound already exceeds twice the ambient vector-stabilizer index. -/
theorem evenOrthogonalPointLift_fixed_eq_zero_of_fourthMoment
    (hQ : (polarBilin Q).Nondegenerate) (P : HypPair Q)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (e : A.simpleSubgroup ≃* Gom Q)
    (hDim : 3 ≤ finrank K V) (hd : 3 ≤ Fintype.card ι)
    (hOdd : Odd (Nat.card (socleLiftProjection A).ker))
    (hSmall : 2*(A.simpleSubgroup.index*Nat.card V) <
      Fintype.card ι*(Fintype.card ι-1)-2)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    {v : ι → ℂ}
    (hv : ∀ t : socleLift A, e (socleLiftProjection A t) ∈ Lom Q P.e → t^2 = 1 →
      (ρ t.val).val *ᵥ v = v) : v = 0 := by
  classical
  by_contra hv0
  let E := socleLift A
  let π := e.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := e.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker = (socleLiftProjection A).ker := by ext x; exact e.map_eq_one_iff
  have hCent : π.ker ≤ Subgroup.center E := by rw [hker]; exact socleLiftProjection_ker_central A
  have hC : Nat.Coprime 2 (Nat.card π.ker) := by rw [hker]; exact Nat.coprime_two_left.mpr hOdd
  let U := evenOrthogonalPointLift P π hπ hCent hC
  let β := E.subtype.comp U
  have hU (z : Multiplicative P.perp) : π (U z) = pointRoot P z ∧ U z ^ 2 = 1 :=
    evenOrthogonalPointLift_spec P π hπ hCent hC z.toAdd
  have hFix (z : Multiplicative P.perp) : (ρ (β z)).val *ᵥ v = v := by
    apply hv (U z) ?_ (hU z).2
    change π (U z) ∈ Lom Q P.e
    rw [(hU z).1]
    exact Eom_mem_Lom (HypPair.mem_perp.mp z.toAdd.property).1
  letI : Finite V := Module.finite_of_finite K
  letI : Finite P.perp := Module.finite_of_finite K
  letI : Fintype (Multiplicative P.perp) := Fintype.ofFinite _
  letI : MulAction (Gom Q) V :=
    { smul := Gom.app
      one_smul := Gom.app_one
      mul_smul := Gom.app_mul }
  let J₀ := MulAction.stabilizer (Gom Q) P.e
  let J₁ := J₀.comap e.toMonoidHom
  let q := QuotientGroup.mk' (Subgroup.center G)
  let J := (J₁.map A.simpleSubgroup.subtype).comap q
  have hJ₀ : J₀.index ≤ Nat.card V := by
    change (MulAction.stabilizer (Gom Q) P.e).index ≤ _
    rw [MulAction.index_stabilizer,← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hIndex : J.index ≤ A.simpleSubgroup.index*Nat.card V := by
    change ((J₁.map A.simpleSubgroup.subtype).comap q).index ≤ _
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _),
      Subgroup.index_map_subtype,show J₁.index = J₀.index from
        Subgroup.index_comap_of_surjective _ e.surjective]
    exact (mul_comm J₀.index A.simpleSubgroup.index).le.trans (Nat.mul_le_mul_left _ hJ₀)
  have hMove : ∃ (z : Multiplicative P.perp) (w : ι → ℂ), (ρ (β z)).val *ᵥ w ≠ w := by
    have hdim : 0 < finrank K P.perp := by
      have hfin := P.finrank_perp_add_two_of_polar
      omega
    letI : Nontrivial P.perp := nontrivial_of_finrank_pos hdim
    obtain ⟨z,hz⟩ := exists_ne (0 : P.perp)
    refine ⟨Multiplicative.ofAdd z,?_⟩
    by_contra! h
    have hmat : (ρ (β (Multiplicative.ofAdd z))).val = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro w
      simpa only [Matrix.toLin'_apply,Matrix.one_mulVec] using h w
    have hβ : β (Multiplicative.ofAdd z) = 1 := by
      apply hρ
      rw [map_one]
      exact Subtype.ext hmat
    have hproj := (hU (Multiplicative.ofAdd z)).1
    rw [show U (Multiplicative.ofAdd z) = 1 from Subtype.ext hβ,π.map_one,
      ← (pointRoot P).map_one] at hproj
    exact hz (congrArg Multiplicative.toAdd ((pointRoot_injective hQ P) hproj).symm)
  have hAvg := representedRootAverage_nonscalar_of_fixed_and_moved ρ β v hv0 hFix hMove
  have hN : ∀ g ∈ J, ∃ κ : Equiv.Perm (Multiplicative P.perp), ∀ z, g*β z*g⁻¹ = β (κ z) := by
    intro g hg
    obtain ⟨x,hx,hxg⟩ : ∃ x ∈ J₁, A.simpleSubgroup.subtype x = q g := hg
    obtain ⟨t,ht⟩ := socleLiftProjection_surjective A x
    have htq : q t.val = q g := (congrArg Subtype.val ht).trans hxg
    have htπ : π t = e x := congrArg e ht
    have hfix : (π t).app P.e = P.e := by rw [htπ]; exact hx
    obtain ⟨κ,hκ⟩ := evenOrthogonalPointLift_conj_of_point_fixed hQ P π hπ hCent hC t hfix
    refine ⟨κ,fun z => ?_⟩
    let c := g*t.val⁻¹
    have hc : c ∈ Subgroup.center G := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (g*t.val⁻¹) = 1
      rw [map_mul,map_inv,htq,mul_inv_cancel]
    have hct : c*t.val = g := by dsimp [c]; group
    calc
      _ = c*(t.val*β z*t.val⁻¹)*c⁻¹ := by rw [← hct]; group
      _ = t.val*β z*t.val⁻¹ := by
        rw [← (Subgroup.mem_center_iff.mp hc _),mul_assoc,mul_inv_cancel,mul_one]
      _ = _ := congrArg Subtype.val (hκ z)
  exact (not_le_of_gt hSmall)
    ((fourthMoment_degree_le_rootNormalizer_index ρ hd β J hN hAvg hm).trans
      (Nat.mul_le_mul_left 2 hIndex))

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
