import AdditiveDichotomyRebuild.NativeFiniteFourthMomentG2Actual
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentG2Parabolic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRootBound
import CFSG.LieType.Chevalley.OddF4G2AutomorphismNormalForm
import CFSG.LocalAnalysis.StandardType.GGSixAutSteinbergRoot

/-! Count the conjugation span of an actual highest-root orbit on the
original representation, modulo any subgroup of scalar symmetries. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg.Adjoint CFSG.LieType.Steinberg.RankTwo
open NativeResidualAlmostSimple NativeResidualMultiTensorCoordinatesLiftProduct
open Module Representation
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

/-- An inner-field normal form on the actual model lifts to the
represented highest-root group. -/
theorem g2_root_actual_semilinear_conjugates {G : Type} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Field K] [Finite K]
    (hNF : ∀ α : MulAut (adjointGroup .G2 K),
      ∃ x : adjointGroup .G2 K, ∃ σ : K ≃+* K,
        ∀ z : adjointGroup .G2 K, (α z : ModGL .G2 K) = (x : ModGL .G2 K) *
          Units.map (entrywiseHom σ.toRingHom) (z : ModGL .G2 K) * (x : ModGL .G2 K)⁻¹)
    (e : A.simpleSubgroup ≃* adjointGroup .G2 K) (B : adjointGroup .G2 K ≃* socleLift A)
    (hB : ∀ x, e (socleLiftProjection A (B x)) = x) :
    let β := (socleLift A).subtype.comp B.toMonoidHom
    ∀ g : G, ∃ x : adjointGroup .G2 K, ∃ σ : K ≃+* K, ∀ t : K,
      g*β (g2Root 7 t)*g⁻¹ = β (x*g2Root 7 (σ t)*x⁻¹) := by
  intro β g
  letI : A.simpleSubgroup.Normal := A.minimalNormal.1
  letI : (socleLift A).Normal := inferInstance
  let π := e.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Injective π := by
    intro x y he
    obtain ⟨x,rfl⟩ := B.surjective x
    obtain ⟨y,rfl⟩ := B.surjective y
    change e (socleLiftProjection A (B x)) = e (socleLiftProjection A (B y)) at he
    rw [hB,hB] at he
    rw [he]
  let α := e.symm.trans
    ((MulAut.conjNormal (H := A.simpleSubgroup) ((QuotientGroup.mk' (Subgroup.center G)) g)).trans e)
  obtain ⟨x,σ,hα⟩ := hNF α
  refine ⟨x,σ,fun t => ?_⟩
  have hField :
      Units.map (entrywiseHom σ.toRingHom) (g2Root 7 t : ModGL .G2 K) =
        (g2Root 7 (σ t) : ModGL .G2 K) := by
    have he := CFSG.StandardType.AutSt.entrywiseAdjointAut_xPar
      (F := rootOperatorFamily .G2) σ (g2CommRoot 7) t
    simpa only [g2Root,coe_entrywiseAdjointAut] using congrArg Subtype.val he
  have he : α (g2Root 7 t) = x*g2Root 7 (σ t)*x⁻¹ := by
    apply Subtype.ext
    rw [hα,hField,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv]
  have hLift : MulAut.conjNormal (H := socleLift A) g (B (g2Root 7 t)) =
      B (x*g2Root 7 (σ t)*x⁻¹) := by
    apply hπ
    change e (socleLiftProjection A (MulAut.conjNormal (H := socleLift A) g (B (g2Root 7 t)))) =
      e (socleLiftProjection A (B (x*g2Root 7 (σ t)*x⁻¹)))
    rw [hB,← he]
    simp only [α,MulEquiv.trans_apply]
    have htB : e.symm (g2Root 7 t) = socleLiftProjection A (B (g2Root 7 t)) :=
      e.injective (by rw [MulEquiv.apply_symm_apply,hB])
    rw [htB] <;> congr 1
  exact congrArg Subtype.val hLift

/-- Any conjugate of a field-fixed highest-root parameter in the
original group is already a conjugate in the actual socle. -/
theorem g2_root_actual_conjugates_of_field_fixed {G : Type} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) (hf : 1 ≤ f)
    {K : Type} [Field K] [Finite K] (hK : Nat.card K = p^f)
    (e : A.simpleSubgroup ≃* adjointGroup .G2 K) (B : adjointGroup .G2 K ≃* socleLift A)
    (hB : ∀ x, e (socleLiftProjection A (B x)) = x) :
    let β := (socleLift A).subtype.comp B.toMonoidHom
    ∀ g : G, ∃ x : adjointGroup .G2 K, ∀ t : K, (∀ σ : K ≃+* K, σ t=t) →
      g*β (g2Root 7 t)*g⁻¹ = β (x*g2Root 7 t*x⁻¹) := by
  intro β g
  obtain ⟨x,σ,hx⟩ := g2_root_actual_semilinear_conjugates A
    (fun α => by
      obtain ⟨⟨x,σ⟩,he,-⟩ :=
        (odd_F4_and_nonexceptional_G2_automorphism_normal_form hp (by omega) hf K hK .G2
          (Or.inr ⟨rfl,by omega⟩)).1 α
      exact ⟨x,σ,he⟩) e B hB g
  exact ⟨x,fun t ht => (hx t).trans (by rw [ht σ])⟩

private theorem g2_component_root_orbit_spans
    {K : Type} [Field K] [Finite K] {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) [IsIrreducible σ]
    (β : adjointGroup .G2 K →* G)
    (J : Subgroup Kˣ) (a : K → V) (hn : a 1 ≠ 0)
    (hInner : ∀ g : G, ∃ x : adjointGroup .G2 K, σ g (a 1) = σ (β x) (a 1))
    (hPar : ∀ r : g2HighestParabolic K, ∃ z : Kˣ, σ (β r.val) (a 1) = a (z:K))
    (hFix : ∀ s t : Kˣ, t ∈ J → a (↑(s*t):K) = a (s:K)) :
    Submodule.span ℂ (Set.range (fun z : (adjointGroup .G2 K ⧸ g2HighestParabolic K) × (Kˣ ⧸ J) =>
      σ (β z.1.out) (a (z.2.out:Kˣ)))) = ⊤ := by
  classical
  let P := g2HighestParabolic K
  let Domain := (adjointGroup .G2 K ⧸ P) × (Kˣ ⧸ J)
  let L (z : Domain) : V := σ (β z.1.out) (a (z.2.out:Kˣ))
  have hOrbit (g : G) : σ g (a 1) ∈ Set.range L := by
    obtain ⟨x,hx⟩ := hInner g
    let q : adjointGroup .G2 K ⧸ P := QuotientGroup.mk x
    let y := q.out
    have hy : y⁻¹*x ∈ P :=
      (QuotientGroup.leftRel_apply).mp (Quotient.exact (Quotient.out_eq q))
    let r : P := ⟨y⁻¹*x,hy⟩
    have hr : x=y*r.val := by dsimp [r]; group
    obtain ⟨s,hs⟩ := hPar r
    let z : Kˣ ⧸ J := QuotientGroup.mk s
    let t := z.out
    have ht : t⁻¹*s ∈ J :=
      (QuotientGroup.leftRel_apply).mp (Quotient.exact (Quotient.out_eq z))
    have hst : s=t*(t⁻¹*s) := by group
    have hA : a (s:K) = a (t:K) := by
      calc
        _ = a (↑(t*(t⁻¹*s)):K) := congrArg (fun u : Kˣ => a (u:K)) hst
        _ = _ := hFix t (t⁻¹*s) ht
    refine ⟨(q,z),?_⟩
    rw [hx,hr,map_mul,map_mul,Module.End.mul_apply,hs,hA] <;> rfl
  exact span_eq_top_of_irreducible_orbit σ hn L hOrbit

/-- A field-fixed highest-root observable spans an irreducible
constituent using at most the number of nonzero root parameters
divided by its scalar symmetry subgroup. -/
theorem g2_component_root_orbit_bound
    {K : Type} [Field K] [Finite K] {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) [IsIrreducible σ]
    (β : adjointGroup .G2 K →* G)
    (J : Subgroup Kˣ) (a : K → V) (hn : a 1 ≠ 0)
    (hInner : ∀ g : G, ∃ x : adjointGroup .G2 K, σ g (a 1) = σ (β x) (a 1))
    (hPar : ∀ r : g2HighestParabolic K, ∃ z : Kˣ, σ (β r.val) (a 1) = a (z:K))
    (hFix : ∀ s t : Kˣ, t ∈ J → a (↑(s*t):K) = a (s:K)) :
    Nat.card J * finrank ℂ V ≤ (Nat.card K)^6-1 := by
  classical
  let P := g2HighestParabolic K
  let Domain := (adjointGroup .G2 K ⧸ P) × (Kˣ ⧸ J)
  let L (z : Domain) : V := σ (β z.1.out) (a (z.2.out:Kˣ))
  have hSpan := g2_component_root_orbit_spans σ β J a hn hInner hPar hFix
  letI : Fintype Domain := Fintype.ofFinite _
  have hSurj : Function.Surjective (Fintype.linearCombination ℂ L) := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination,hSpan]
  have hBound := LinearMap.finrank_le_finrank_of_surjective hSurj
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_eq_nat_card] at hBound
  change finrank ℂ V ≤ Nat.card ((adjointGroup .G2 K ⧸ P) × (Kˣ ⧸ J)) at hBound
  rw [Nat.card_prod,← Subgroup.index_eq_card] at hBound
  have hJ : Nat.card J * Nat.card (Kˣ ⧸ J) = Nat.card K-1 := by
    rw [← Subgroup.index_eq_card,J.card_mul_index,Nat.card_units]
  calc
    _ ≤ Nat.card J*(P.index*Nat.card (Kˣ ⧸ J)) := Nat.mul_le_mul_left _ hBound
    _ = P.index*(Nat.card J*Nat.card (Kˣ ⧸ J)) := by ring
    _ = _ := by rw [hJ,g2HighestParabolic_index_mul]


/-- If the signed root seeds sum to zero in each indexed parabolic
coset, there is one independent relation for every coset. -/
theorem g2_component_root_orbit_bound_of_zero_sum
    {K : Type} [Field K] [Finite K] {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) [IsIrreducible σ]
    (β : adjointGroup .G2 K →* G)
    (J : Subgroup Kˣ) (a : K → V) (hn : a 1 ≠ 0)
    (hInner : ∀ g : G, ∃ x : adjointGroup .G2 K, σ g (a 1) = σ (β x) (a 1))
    (hPar : ∀ r : g2HighestParabolic K, ∃ z : Kˣ, σ (β r.val) (a 1) = a (z:K))
    (hFix : ∀ s t : Kˣ, t ∈ J → a (↑(s*t):K) = a (s:K))
    [Fintype (Kˣ ⧸ J)] (hZero : ∑ z : Kˣ ⧸ J, a (z.out:Kˣ) = 0) :
    Nat.card J * (finrank ℂ V+(g2HighestParabolic K).index) ≤ (Nat.card K)^6-1 := by
  classical
  let P := g2HighestParabolic K
  let I := adjointGroup .G2 K ⧸ P
  let Domain := I × (Kˣ ⧸ J)
  let L (z : Domain) : V := σ (β z.1.out) (a (z.2.out:Kˣ))
  letI : Fintype I := Fintype.ofFinite _
  let M := Fintype.linearCombination ℂ L
  have hSpan := g2_component_root_orbit_spans σ β J a hn hInner hPar hFix
  have hRange : M.range=⊤ := by rw [Fintype.range_linearCombination,hSpan]
  have hKer (f : I → ℂ) : (fun z : Domain => f z.1) ∈ M.ker := by
    change M _ = 0
    rw [Fintype.linearCombination_apply,Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro q _
    simp only [L,← Finset.smul_sum,← map_sum,hZero,map_zero,smul_zero]
  let N : (I → ℂ) →ₗ[ℂ] M.ker :=
    { toFun := fun f => ⟨fun z => f z.1,hKer f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hInj : Function.Injective N := by
    intro f g he
    funext q
    exact congrFun (congrArg Subtype.val he) (q,QuotientGroup.mk 1)
  have hK := LinearMap.finrank_le_finrank_of_injective hInj
  rw [Module.finrank_fintype_fun_eq_card] at hK
  have hD := M.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,hRange,finrank_top,Fintype.card_prod] at hD
  have hBound : finrank ℂ V+Fintype.card I ≤ Fintype.card I*Fintype.card (Kˣ ⧸ J) := by omega
  rw [Fintype.card_eq_nat_card,Fintype.card_eq_nat_card,← Subgroup.index_eq_card] at hBound
  have hJ : Nat.card J * Nat.card (Kˣ ⧸ J) = Nat.card K-1 := by
    rw [← Subgroup.index_eq_card,J.card_mul_index,Nat.card_units]
  calc
    _ ≤ Nat.card J*(P.index*Nat.card (Kˣ ⧸ J)) := Nat.mul_le_mul_left _ hBound
    _ = P.index*(Nat.card J*Nat.card (Kˣ ⧸ J)) := by ring
    _ = _ := by rw [hJ,g2HighestParabolic_index_mul]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
