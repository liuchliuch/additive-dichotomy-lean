import AdditiveDichotomyRebuild.NativeFiniteFourthMomentG2RootGeometry
import CFSG.LieType.Chevalley.StandardParabolicCells
import CFSG.LieType.Chevalley.MinimalBorelOvergroups
import CFSG.LieType.Chevalley.G2FieldFourCoverRoots
import CFSG.LieType.Chevalley.ExactG2FiniteOrder

/-! The standard highest-root line has the correct maximal parabolic
normalizer bound in the actual (G_2) model. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg.Adjoint CFSG.LieType.Steinberg.RankTwo
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {K : Type} [Field K]

private abbrev shortG2 : Fin (Tag.rank .G2) := ⟨1, by decide⟩

def g2HighestParabolic (K : Type) [Field K] : Subgroup (adjointGroup .G2 K) :=
  (parabolicSubgroup .G2 K {shortG2}).subgroupOf (adjointGroup .G2 K)

private def g2ScalarsOnHighest (K : Type) [Field K] : Subgroup (ModGL .G2 K) where
  carrier := {g | ∃ s : Kˣ, ∀ t : K, g*(g2Root 7 t : ModGL .G2 K)*g⁻¹ =
      (g2Root 7 ((s:K)*t) : ModGL .G2 K)}
  one_mem' := ⟨1,fun t => by simp⟩
  mul_mem' := by
    rintro g h ⟨s,hs⟩ ⟨u,hu⟩
    refine ⟨s*u,fun t => ?_⟩
    calc
      (g*h)*(g2Root 7 t : ModGL .G2 K)*(g*h)⁻¹ =
          g*(h*(g2Root 7 t : ModGL .G2 K)*h⁻¹)*g⁻¹ := by group
      _ = (g2Root 7 ((↑(s*u):K)*t) : ModGL .G2 K) := by
        rw [hu,hs,Units.val_mul,mul_assoc]
  inv_mem' := by
    rintro g ⟨s,hs⟩
    refine ⟨s⁻¹,fun t => ?_⟩
    have h := hs ((↑s⁻¹:K)*t)
    rw [← mul_assoc,show (s:K)*(↑s⁻¹:K)=1 from s.val_inv,one_mul] at h
    calc
      g⁻¹*(g2Root 7 t : ModGL .G2 K)*g⁻¹⁻¹ =
          g⁻¹*(g*(g2Root 7 ((↑s⁻¹:K)*t) : ModGL .G2 K)*g⁻¹)*g := by rw [h,inv_inv]
      _ = _ := by group

private theorem g2PosRoot_positions (α : Fin (Tag.rank .G2) → ℤ)
    (hα : IsRoot .G2 α) (hp : 0 < height α) :
    ∃ i : ℕ, i < 12 ∧ α = g2CommRoot i ∧ g2CommCommutes i 7 = true := by
  have hm := G2FieldFour.mem_posRoots.mpr ⟨hα,hp⟩
  simp only [G2FieldFour.posRoots,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,by decide,by decide,by decide⟩
  · exact ⟨1,by decide,by decide,by decide⟩
  · exact ⟨4,by decide,by decide,by decide⟩
  · exact ⟨8,by decide,by decide,by decide⟩
  · exact ⟨3,by decide,by decide,by decide⟩
  · exact ⟨7,by decide,by decide,by decide⟩

private theorem g2Parabolic_preserves_root_line :
    parabolicSubgroup .G2 K {shortG2} ≤ g2ScalarsOnHighest K := by
  let F := rootOperatorFamily .G2
  have h7 : IsRoot .G2 (g2CommRoot 7) :=
    RootWalk.isRoot_rootCertificate_root (τ := .G2) (k := 7)
      (by rw [g2CommRoot_length]; decide)
  have hTorus : torusGroup .G2 K ≤ g2ScalarsOnHighest K := by
    rw [torusGroup,Subgroup.closure_le]
    rintro _ ⟨⟨i,s⟩,rfl⟩
    refine ⟨s^(∑ j,Tag.cartan .G2 i j*g2CommRoot 7 j),fun t => ?_⟩
    simpa only [F, g2Root, xPar_of_isRoot h7, RootOperatorFamily.coe_eltElement] using
      F.torusElt_mul_eltUnit_mul_inv i s ⟨g2CommRoot 7, h7⟩ t
  have hPositive : posUnipotent .G2 K ≤ g2ScalarsOnHighest K := by
    rw [posUnipotent,rootSpan_eq_closure,Subgroup.closure_le]
    rintro _ ⟨α,hα,c,rfl⟩
    obtain ⟨i,hi,rfl,hcomm⟩ := g2PosRoot_positions α hα.1 hα.2
    refine ⟨1,fun t => ?_⟩
    have h := g2Root_commute (K := K) hi (by decide) hcomm
      ((F.pinnedFamilySign (g2CommRoot i) : K)*c) t
    have he : (pinnedX .G2 K (g2CommRoot i) c : ModGL .G2 K) =
        (g2Root i ((F.pinnedFamilySign (g2CommRoot i) : K)*c) : ModGL .G2 K) := by
      rw [g2Root,xPar_of_isRoot hα.1]
      exact F.pinnedX_eq_eltUnit K hα.1 c
    have hm := congrArg Subtype.val h.eq
    rw [Subgroup.coe_mul,Subgroup.coe_mul] at hm
    rw [he,Units.val_one,one_mul,hm,mul_inv_cancel_right]
  rw [parabolicSubgroup,borelGroup]
  refine sup_le (sup_le hTorus hPositive) ((Subgroup.closure_le _).2 ?_)
  rintro _ ⟨i,hi,rfl⟩
  have hi' : i=shortG2 := hi
  subst i
  have hreflect : simple .G2 shortG2 •
      (⟨g2CommRoot 7,h7⟩ : Root .G2) = ⟨g2CommRoot 7,h7⟩ := by
    have hpair : (∑ j, Tag.cartan .G2 shortG2 j * g2CommRoot 7 j) = 0 := by decide
    apply Subtype.ext
    change simple .G2 shortG2 • g2CommRoot 7 = g2CommRoot 7
    simp only [simple_smul, reflect, hpair, zero_smul, sub_zero]
  let sign := F.sign shortG2 ⟨g2CommRoot 7,h7⟩
  have hSign : (sign:K) ≠ 0 := by
    have hs := F.sign_cast_mul_self (R := K) shortG2 ⟨g2CommRoot 7,h7⟩
    rintro h
    change (sign:K)*(sign:K)=1 at hs
    rw [h,zero_mul] at hs
    exact zero_ne_one hs
  refine ⟨Units.mk0 (sign:K) hSign,fun t => ?_⟩
  have he := F.weylElt_mul_eltUnit_mul_inv (R := K) shortG2 ⟨g2CommRoot 7, h7⟩ t
  rw [hreflect] at he
  simpa only [F, sign, g2Root, xPar_of_isRoot h7, RootOperatorFamily.coe_eltElement,
    Units.val_mk0] using he

/-- Every element of the standard parabolic acts by a nonzero
scalar on the highest-root parameters. -/
theorem g2HighestParabolic_moves_root (g : g2HighestParabolic K) :
    ∃ s : Kˣ, ∀ t : K, g.val*g2Root 7 t*(g.val)⁻¹ = g2Root 7 ((s:K)*t) := by
  obtain ⟨s,hs⟩ := g2Parabolic_preserves_root_line
    (show (g.val : ModGL .G2 K) ∈ parabolicSubgroup .G2 K {shortG2} from g.property)
  exact ⟨s,fun t => Subtype.ext (hs t)⟩

private theorem g2SingletonParabolic_card [Finite K] :
    Nat.card (parabolicSubgroup .G2 K {shortG2}) =
      (Nat.card K-1)^2 * Nat.card K^6 * (1+Nat.card K) := by
  rw [(standard_parabolic_cells .G2 K).2.2.2.2.2.2 {shortG2},
    CFSG.Timmesfeld.ExceptionalOrders.card_torusGroup_G2,G2FieldFour.ncard_posRoots]
  congr 1
  have hs : ((parabolicWeylGroup .G2 {shortG2} : Subgroup (WeylGroup .G2)) : Set (WeylGroup .G2)) =
      {1,simple .G2 shortG2} := by
    ext w
    constructor
    · intro hw
      rcases mem_parabolicWeylGroup_singleton hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact simple_mem_parabolicWeylGroup_iff.2 rfl
  have hlen : (coxeterSystem .G2).length (simple .G2 shortG2) = 1 :=
    (coxeterSystem .G2).length_simple shortG2
  have hne : (1 : WeylGroup .G2) ≠ simple .G2 shortG2 := by
    intro h
    exact Nat.zero_ne_one (by
      simpa only [CoxeterSystem.length_one, hlen] using congrArg (coxeterSystem .G2).length h)
  let W : Set (WeylGroup .G2) := ↑(parabolicWeylGroup .G2 {shortG2})
  let weight (w : WeylGroup .G2) : ℕ := Nat.card K ^ (coxeterSystem .G2).length w
  have hW : W = {1, simple .G2 shortG2} := hs
  change (∑ᶠ w : W, weight ↑w) = 1 + Nat.card K
  rw [finsum_set_coe_eq_finsum_mem (f := weight) W, hW, finsum_mem_pair (f := weight) hne]
  simp only [weight, CoxeterSystem.length_one, hlen, pow_zero, pow_one]

/-- Multiplying the highest-root line index by its nonzero scalar
parameters gives precisely (q^6-1). -/
theorem g2HighestParabolic_index_mul [Finite K] :
    (g2HighestParabolic K).index*(Nat.card K-1) = (Nat.card K)^6-1 := by
  let q := Nat.card K
  let P := g2HighestParabolic K
  have hP : Nat.card P = (q-1)^2*q^6*(1+q) :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (parabolicSubgroup_le_adjointGroup .G2 K {shortG2})).toEquiv).trans
      (g2SingletonParabolic_card (K := K))
  have hG := (exact_G2_finite_order K (rfl : Nat.card K=q)).2.1
  have hI := P.card_mul_index
  have hq : 1 < q := Finite.one_lt_card
  have hq₂ : 1 ≤ q^2 := Nat.one_le_pow _ _ (by omega)
  have hqEq : q^2-1 = (q-1)*(1+q) := by
    zify [hq₂,show 1 ≤ q by omega]
    ring
  rw [hP,hG,hqEq] at hI
  have hPos : 0 < q^6*((q-1)*(1+q)) :=
    Nat.mul_pos (pow_pos (by omega) _) (Nat.mul_pos (by omega) (by omega))
  apply Nat.eq_of_mul_eq_mul_left hPos
  calc
    _ = ((q-1)^2*q^6*(1+q))*P.index := by ring
    _ = q^6*(q^6-1)*((q-1)*(1+q)) := hI
    _ = _ := by ring


theorem g2HighestParabolic_index_lower [Finite K] :
    (Nat.card K)^5 ≤ (g2HighestParabolic K).index := by
  let q := Nat.card K
  change q^5 ≤ (g2HighestParabolic K).index
  have hIndex : (g2HighestParabolic K).index * (q - 1) = q^6 - 1 :=
    g2HighestParabolic_index_mul
  have hq : 1 < q := Finite.one_lt_card
  have hp : 1 ≤ q^5 := Nat.one_le_pow _ _ (by omega)
  have hp₆ : q^5 ≤ q^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have he : q^5*(q-1) = q^6-q^5 := by
    zify [show 1 ≤ q by omega,hp₆]
    ring
  by_contra! h
  have hlt := Nat.mul_lt_mul_of_pos_right h (show 0 < q-1 by omega)
  rw [hIndex, he] at hlt
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
