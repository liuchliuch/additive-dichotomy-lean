import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalPlane
import CFSG.LieType.Steinberg.CentralExt.POmegaOddMultiplier
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalOddOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailModelCoordinates
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailSubspaceCount

/-! The literal odd-dimensional orthogonal model, its coprime perfect
lift, and the cardinality bound on singular two-planes. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.LieType.Steinberg.CentralExt.SpinOddClosed
open CFSG.RankThree.PerfectCover
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open Matrix Module QuadraticMap
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

/-- The odd-dimensional projective orthogonal group identifies with
the elementary matrix group in its literal natural coordinates. -/
def oddProjectiveEquivElementary {K : Type} [Field K] {a : ℕ}
    (h2 : (2:K) ≠ 0) (ha : 3≤a) :
    StatedProj (StatedOmega (StatedQuadOdd a K)) ≃* Gom (quadOdd a K) := by
  let S := StatedOmega (StatedQuadOdd a K)
  let π : S →* StatedProj S := QuotientGroup.mk' _
  have hOdd : Odd (Fintype.card (Fin a ⊕ Fin a ⊕ Unit)) := by
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    exact ⟨a,by ring⟩
  have hq : Function.Injective π := by
    apply (MonoidHom.ker_eq_bot_iff π).mp
    apply le_antisymm _ bot_le
    intro x hx
    have hxS : x.val ∈ StatedScalars (Fin a ⊕ Fin a ⊕ Unit) K := by
      have ht := (QuotientGroup.eq_one_iff _).mp hx
      exact ht
    have hxR : x.val ∈ (spinMatrix (quadOdd a K)).range := by
      rw [range_spinMatrix_quadOdd h2 ha]
      exact x.property
    obtain ⟨s,hs⟩ := hxR
    have hsS : s ∈ (StatedScalars _ K).comap (spinMatrix (quadOdd a K)) := by rw [Subgroup.mem_comap,hs]; exact hxS
    have hsK := CFSG.LieType.Steinberg.comap_statedScalars_le_ker_of_odd hOdd h2 (coe_quadOdd a K)
      (exists_map_ne_zero_of_hypPair _ (oddPair K (⟨0,by omega⟩:Fin a)))
      (range_spinMatrix_quadOdd h2 ha) hsS
    have he : spinMatrix (quadOdd a K) s=1 := hsK
    exact Subgroup.mem_bot.mpr (Subtype.ext (hs.symm.trans he))
  exact (MulEquiv.ofBijective π ⟨hq,QuotientGroup.mk'_surjective _⟩).symm.trans
    (statedOmegaEquiv (coe_quadOdd a K) (commutator_orthogonalGroup_quadOdd h2 ha))

theorem odd_orthogonal_actual_kernel_coprime_of_multiplier_two {G K : Type} [Group G] [Finite G]
    [Field K] [Finite K] (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (e : A.simpleSubgroup ≃* StatedProj (StatedOmega (StatedQuadOdd a K)))
    (m : griessHopfMultiplier (StatedProj (StatedOmega (StatedQuadOdd a K))) ≃*
      Multiplicative (ZMod 2)) :
    Nat.Coprime p (Nat.card (socleLiftProjection A).ker) := by
  let E := socleLift A
  let S := StatedProj (StatedOmega (StatedQuadOdd a K))
  let π : E →* S := e.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := e.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker=(socleLiftProjection A).ker := by ext x; exact e.map_eq_one_iff
  have hC : π.ker ≤ Subgroup.center E := hker.symm ▸ socleLiftProjection_ker_central A
  letI : Group.IsPerfect E := socleLift_perfect A
  have hM : Nat.card (hopfMultiplier S)=2 := by
    rw [←Nat.card_congr (hopfMultiplierEquivGriess S).toEquiv,Nat.card_congr m.toEquiv]
    exact (Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2)).trans
      (Nat.card_zmod 2)
  have hdvd := Subgroup.card_dvd_of_surjective (hopfMultiplierToKer_surjective π hπ hC)
  rw [hM,hker] at hdvd
  exact (Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp₂)).of_dvd_right hdvd

theorem odd_orthogonal_actual_kernel_coprime {G K : Type} [Group G] [Finite G]
    [Field K] [Finite K] (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a p : ℕ} (ha : 3≤a) (hp : p.Prime) (hp₂ : p ≠ 2)
    (h2 : (2:K) ≠ 0) (hK : 5≤Nat.card K)
    (e : A.simpleSubgroup ≃* StatedProj (StatedOmega (StatedQuadOdd a K))) :
    Nat.Coprime p (Nat.card (socleLiftProjection A).ker) := by
  obtain ⟨_,⟨m⟩⟩ := pomegaOdd_hopfMultiplier h2 ha hK
  exact odd_orthogonal_actual_kernel_coprime_of_multiplier_two A hp hp₂ e m

/-- The complete arithmetic and representation-independent data for
the actual odd-dimensional socle at field size at least five. -/
theorem exists_odd_orthogonal_actual_model {G : Type} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a p f : ℕ}
    (hM : LieModel A.simpleSubgroup .POmegaOdd a p f) (h5 : 5≤p^f) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : CharP K p),
      Nat.card K=p^f ∧ (2:K) ≠ 0 ∧
      Nat.Coprime p (Nat.card (socleLiftProjection A).ker) ∧
      Nonempty (A.simpleSubgroup ≃* Gom (quadOdd a K)) := by
  have ha : 3≤a := hM.admissible.2.2.1
  obtain ⟨⟨hp,hf,ha,hp₂⟩,K,hF,hFin,hK,⟨e⟩⟩ :=
    hM.statedClassicalModel_of_ne_zero (by omega)
  let : Field K := hF
  let : Finite K := hFin
  let : Fintype K := Fintype.ofFinite K
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := charP_of_card_eq_prime_pow (f := f) (by rw [←Nat.card_eq_fintype_card,hK])
  have h2 : (2:K) ≠ 0 := two_ne_zero_of_charP p hp₂
  exact ⟨K,hF,hFin,inferInstance,hK,h2,odd_orthogonal_actual_kernel_coprime A ha hp hp₂ h2
    (hK.symm ▸ h5) e,⟨e.trans (oddProjectiveEquivElementary h2 ha)⟩⟩

theorem oddOrthogonal_actual_outer_index_bound {G : Type} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a p f : ℕ} (hM : LieModel A.simpleSubgroup .POmegaOdd a p f) :
    A.simpleSubgroup.index ≤ 2*f := by
  have ha : 3≤a := hM.admissible.2.2.1
  have hd := (index_dvd_card_outer A).trans
    (card_outer_dvd_of_pOmegaOdd A.simpleSubgroup (hM.statedClassicalModel_of_ne_zero (by omega)))
  exact Nat.le_of_dvd (by have := hM.admissible.2.1; positivity) hd

/-- Bound the exact singular-plane count using the anisotropic
one-dimensional tail of the actual odd-dimensional quadratic form. -/
theorem oddOrthogonal_singular_plane_count_le {K : Type} [Field K] [Finite K] {a : ℕ}
    (h2 : (2:K) ≠ 0) (ha : 3≤a) :
    Nat.card (singularSubspaces (quadOdd a K) 2) ≤ 4*Nat.card K^(4*a-5) := by
  let g := oddTailIsometry a K
  rw [←card_singularSubspaces_eq g.toLinearEquiv g.map_app 2]
  let q := (Nat.card K:ℚ)
  have hq : (2:ℚ)≤q := by
    dsimp only [q]
    exact_mod_cast (show 2≤Nat.card K from Finite.one_lt_card)
  have hc := (orthogonal_geometry_tail_singular_subspace_count (K:=K) (r:=a)
    (by omega) (anisotropic_oddTailForm (K:=K)) (nondegenerate_oddTailForm h2) (k:=2) (by omega)).1
  have hI : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  rw [hI,finrank_unit_fun] at hc
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,one_mul,
    Finset.prod_insert (by decide : (1:ℕ) ∉ {2}),Finset.prod_singleton,
    Nat.sub_zero,pow_one,Nat.add_sub_cancel,show a+1-1-1=a-1 by omega] at hc
  have hCount : (Nat.card (singularSubspaces (quadTail a (oddTailForm K)) 2):ℚ) =
      ((q^a-1)*(q^a+1)*((q^(a-1)-1)*(q^(a-1)+1)))/((q-1)*(q^2-1)) := hc
  have hD : q^3/4≤(q-1)*(q^2-1) := by
    calc
      _ = (q/2)*(q^2/2) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by nlinarith) (by positivity) (by linarith)
  have hDp : 0<(q-1)*(q^2-1) := mul_pos (by linarith) (by nlinarith)
  have hNum : (q^a-1)*(q^a+1)*((q^(a-1)-1)*(q^(a-1)+1)) ≤ q^(4*a-2) := by
    have hpa : 1≤q^a := one_le_pow₀ (by linarith)
    have hpb : 1≤q^(a-1) := one_le_pow₀ (by linarith)
    calc
      _ = (q^(2*a)-1)*(q^(2*(a-1))-1) := by rw [pow_mul,pow_mul]; ring
      _ ≤ q^(2*a)*q^(2*(a-1)) :=
        mul_le_mul (sub_le_self _ zero_le_one) (sub_le_self _ zero_le_one)
          (sub_nonneg.mpr (one_le_pow₀ (by linarith : (1:ℚ)≤q))) (by positivity)
      _ = q^(4*a-2) := by rw [←pow_add]; congr 1; omega
  have hRat : (Nat.card (singularSubspaces (quadTail a (oddTailForm K)) 2):ℚ) ≤
      4*q^(4*a-5) := by
    rw [hCount]
    apply (div_le_iff₀ hDp).mpr
    calc
      _ ≤ q^(4*a-2) := hNum
      _ = (4*q^(4*a-5))*(q^3/4) := by
        rw [show 4*a-2=4*a-5+3 by omega,pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
  dsimp only [q] at hRat
  exact_mod_cast hRat

/-- The defining two-plane count with its exact denominator. -/
theorem oddOrthogonal_singular_plane_scaled_count_le {K : Type} [Field K] [Finite K] {a : ℕ}
    (h2 : (2:K) ≠ 0) (ha : 3≤a) :
    (Nat.card (singularSubspaces (quadOdd a K) 2):ℚ) *
      (((Nat.card K:ℚ)-1)*((Nat.card K:ℚ)^2-1)) ≤ (Nat.card K:ℚ)^(4*a-2) := by
  let g := oddTailIsometry a K
  rw [←card_singularSubspaces_eq g.toLinearEquiv g.map_app 2]
  let q := (Nat.card K:ℚ)
  have hq : (2:ℚ)≤q := by
    dsimp only [q]
    exact_mod_cast (show 2≤Nat.card K from Finite.one_lt_card)
  have hc := (orthogonal_geometry_tail_singular_subspace_count (K:=K) (r:=a)
    (by omega) (anisotropic_oddTailForm (K:=K)) (nondegenerate_oddTailForm h2) (k:=2) (by omega)).1
  have hI : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  rw [hI,finrank_unit_fun] at hc
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,one_mul,
    Finset.prod_insert (by decide : (1:ℕ) ∉ {2}),Finset.prod_singleton,
    Nat.sub_zero,pow_one,Nat.add_sub_cancel,show a+1-1-1=a-1 by omega] at hc
  have hCount : (Nat.card (singularSubspaces (quadTail a (oddTailForm K)) 2):ℚ) =
      ((q^a-1)*(q^a+1)*((q^(a-1)-1)*(q^(a-1)+1)))/((q-1)*(q^2-1)) := hc
  have hDp : 0<(q-1)*(q^2-1) := mul_pos (by linarith) (by nlinarith)
  have hNum : (q^a-1)*(q^a+1)*((q^(a-1)-1)*(q^(a-1)+1)) ≤ q^(4*a-2) := by
    have hpa : 1≤q^a := one_le_pow₀ (by linarith)
    have hpb : 1≤q^(a-1) := one_le_pow₀ (by linarith)
    calc
      _ = (q^(2*a)-1)*(q^(2*(a-1))-1) := by rw [pow_mul,pow_mul]; ring
      _ ≤ q^(2*a)*q^(2*(a-1)) :=
        mul_le_mul (sub_le_self _ zero_le_one) (sub_le_self _ zero_le_one)
          (sub_nonneg.mpr (one_le_pow₀ (by linarith : (1:ℚ)≤q))) (by positivity)
      _ = q^(4*a-2) := by rw [←pow_add]; congr 1; omega
  rw [hCount,div_mul_cancel₀ _ hDp.ne']
  exact hNum

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
