import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicLinearParameters
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreBinarySymplecticBlocks
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreReductionReflection
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEvenOrthogonal

/-! The lower binary symplectic model also gives the literal
orthogonal core on the full space of labels. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module Representation QuadraticMap
open NativeBinaryGLCocycle NativeParitySubdirect NativePauliTransitiveCore
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ClassicalGroups.Orthogonal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem split_dyadic_orthogonal_of_even_symplectic_model
    {d a f j : ℕ} (hd : 16 ≤ d) (hPow : d=2^(j+1))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3)
    (hI : IsIrreducible ((labelRepresentation Q).comp N.subtype))
    (model : LieModel N .PSp a 2 f) : elementaryGroup A ≤ Q := by
  classical
  obtain ⟨rfl,rfl⟩ := split_dyadic_symplectic_is_lower_binary hd hPow A hA Q hO hT N hC model
  obtain ⟨-,K,hKfield,hKfin,hK,⟨E⟩⟩ := model.statedClassicalModel_of_ne_zero (by omega)
  let : Field K := hKfield
  let : Finite K := hKfin
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two (by decide) hK
  let : Fintype K := Fintype.ofFinite K
  let φ : K ≃+* ZMod 2 := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_zmod,hK]
    decide)
  let eN := E.trans ((statedSpEquivProjectiveOfCharTwo (K := K) (d-1)).symm.trans
    (BinarySymplecticSix.statedSpCongr φ (d-1)))
  let ρ := (Q.subtype.comp N.subtype).comp eN.symm.toMonoidHom
  have injρ : Function.Injective ρ :=
    Q.subtype_injective.comp (N.subtype_injective.comp eN.symm.injective)
  have hDim : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  have hcard : 4 ≤ Fintype.card (Fin (d-1)) := by simp; omega
  have hV : finrank (ZMod 2) (HyperbolicSpace d) ≤ 2*Fintype.card (Fin (d-1))+2 := by
    rw [hDim,Fintype.card_fin]
    omega
  rcases binary_block_rank_one_or_invariant_line (binarySymplecticBlockSystem (d-1))
      hcard ρ injρ hV with ⟨g,hg⟩ | ⟨L,hL,hStable⟩
  · have hNondeg : (polarBilin A).Nondegenerate := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      exact standard_quadratic_nondegenerate (by omega : 1 ≤ k) hA
    have hLtrans (x y : HyperbolicSpace d) (hx : A x ≠ 0) (hy : A y ≠ 0) :
        ∃ g : Q, g.val x = y :=
      hT x y (fun h => hx (by simp [h])) (fun h => hy (by simp [h]))
        (((zero_or_one_zmod (A x)).resolve_left hx).trans
          ((zero_or_one_zmod (A y)).resolve_left hy).symm)
    have hRank : finrank (ZMod 2)
        (((eN.symm g).val.val).toLinearMap - LinearMap.id).range = 1 := by
      change finrank (ZMod 2) ((ρ g).toLinearMap - LinearMap.id).range = 1 at hg
      have hρg : ρ g = (eN.symm g).val.val := rfl
      rwa [hρg] at hg
    have he := eq_orthogonalGroup_of_rank_one_displacement hNondeg
      (by omega : 5 ≤ finrank (ZMod 2) (HyperbolicSpace d)) hO hLtrans
      (eN.symm g).val.property hRank
    rw [he]
    exact elementaryGroup_le_orthogonalGroup A
  · let R : Representation (ZMod 2) N (HyperbolicSpace d) :=
      (labelRepresentation Q).comp N.subtype
    let S : Subrepresentation R :=
      { toSubmodule := L
        apply_mem_toSubmodule := by
          intro g x hx
          obtain ⟨u,rfl⟩ := eN.symm.surjective g
          change ρ u x ∈ L
          exact hStable u x hx }
    let : IsSimpleOrder (Subrepresentation R) := hI
    rcases eq_bot_or_eq_top S with h | h
    · have he : L=⊥ := congrArg Subrepresentation.toSubmodule h
      rw [he,finrank_bot] at hL
      omega
    · have he : L=⊤ := congrArg Subrepresentation.toSubmodule h
      rw [he,finrank_top,hDim] at hL
      omega

/-- The surviving binary symplectic parameters are themselves
incompatible with the actual irreducible normal core. -/
theorem no_split_dyadic_even_symplectic_model
    {d a f j : ℕ} (hd : 16 ≤ d) (hPow : d=2^(j+1))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [Group.IsPerfect N] (hN : N ≠ ⊥)
    (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3)
    (hI : IsIrreducible ((labelRepresentation Q).comp N.subtype)) :
    ¬ LieModel N .PSp a 2 f := by
  intro model
  have hΩ := split_dyadic_orthogonal_of_even_symplectic_model hd hPow A hA Q hO hT N hC hI model
  obtain ⟨rfl,rfl⟩ := split_dyadic_symplectic_is_lower_binary hd hPow A hA Q hO hT N hC model
  have hStd : IsStdSpace true A (d-1+1) := by rwa [show d-1+1=d by omega]
  have hnd : (polarBilin A).Nondegenerate := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    exact standard_quadratic_nondegenerate (by omega : 1 ≤ k) hA
  have hV : finrank (ZMod 2) (HyperbolicSpace d)=2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  let H := (elementaryGroup A).subgroupOf Q
  let φ := Q.subtype.comp N.subtype
  have hφ : φ.range ≤ Q := by rintro _ ⟨x,rfl⟩; exact x.val.property
  have hφO := hφ.trans hO
  have hPerfect : commutator N = ⊤ := Group.IsPerfect.commutator_eq_top
  have hMap := map_commutator_eq φ
  rw [hPerfect,Subgroup.map_top] at hMap
  have hComm := commutator_orthogonalGroup_eq_elementaryGroup_f2 hnd
    (by omega : 4 ≤ finrank (ZMod 2) (HyperbolicSpace d)) (Or.inl (by omega))
  have hle : N ≤ H := by
    intro x hx
    have he := Subgroup.commutator_mono hφO hφO
    rw [←hMap,hComm] at he
    exact he ⟨⟨x,hx⟩,rfl⟩
  let eH := Subgroup.subgroupOfEquivOfLe hΩ
  let : IsSimpleGroup (elementaryGroup A) :=
    isSimpleGroup_elementaryGroup_of_six_le_finrank hnd (by omega)
  let : IsSimpleGroup H := eH.isSimpleGroup
  have hNH : N=H := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.subgroupOf H) with hb | ht
    · have he := Subgroup.subgroupOf_eq_bot.mp hb
      exact (hN (by rwa [disjoint_iff,(inf_eq_left.mpr hle)] at he)).elim
    · exact le_antisymm hle (Subgroup.subgroupOf_eq_top.mp ht)
  have hCard : Nat.card N = orthogonalOrder true d 1 := by
    have he := (Nat.card_congr eH.toEquiv).trans (card_standard_binary_omega (by omega) hStd)
    change Nat.card H = orthogonalOrder true (d-1+1) 1 at he
    rwa [←hNH,show d-1+1=d by omega] at he
  have hTwo : 2^(d*(d-1)) ∣ Nat.card N := by
    rw [hCard,orthogonalOrder,pow_one]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  obtain ⟨-,K,_,_,hK,⟨e⟩⟩ := model.statedClassicalModel_of_ne_zero (by omega)
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two (by decide) hK
  let : Fintype K := Fintype.ofFinite K
  let ζ : K ≃+* ZMod 2 := FiniteField.ringEquivOfCardEq (by
    rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,Nat.card_zmod,hK]
    decide)
  let eN := e.trans ((statedSpEquivProjectiveOfCharTwo (K := K) (d-1)).symm.trans
    (BinarySymplecticSix.statedSpCongr ζ (d-1)))
  rw [Nat.card_congr eN.toEquiv] at hTwo
  have ht := ordProj_two_le_of_dvd Nat.card_pos.ne' hTwo
  rw [ordProj_two_two_pow,symplectic_two_part] at ht
  have hd' := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp ht
  have hlt : (d-1)^2 < d*(d-1) := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
