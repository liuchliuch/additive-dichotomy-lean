import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddSuzukiWeights
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUCover
import AdditiveDichotomyRebuild.NativeWeilFusionCapacityModule
import CFSG.LieType.Suzuki.SuzukiOuterCyclic
import CFSG.LocalAnalysis.SectionRank.SuzukiCover
import CFSG.LocalAnalysis.ComponentInitial.SuzukiCoverBound

/-! Finite fourth-moment sectors exclude the entire Suzuki family above
one absolute degree cutoff, using the actual perfect central layer. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LieType.Ree CFSG.LieType.Suzuki
open CFSG.ShultStronglyClosedTI.SuzukiModel
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open NativeResidualMultiTensorCoordinatesLiftProduct
open NativeWeilFusionCapacity Representation
open CFSG.LieType.Steinberg.CentralExt.CoprimeSplit

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {G : Type*} {ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- In odd degree the determinant-one perfect layer's scalar kernel
has odd order. This applies to the actual projective central extension. -/
theorem odd_card_socle_lift_kernel
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hdOdd : Odd (Fintype.card ι))
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) :
    Odd (Nat.card (socleLiftProjection A).ker) := by
  let : Group.IsPerfect (socleLift A) := socleLift_perfect A
  let π := socleLiftProjection A
  let L := (Unitary.toUnits.comp ρ).comp (socleLift A).subtype
  let det : socleLift A →* ℂˣ := Matrix.GeneralLinearGroup.det.comp L
  have hdet (x : socleLift A) : det x = 1 :=
    perfect_eq_one_of_commute det (fun _ _ => mul_comm _ _) x
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := π.ker) 2 h
  have hz₀ : z ≠ 1 := by
    intro he
    rw [he, orderOf_one] at hz
    omega
  have hz₂ : z ^ 2 = 1 := by
    rw [← hz]
    exact pow_orderOf_eq_one z
  have hc : z.val.val ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    exact congrArg Subtype.val z.property
  have hdpos : 0 < Fintype.card ι := by
    obtain ⟨n, hn⟩ := hdOdd
    omega
  let : Nonempty ι := Fintype.card_pos_iff.mp hdpos
  let W := MultiplicityBellForms.representation ρ
  let : W.IsIrreducible := SmallMomentIrreducibility.isIrreducible_of_fourthMoment_lt_four
    (Unitary.toUnits.comp ρ) (fun g => (ρ g).property.1) hm
  obtain ⟨c, hcAct⟩ := irreducible_center_scalar W ⟨z.val.val, hc⟩
  have hmat : (ρ z.val.val).val = c • (1 : Matrix ι ι ℂ) := by
    apply Matrix.toLin'.injective
    change W z.val.val = Matrix.toLin' (c • (1 : Matrix ι ι ℂ))
    rw [hcAct, map_smul, Matrix.toLin'_one, Module.End.one_eq_id]
  have hpow : c ^ Fintype.card ι = 1 := by
    have hd := congrArg Units.val (hdet z.val)
    change Matrix.det (ρ z.val.val).val = 1 at hd
    simpa only [hmat, Matrix.det_smul, Matrix.det_one, mul_one] using hd
  have hsqMat : (ρ z.val.val).val ^ 2 = (1 : Matrix ι ι ℂ) := by
    have he := congrArg (fun x : π.ker => (ρ x.val.val).val) hz₂
    simpa only [Subgroup.coe_pow, map_pow, SubmonoidClass.coe_pow, Subgroup.coe_one,
      map_one, OneMemClass.coe_one] using he
  have hsq : c * c = 1 := by
    apply smul_left_injective ℂ (one_ne_zero : (1 : Matrix ι ι ℂ) ≠ 0)
    change (c * c) • (1 : Matrix ι ι ℂ) = (1 : ℂ) • (1 : Matrix ι ι ℂ)
    rw [one_smul]
    simpa only [pow_two, hmat, smul_mul_smul_comm, one_mul] using hsqMat
  have hunit : c = 1 := by
    rcases mul_self_eq_one_iff.mp hsq with hc | hc
    · exact hc
    · rw [hc, hdOdd.neg_one_pow] at hpow
      exact ((by norm_num : (-1 : ℂ) ≠ 1) hpow).elim
  apply hz₀
  apply Subtype.ext
  apply Subtype.ext
  apply hf
  apply Subtype.ext
  simpa only [hunit, one_smul, map_one, OneMemClass.coe_one] using hmat

private theorem degree_lower_suzuki_of_odd_kernel
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (hOdd : Odd (Nat.card (socleLiftProjection A).ker))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {p f : ℕ} (hK : SuzukiModel K p f) :
    2 ^ f * (2 ^ f - 1) ^ 2 ≤ 2 * Fintype.card ι ^ 2 := by
  obtain ⟨rfl, a, ha, F, _, _, rfl, hF, ⟨eF⟩⟩ := hK
  let S := CFSG.BenderSuzuki.MatrixGroups.SuzukiMatrixGroup a
  let e₀ : suzukiGroup a F ≃* S := suzukiGroupEquivSuzukiMatrixGroup hF
  let E := e.trans (eF.trans e₀)
  let π := socleLiftProjection A
  let k := E.toMonoidHom.comp π
  have hk : Function.Surjective k := E.surjective.comp (socleLiftProjection_surjective A)
  have hker : k.ker = π.ker := by
    ext x
    exact E.map_eq_one_iff
  have hc : k.ker ≤ Subgroup.center (socleLift A) := by
    rw [hker]
    exact socleLiftProjection_ker_central A
  have ho : Odd (Nat.card k.ker) := by
    rw [hker]
    exact hOdd
  obtain ⟨⟨b, hb, _⟩, _⟩ := CFSG.SectionRank.suzuki_odd_central_extension_splitting a
    ha k hk hc ho
  have hbi : Function.Injective b := by
    intro x y h
    have he := congrArg k h
    change (k.comp b) x = (k.comp b) y at he
    rw [hb] at he
    exact he
  let η := MultiplicityBellForms.representation ρ
  have hi : Function.Injective η := by
    intro x y h
    apply hf
    apply Subtype.ext
    exact Matrix.toLin'.injective h
  let σ := η.comp ((socleLift A).subtype.comp (b.comp e₀.toMonoidHom))
  have hσ : Function.Injective σ := hi.comp (Subtype.val_injective.comp (hbi.comp e₀.injective))
  have hn : σ (suzukiSElt a F 0 1) ≠ 1 := by
    intro h
    have he := hσ (h.trans σ.map_one.symm)
    rw [← suzukiSElt_zero_zero hF] at he
    exact one_ne_zero (suzukiSElt_inj.mp he).2
  simpa only [hF, Module.finrank_fintype_fun_eq_card] using
    degree_lower_suzuki_of_nontrivial_root hF σ hn

/-- The literal Suzuki layer has an odd kernel in an odd degree action,
so the same faithful matrix section supplies a degree lower bound. -/
theorem degree_lower_suzuki_odd
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hOdd : Odd (Fintype.card ι))
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {p f : ℕ} (hK : SuzukiModel K p f) :
    2 ^ f * (2 ^ f - 1) ^ 2 ≤ 2 * Fintype.card ι ^ 2 :=
  degree_lower_suzuki_of_odd_kernel ρ hf A (odd_card_socle_lift_kernel ρ hf hm hOdd A) e hK

/-- The finite moment bounds the full actual projective group using
the model's order and its cyclic field-outer factor. -/
theorem projective_order_le_suzuki {Q : Type*} [Group Q] [Finite Q]
    (A : AlmostSimpleData Q)
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K) {p f : ℕ}
    (hK : SuzukiModel K p f) : Nat.card Q ≤ 2 * f * (2 ^ f) ^ 5 := by
  obtain ⟨rfl, a, ha, F, _, _, rfl, hF, ⟨eF⟩⟩ := hK
  let e' := e.trans eF
  have hOut : Nat.card (Outer A.simpleSubgroup) ∣ 2 * a + 1 := by
    change Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer A.simpleSubgroup) ∣ _
    rw [Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e').toEquiv]
    exact (suzukiGroup_outer_isCyclic_card_dvd ha hF).2
  have hIdx : A.simpleSubgroup.index ≤ 2 * a + 1 :=
    Nat.le_of_dvd (by omega) ((index_dvd_card_outer A).trans hOut)
  let q := 2 ^ (2 * a + 1)
  have hCard : Nat.card A.simpleSubgroup = q ^ 2 * (q - 1) * (q ^ 2 + 1) := by
    rw [Nat.card_congr e'.toEquiv]
    exact suzuki_order hF
  have hq : 0 < q ^ 2 := by positivity
  calc
    Nat.card Q = Nat.card A.simpleSubgroup * A.simpleSubgroup.index :=
      A.simpleSubgroup.card_mul_index.symm
    _ ≤ (q ^ 2 * (q - 1) * (q ^ 2 + 1)) * (2 * a + 1) := by
      rw [hCard]
      exact Nat.mul_le_mul_left _ hIdx
    _ ≤ (q ^ 2 * q * (2 * q ^ 2)) * (2 * a + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (by omega))
    _ = 2 * (2 * a + 1) * q ^ 5 := by ring

private theorem suzuki_field_large_extension {f : ℕ} (hf : 14 ≤ f) : 512 * f ≤ 2 ^ f := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | succ f hf h => rw [pow_succ]; omega

private theorem no_suzuki_socle_of_degree_bound
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : 262144 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K) {p f : ℕ}
    (hK : SuzukiModel K p f)
    (hLower : 2 ^ f * (2 ^ f - 1) ^ 2 ≤ 2 * Fintype.card ι ^ 2) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let q := 2 ^ f
  let d := Fintype.card ι
  let Q := G ⧸ Subgroup.center G
  have hf₁ : 1 ≤ f := by
    obtain ⟨_, a, ha, F, _, _, hz, _, _⟩ := hK
    omega
  have hq₂ : 2 ≤ q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hf₁
  have hQpos : 0 < (Nat.card Q : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hstrict : d ^ 4 < 4 * Nat.card Q := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hm).trans_lt
      (mul_lt_mul_of_pos_right hm hQpos)
  have hQ : Nat.card Q ≤ 2 * f * q ^ 5 := projective_order_le_suzuki A e hK
  have hbound : d ^ 4 < 4 * (2 * f * q ^ 5) := hstrict.trans_le (Nat.mul_le_mul_left _ hQ)
  have hCube : q ^ 3 ≤ 8 * d ^ 2 := calc
    q ^ 3 = q * q ^ 2 := by ring
    _ ≤ q * (2 * (q - 1)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show q ≤ 2 * (q - 1) by omega) 2)
    _ = 4 * (q * (q - 1) ^ 2) := by ring
    _ ≤ 4 * (2 * d ^ 2) := Nat.mul_le_mul_left _ hLower
    _ = _ := by ring
  have hqlt : q < 512 * f := by
    have he : q * q ^ 5 < (512 * f) * q ^ 5 := calc
      q * q ^ 5 = (q ^ 3) ^ 2 := by ring
      _ ≤ (8 * d ^ 2) ^ 2 := Nat.pow_le_pow_left hCube 2
      _ = 64 * d ^ 4 := by ring
      _ < 64 * (4 * (2 * f * q ^ 5)) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = (512 * f) * q ^ 5 := by ring
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_right _ h)) he
  have hsmall : f ≤ 13 := by
    by_contra! h
    exact (not_lt_of_ge (suzuki_field_large_extension h)) hqlt
  have hqMax : q ≤ 6656 := by omega
  have hmax : 4 * (2 * f * q ^ 5) ≤ 4 * (2 * 13 * 6656 ^ 5) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ hsmall) (Nat.pow_le_pow_left hqMax 5))
  have hmin : 262144 ^ 4 ≤ d ^ 4 := Nat.pow_le_pow_left hd 4
  exact (by decide : ¬ 262144 ^ 4 < 4 * (2 * 13 * 6656 ^ 5))
    ((hmin.trans_lt hbound).trans_le hmax)

/-- At large odd degree the original Suzuki exclusion follows from the
faithful section of its actual perfect central lift. -/
theorem no_suzuki_socle_of_small_fourth_moment_odd
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hOdd : Odd (Fintype.card ι)) (hd : 262144 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K) {p f : ℕ}
    (hK : SuzukiModel K p f) : False :=
  no_suzuki_socle_of_degree_bound ρ hm hd A e hK (degree_lower_suzuki_odd ρ hf hm hOdd A e hK)

private theorem suzuki_perfect_central_kernel_coprime {E K : Type} [Group E] [Finite E]
    [Group.IsPerfect E] [Group K] [Finite K] {f : ℕ}
    (hK : LieModel K .twistedB2 0 2 f) (h8 : f ≠ 3)
    (φ : E →* K) (hφ : Function.Surjective φ) (hc : φ.ker ≤ Subgroup.center E) :
    Nat.Coprime 2 (Nat.card φ.ker) := by
  let N := copPart 2 φ.ker hc
  let g : E ⧸ N →* K := QuotientGroup.lift N φ (fun _ hx => hx.1)
  have hg : Function.Surjective g := fun y => by
    obtain ⟨x, rfl⟩ := hφ y
    exact ⟨(x : E ⧸ N), rfl⟩
  have hz : g.ker ≤ Subgroup.center (E ⧸ N) := by
    intro x hx
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    refine Subgroup.mem_center_iff.mpr fun t => ?_
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective t
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      Subgroup.mem_center_iff.mp (hc (show φ y = 1 from hx)) z]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpg : IsPGroup 2 g.ker := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨a, ha⟩ := exists_pow_prime_pow_mem_copPart (p := 2) hc (show φ y = 1 from hx)
    refine ⟨a, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, Subgroup.coe_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ha
  let : Group.IsPerfect (E ⧸ N) :=
    Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have hbot := (CFSG.LocalAnalysis.ComponentInitial.even_Suzuki_catalog_perfect_central_two_kernel_bound
    g hg hz hpg hK).2.1 h8
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  intro hp
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hp
  have hxN : (x : E) ∈ N := by
    have he : ((x : E) : E ⧸ N) ∈ g.ker := x.property
    rw [hbot, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at he
    exact he
  have he := hxN.2
  rw [Subgroup.orderOf_coe, hx] at he
  exact (by decide : ¬ Nat.Coprime 2 2) he

private theorem suzukiModel_of_lieModel {K : Type} [Group K] {f : ℕ}
    (h : LieModel K .twistedB2 0 2 f) : SuzukiModel K 2 f := by
  rcases h with ⟨ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, _, hS⟩
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)
  · exact hS

/-- The full fourth-moment exclusion is independent of degree parity.
The exceptional covering case has bounded order. All other models use
the Axiom bound on the two-part of the actual perfect central kernel. -/
theorem no_suzuki_socle_of_small_fourth_moment {G : Type} [Group G] [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : 262144 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {f : ℕ} (hModel : LieModel A.simpleSubgroup .twistedB2 0 2 f) : False := by
  let e := MulEquiv.refl A.simpleSubgroup
  have hS := suzukiModel_of_lieModel hModel
  by_cases hf3 : f = 3
  · subst f
    let Q := G ⧸ Subgroup.center G
    let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hQ := projective_order_le_suzuki A e hS
    have hpos : 0 < (Nat.card Q : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hOrder : Fintype.card ι ^ 4 < 4 * Nat.card Q := by
      exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hm).trans_lt
        (mul_lt_mul_of_pos_right hm hpos)
    have hbound := Nat.mul_le_mul_left 4 hQ
    exact (by decide : ¬ 262144^4 < 4 * (2 * 3 * (2^3)^5))
      (((Nat.pow_le_pow_left hd 4).trans_lt hOrder).trans_le hbound)
  · letI : Group.IsPerfect (socleLift A) := socleLift_perfect A
    have hcop := suzuki_perfect_central_kernel_coprime hModel hf3 (socleLiftProjection A)
      (socleLiftProjection_surjective A) (socleLiftProjection_ker_central A)
    have hOdd := Nat.coprime_two_left.mp hcop
    exact no_suzuki_socle_of_degree_bound ρ hm hd A e hS
      (degree_lower_suzuki_of_odd_kernel ρ hf A hOdd e hS)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
