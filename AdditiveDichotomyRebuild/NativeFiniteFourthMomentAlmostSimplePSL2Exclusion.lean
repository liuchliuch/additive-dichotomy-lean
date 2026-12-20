import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSL2Orders
import CFSG.LieType.Steinberg.CentralExt.SL2CentrallyClosed
import CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof

/-! Exclude PSL₂(2^s) as the actual socle in degree at least sixteen.
CFSG constructs a section into the original central preimage and gives the
cross-characteristic degree bound on the restriction to that section. The
fourth moment bounds the order of the actual projective ambient group. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativePrimitiveNormalRestrictionPreimage
open NativeResidualTensorFactors Representation Module
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- The cross-characteristic lower bound for the actual original
representation, via CFSG's section of the full central preimage. -/
theorem degree_lower_psl_two_even (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hρ : Function.Injective ρ) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {s : ℕ} (hs : 3 ≤ s) (hK : LieModel K .PSL 2 2 s) : 2 ^ s - 1 ≤ Fintype.card ι := by
  obtain ⟨F, _, _, hF, ⟨e₀⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel hK
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fintype F := Fintype.ofFinite F
  have : CharP F 2 := charP_of_card_eq_prime_pow (by rwa [← Nat.card_eq_fintype_card])
  let e₁ := e.trans (e₀.trans (LinearCover.projectiveSLTwoEquivSL F))
  let p := preimageProjection A.simpleSubgroup
  let f := e₁.toMonoidHom.comp p
  have hp : Function.Surjective p := preimageProjection_surjective _
  have hf : Function.Surjective f := e₁.surjective.comp hp
  have hker : f.ker = p.ker := by
    ext x
    exact e₁.map_eq_one_iff
  have hc : f.ker ≤ Subgroup.center (fullPreimage A.simpleSubgroup) := by
    rw [hker]
    exact preimageProjection_ker_central _
  have hF8 : 8 ≤ Nat.card F := by
    rw [hF]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hs
  have hF9 : Nat.card F ≠ 9 := by
    have hev : Even ((2 : ℕ) ^ s) := Nat.even_pow.mpr ⟨even_two, by omega⟩
    rw [← hF] at hev
    intro he
    rw [he] at hev
    exact (by decide : ¬ Even (9 : ℕ)) hev
  obtain ⟨b, hb⟩ := CFSG.LieType.Steinberg.CentralExt.SL2Closed.sl2_exists_section_of_central
    (by omega) hF9 hf hc
  have hbi : Function.Injective b := fun x y h => by
    simpa only [hb] using congrArg f h
  let σ := (MultiplicityBellForms.representation ρ).comp
    ((fullPreimage A.simpleSubgroup).subtype.comp b)
  have hσ : Function.Injective σ := by
    intro x y h
    apply hbi
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective h
  let V₀ := Fin (Fintype.card ι) → ℂ
  let E : (ι → ℂ) ≃ₗ[ℂ] V₀ := LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin ι).symm
  let σ₀ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) F) V₀ :=
    { toFun := fun g => E.conj (σ g)
      map_one' := by
        apply LinearMap.ext
        intro v
        change E (σ 1 (E.symm v)) = v
        simp
      map_mul' g h := by
        apply LinearMap.ext
        intro v
        change E (σ (g * h) (E.symm v)) = E (σ g (E.symm (E (σ h (E.symm v)))))
        simp [Module.End.mul_apply] }
  have hσ₀ : Function.Injective σ₀ := E.conj.injective.comp hσ
  have h := (CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof.finrank_bounds
    (by norm_num : (2 : ℂ) ≠ 0) σ₀ hσ₀).1
  rwa [hF, show finrank ℂ V₀ = Fintype.card ι by
    simp [V₀, Module.finrank_fintype_fun_eq_card]] at h

private theorem four_mul_add_four_le_two_pow {s : ℕ} (hs : 5 ≤ s) : 4 * s + 4 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ]
    omega

variable [Fintype G]

/-- No almost-simple projective group with actual PSL₂(2^s) socle can
have fourth moment below four in faithful degree at least sixteen.
The conclusion includes the moment-two and both moment-three cases. -/
theorem no_psl_two_even_socle_of_small_fourth_moment
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : 16 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {s : ℕ} (hs : 2 ≤ s) (hK : LieModel K .PSL 2 2 s) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let Q := G ⧸ Subgroup.center G
  have hqpos : 0 < (Nat.card Q : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hstrict : Fintype.card ι ^ 4 < 4 * Nat.card Q := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hm).trans_lt
      (mul_lt_mul_of_pos_right hm hqpos)
  have hbound : Nat.card Q ≤ s * (2 ^ s * ((2 ^ s) ^ 2 - 1)) :=
    projective_order_le_psl_two_even A e (by omega) hK
  have hcoef : 4 * Nat.card Q ≤ 4 * (s * (2 ^ s * ((2 ^ s) ^ 2 - 1))) :=
    Nat.mul_le_mul_left _ hbound
  by_cases hsmall : s < 5
  · have hmin : 16 ^ 4 ≤ Fintype.card ι ^ 4 := Nat.pow_le_pow_left hd 4
    interval_cases s <;> norm_num at hcoef hmin <;> omega
  · have hsl : 5 ≤ s := by omega
    have hlower := degree_lower_psl_two_even ρ hρ A e (by omega) hK
    let q : ℕ := 2 ^ s
    have hq : 4 * s + 4 ≤ q := four_mul_add_four_le_two_pow hsl
    have hq2 : 2 ≤ q := by omega
    have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hdim : (q : ℝ) - 1 ≤ (Fintype.card ι : ℝ) := by
      have hn : ((q - 1 : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hlower
      rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hn
    have hqR : 4 * (s : ℝ) ≤ (q : ℝ) - 4 := by
      have h := (show (4 : ℝ) * (s : ℝ) + 4 ≤ (q : ℝ) by exact_mod_cast hq)
      linarith
    have hpow : ((q : ℝ) - 1) ^ 4 ≤ (Fintype.card ι : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by linarith) hdim _
    have hsimple : 4 * Nat.card Q ≤ (4 * s) * q ^ 3 := calc
      4 * Nat.card Q ≤ 4 * (s * (q * (q ^ 2 - 1))) := hcoef
      _ = (4 * s) * (q * (q ^ 2 - 1)) := by ring
      _ ≤ (4 * s) * (q * q ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = _ := by ring
    have hbin : ((q : ℝ) - 4) * (q : ℝ) ^ 3 ≤ ((q : ℝ) - 1) ^ 4 := by
      have hnonneg : 0 ≤ (q : ℝ) * (6 * (q : ℝ) - 4) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [hnonneg]
    have hle : 4 * (Nat.card Q : ℝ) ≤ (Fintype.card ι : ℝ) ^ 4 := calc
      4 * (Nat.card Q : ℝ) ≤ (4 * (s : ℝ)) * (q : ℝ) ^ 3 := by exact_mod_cast hsimple
      _ ≤ ((q : ℝ) - 4) * (q : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hqR (by positivity)
      _ ≤ ((q : ℝ) - 1) ^ 4 := hbin
      _ ≤ _ := hpow
    exact (not_lt_of_ge (by exact_mod_cast hle)) hstrict

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
