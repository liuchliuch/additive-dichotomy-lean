import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddSuzuki

/-! Odd local Sylow groups lift canonically whenever the degree is
coprime to the defining prime, or the actual image preserves a form. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Representation NativeResidualAlmostSimple NativeWeilFusionCapacity
open NativeResidualMultiTensorCoordinatesLiftProduct

noncomputable section
set_option maxHeartbeats 1500000

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem scalar_of_socleLift_kernel
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (z : (socleLiftProjection A).ker) :
    ∃ c : ℂ, (ρ z.val.val).val = c • (1 : Matrix ι ι ℂ) ∧ c ^ Fintype.card ι = 1 := by
  let : Group.IsPerfect (socleLift A) := socleLift_perfect A
  let L := (Unitary.toUnits.comp ρ).comp (socleLift A).subtype
  let det : socleLift A →* ℂˣ := Matrix.GeneralLinearGroup.det.comp L
  have hd := congrArg Units.val (perfect_eq_one_of_commute det (fun _ _ => mul_comm _ _) z.val)
  change Matrix.det (ρ z.val.val).val = 1 at hd
  have hc : z.val.val ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    exact congrArg Subtype.val z.property
  let W := MultiplicityBellForms.representation ρ
  let : W.IsIrreducible := SmallMomentIrreducibility.isIrreducible_of_fourthMoment_lt_four
    (Unitary.toUnits.comp ρ) (fun g => (ρ g).property.1) hm
  obtain ⟨c, hcAct⟩ := irreducible_center_scalar W ⟨z.val.val, hc⟩
  have hmat : (ρ z.val.val).val = c • (1 : Matrix ι ι ℂ) := by
    apply Matrix.toLin'.injective
    change W z.val.val = Matrix.toLin' (c • (1 : Matrix ι ι ℂ))
    rw [hcAct, map_smul, Matrix.toLin'_one, Module.End.one_eq_id]
  exact ⟨c,hmat,by simpa only [hmat, Matrix.det_smul, Matrix.det_one, mul_one] using hd⟩

private theorem prime_coprime_socleLift_kernel_of_scalar_order
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {p r : ℕ} (hp : p.Prime)
    (hc : Nat.Coprime p r)
    (hs : ∀ (z : (socleLiftProjection A).ker) (c : ℂ),
      (ρ z.val.val).val = c • (1 : Matrix ι ι ℂ) → c ^ Fintype.card ι = 1 → c ^ r = 1) :
    Nat.Coprime p (Nat.card (socleLiftProjection A).ker) := by
  rw [hp.coprime_iff_not_dvd]
  intro h
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p h
  obtain ⟨c, hmat, hdet⟩ := scalar_of_socleLift_kernel ρ hm A z
  have hzpow : z ^ p = 1 := hz ▸ pow_orderOf_eq_one z
  have hMpow := congrArg (fun z : (socleLiftProjection A).ker => (ρ z.val.val).val) hzpow
  have hMpow' : (ρ z.val.val).val ^ p = (1 : Matrix ι ι ℂ) := by
    simpa only [Subgroup.coe_pow,map_pow,SubmonoidClass.coe_pow,Subgroup.coe_one,
      map_one,OneMemClass.coe_one] using hMpow
  have hcp : c ^ p = 1 := by
    apply smul_left_injective ℂ (one_ne_zero : (1 : Matrix ι ι ℂ) ≠ 0)
    simpa only [hmat, smul_pow, one_pow, one_smul] using hMpow'
  have he : orderOf c = 1 := Nat.eq_one_of_dvd_coprimes hc
    (orderOf_dvd_of_pow_eq_one hcp) (orderOf_dvd_of_pow_eq_one (hs z c hmat hdet))
  have hc1 : c = 1 := orderOf_eq_one_iff.mp he
  have hz1 : z = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    simpa only [hc1, one_smul, map_one, OneMemClass.coe_one] using hmat
  rw [hz1,orderOf_one] at hz
  exact hp.ne_one hz.symm

/-- The actual perfect layer has no central kernel at any prime
coprime to the represented degree. -/
theorem socleLift_kernel_coprime_of_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {p : ℕ} (hp : p.Prime)
    (hc : Nat.Coprime p (Fintype.card ι)) :
    Nat.Coprime p (Nat.card (socleLiftProjection A).ker) :=
  prime_coprime_socleLift_kernel_of_scalar_order ρ hρ hm A hp hc (fun _ _ _ h => h)

/-- A genuine form requires every central scalar to square to one,
so the actual perfect layer has kernel coprime to every odd prime. -/
theorem socleLift_kernel_coprime_of_form
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (B : Matrix ι ι ℂ) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B) :
    Nat.Coprime p (Nat.card (socleLiftProjection A).ker) := by
  refine prime_coprime_socleLift_kernel_of_scalar_order ρ hρ hm A hp
    (Nat.coprime_comm.mp (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hodd))) ?_
  intro z c hmat _
  have h := hB z.val.val
  rw [hmat,Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_smul,← pow_two] at h
  exact smul_left_injective ℂ hB0 (h.trans (one_smul ℂ B).symm)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
