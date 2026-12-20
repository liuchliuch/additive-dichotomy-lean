import AdditiveDichotomyRebuild.NativeFiniteFittingCommutator

/-! Consequences for the actual normal p-core.  Primes not dividing the
represented dimension have central cyclic p-core; a nonzero preserved
form and moment three exclude every odd normal p-subgroup outright. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFittingPCore
open NativeFiniteFittingScalars NativeFiniteFittingCommutator NativeCharacteristicPCore
noncomputable section
set_option maxHeartbeats 1000000

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- The center of the actual normal p-core is cyclic, is represented by
an injective scalar character, and equals its intersection with the full center. -/
theorem moment_two_pCore_center
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    ∃ χ : Subgroup.center (pCore p G) →* ℂ, Function.Injective χ ∧
      (∀ z : Subgroup.center (pCore p G),
        (ρ z.val.val).val = χ z • (1 : Matrix ι ι ℂ)) ∧
      (Subgroup.center (pCore p G)).map (pCore p G).subtype =
        pCore p G ⊓ Subgroup.center G ∧ IsCyclic (Subgroup.center (pCore p G)) :=
  moment_two_normal_center ρ hf hd hm (pCore p G)

omit [Fact p.Prime] in
theorem moment_three_pCore_center
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    ∃ χ : Subgroup.center (pCore p G) →* ℂ, Function.Injective χ ∧
      (∀ z : Subgroup.center (pCore p G),
        (ρ z.val.val).val = χ z • (1 : Matrix ι ι ℂ)) ∧
      (Subgroup.center (pCore p G)).map (pCore p G).subtype =
        pCore p G ⊓ Subgroup.center G ∧ IsCyclic (Subgroup.center (pCore p G)) :=
  moment_three_normal_center ρ hf hd B hBn hB hm (pCore p G)

/-- A nontrivial normal p-core has a nontrivial center as an actual subgroup. -/
theorem pCore_center_nontrivial (hn : pCore p G ≠ ⊥) :
    Nontrivial (Subgroup.center (pCore p G)) := by
  have : Nontrivial (pCore p G) := (Subgroup.nontrivial_iff_ne_bot _).mpr hn
  exact (pCore_isPGroup p G).center_nontrivial

/-- A prime absent from the dimension cannot occur in the noncentral
part of any normal p-subgroup. -/
theorem moment_two_normal_p_central_cyclic_of_not_dvd
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hp : ¬ p ∣ Fintype.card ι) (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) :
    P ≤ Subgroup.center G ∧ IsCyclic P := by
  have ha : IsMulCommutative P := by
    by_contra hn
    exact hp (moment_two_normal_p_prime_dvd_dimension ρ hf hd hm P hP hn)
  obtain ⟨χ,hχ⟩ := NativeNormalAbelianScalars.moment_two_normal_abelian_scalar
    ρ hd hm P (fun a b => mul_comm' a b)
  exact ⟨NativeNormalAbelianScalars.le_center_of_scalar_character ρ hf P χ hχ,
    scalar_subgroup_cyclic ρ hf P χ hχ⟩

theorem moment_three_normal_p_central_cyclic_of_not_dvd
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (hp : ¬ p ∣ Fintype.card ι) (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) :
    P ≤ Subgroup.center G ∧ IsCyclic P := by
  have ha : IsMulCommutative P := by
    by_contra hn
    exact hp (moment_three_normal_p_prime_dvd_dimension ρ hf hd B hBn hB hm P hP hn)
  obtain ⟨χ,hχ⟩ := NativeNormalAbelianScalars.moment_three_normal_abelian_scalar
    ρ hd B hBn hB hm P (fun a b => mul_comm' a b)
  exact ⟨NativeNormalAbelianScalars.le_center_of_scalar_character ρ hf P χ hχ,
    scalar_subgroup_cyclic ρ hf P χ hχ⟩

theorem moment_two_pCore_central_cyclic_of_not_dvd
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hp : ¬ p ∣ Fintype.card ι) :
    pCore p G ≤ Subgroup.center G ∧ IsCyclic (pCore p G) :=
  moment_two_normal_p_central_cyclic_of_not_dvd ρ hf hd hm hp
    (pCore p G) (pCore_isPGroup p G)

theorem moment_three_pCore_central_cyclic_of_not_dvd
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (hp : ¬ p ∣ Fintype.card ι) :
    pCore p G ≤ Subgroup.center G ∧ IsCyclic (pCore p G) :=
  moment_three_normal_p_central_cyclic_of_not_dvd ρ hf hd B hBn hB hm hp
    (pCore p G) (pCore_isPGroup p G)

omit [Fintype G] [Fact p.Prime] in
/-- An actual scalar preserving a nonzero bilinear form has square one. -/
theorem scalar_preserving_form_sq (ζ : ℂ) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (h : (ζ • (1 : Matrix ι ι ℂ)) * B * (ζ • (1 : Matrix ι ι ℂ)).transpose = B) :
    ζ ^ 2 = 1 := by
  apply smul_left_injective ℂ hBn
  simpa [Matrix.transpose_smul,smul_mul_assoc,mul_smul_comm,smul_smul,pow_two] using h

/-- A nontrivial normal p-subgroup in the preserved-form moment-three
branch forces p = 2. The central prime-order witness is chosen internally. -/
theorem moment_three_normal_p_prime_eq_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (hn : P ≠ ⊥) : p = 2 := by
  have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hn
  obtain ⟨z,hz⟩ := pGroup_center_prime_order hP
  obtain ⟨χ,hi,hχ,_,_⟩ := moment_three_normal_center ρ hf hd B hBn hB hm P
  have hr : IsPrimitiveRoot (χ z) p := by
    rw [IsPrimitiveRoot.iff_orderOf,orderOf_injective χ hi]
    exact hz
  have hb := hB z.val.val
  rw [hχ z] at hb
  have hp : p ∣ 2 := hr.dvd_of_pow_eq_one 2 (scalar_preserving_form_sq (χ z) B hBn hb)
  exact (Nat.dvd_prime Nat.prime_two).mp hp |>.resolve_left (Fact.out : p.Prime).ne_one

/-- Every odd normal p-subgroup is trivial in the faithful form branch. -/
theorem moment_three_normal_odd_p_eq_bot
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (hp : p ≠ 2) (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) : P = ⊥ := by
  by_contra hn
  exact hp (moment_three_normal_p_prime_eq_two ρ hf hd B hBn hB hm P hP hn)

/-- Hence the actual p-core vanishes for every odd prime, without any
extraspecial or generalized Fitting classification hypothesis. -/
theorem moment_three_odd_pCore_eq_bot
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Matrix ι ι ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) (hp : p ≠ 2) :
    pCore p G = ⊥ :=
  moment_three_normal_odd_p_eq_bot ρ hf hd B hBn hB hm hp
    (pCore p G) (pCore_isPGroup p G)

end
end AdditiveDichotomyRebuild.NativeFiniteFittingPCore
