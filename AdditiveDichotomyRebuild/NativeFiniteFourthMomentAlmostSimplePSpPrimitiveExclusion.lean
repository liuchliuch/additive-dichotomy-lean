import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFieldExclusion

/-! The primitive weighted point orbit excludes the large odd prime-field
symplectic socles at fourth moments two and three. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix

noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- A symplectic socle of rank at least two over a prime field of order
at least seven is incompatible with fourth moment two. -/
theorem no_psp_large_odd_prime_field_socle_of_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (h7 : 7 ≤ p) (hK : LieModel K .PSp a p 1) :
    False :=
  no_psp_odd_field_socle_of_moment_two (f := 1) ρ hρ hd hm A e ha hp (by omega) le_rfl
    (by simpa only [pow_one] using h7) hK

/-- A symplectic socle of rank at least two over a prime field of order
at least seven is incompatible with fourth moment three and an actual
invariant bilinear form. -/
theorem no_psp_large_odd_prime_field_socle_of_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (h7 : 7 ≤ p) (hK : LieModel K .PSp a p 1) :
    False :=
  no_psp_odd_field_socle_of_moment_three (f := 1) ρ hρ hd B hB0 hB hm A e ha hp (by omega) le_rfl
    (by simpa only [pow_one] using h7) hK

/-- The moment-two exclusion in symplectic ranks at least three. -/
theorem no_psp_large_odd_prime_socle_of_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p.Prime)
    (h7 : 7 ≤ p) (hK : LieModel K .PSp a p 1) :
    False :=
  no_psp_large_odd_prime_field_socle_of_moment_two ρ hρ hd hm A e (by omega) hp h7 hK

/-- The moment-three exclusion in symplectic ranks at least three. -/
theorem no_psp_large_odd_prime_socle_of_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Mat ι) (hB0 : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p.Prime)
    (h7 : 7 ≤ p) (hK : LieModel K .PSp a p 1) :
    False :=
  no_psp_large_odd_prime_field_socle_of_moment_three ρ hρ hd B hB0 hB hm A e (by omega) hp h7 hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
