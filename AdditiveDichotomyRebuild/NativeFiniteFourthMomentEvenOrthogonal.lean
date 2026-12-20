import AdditiveDichotomyRebuild.NativeFiniteFourthMomentBinaryLinearDyadicForm
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenOrthogonal

/-! Primitive primes supplied by a complex fourth-moment representation
bound the permissible rank and field for its actual even orthogonal socle. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open NativeExtraspecialOperatorBasis
open NativePauliTransitiveCore
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.Timmesfeld CFSG.Timmesfeld.Bang

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The half-period bound for primitive binary primes in the actual
projective group, including possible outer automorphisms. -/
def evenOrthogonalPeriodCapacity (split : Bool) (a f : ℕ) : ℕ :=
  if split then f*(a-1) else f*a

theorem primitive_period_le_even_orthogonal_capacity {P : Type} [Group P] [Finite P]
    (A : AlmostSimpleData P) {a f k r : ℕ} {split : Bool} (hk : 3 ≤ k)
    (h : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hr : IsPrimitivePrimeDivisor r k) (hrP : r ∣ Nat.card P) :
    k ≤ 2 * evenOrthogonalPeriodCapacity split a f := by
  let S := A.simpleSubgroup
  have ⟨hf,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact h.admissible.2
  have hstd := h.statedClassicalModel_of_ne_zero (by omega)
  have houter : ∀ q : ℕ, q.Prime → 3 < q →
      q ∣ Nat.card (Outer S) → q ∣ f := by
    cases split
    · exact (even_orthogonal_minus_outer_control hstd).2
    · exact (even_orthogonal_plus_outer_control hstd).2
  have hcap : f*(a-1) ≤ evenOrthogonalPeriodCapacity split a f := by
    cases split
    · exact Nat.mul_le_mul_left f (Nat.sub_le _ _)
    · exact le_rfl
  have hkpos : 0 < k := by omega
  have hrBig : k < r := by
    letI : Fact r.Prime := ⟨hr.prime⟩
    have hd := ZMod.orderOf_dvd_card_sub_one (two_ne_zero_zmod (hr.ne_two hkpos))
    rw [primitive_binary_order hkpos hr] at hd
    have hrPos : 0 < r-1 := by have := hr.prime.two_le; omega
    have := Nat.le_of_dvd hrPos hd
    omega
  rw [← S.card_mul_index] at hrP
  rcases hr.prime.dvd_mul.mp hrP with hrS | hrI
  · rw [card_even_projective_orthogonal_of_model hstd] at hrS
    rcases primitive_dvd_orthogonal_order hkpos hr hrS with hs | ⟨i,hi,hd⟩
    · cases split
      · have hdiv := ((hr.dvd_add_one_iff hkpos (f*a)).mp hs).1
        exact Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))) hdiv
      · have hdiv := (hr.dvd_sub_one_iff hkpos (f*a)).mp hs
        have hle := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < f) (by omega : 0 < a)) hdiv
        have ha' : a ≤ 2*(a-1) := by omega
        apply hle.trans
        change f*a ≤ 2*(f*(a-1))
        calc
          f*a ≤ f*(2*(a-1)) := Nat.mul_le_mul_left f ha'
          _ = 2*(f*(a-1)) := by ac_rfl
    · have hi₁ := (Finset.mem_Icc.mp hi).1
      have hi₂ := (Finset.mem_Icc.mp hi).2
      have hle := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < f) (by omega : 0 < 2*i)) hd
      have hi' := (Nat.mul_le_mul_left f hi₂).trans hcap
      apply hle.trans
      calc
        f*(2*i) = 2*(f*i) := by ac_rfl
        _ ≤ 2*evenOrthogonalPeriodCapacity split a f := Nat.mul_le_mul_left 2 hi'
  · have hrf := houter r hr.prime (by omega) (hrI.trans (index_dvd_card_outer A))
    have hfk := Nat.le_of_dvd (by omega : 0 < f) hrf
    have hfcap : f ≤ evenOrthogonalPeriodCapacity split a f := by
      calc
        f = f*1 := by rw [Nat.mul_one]
        _ ≤ f*(a-1) := Nat.mul_le_mul_left f (show 1 ≤ a-1 by omega)
        _ ≤ evenOrthogonalPeriodCapacity split a f := hcap
    omega

section Complex

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The ordinary and form-preserving actual degree impose their respective
field-rank bounds on the even orthogonal socle. -/
theorem even_orthogonal_capacity_of_dyadic_moment
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f j : ℕ} {split : Bool}
    (hj : 5 ≤ j) (hd : Fintype.card ι = 2^j)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    j ≤ evenOrthogonalPeriodCapacity split a f + 1 := by
  rcases hm with h₂ | ⟨T,hT,hPres,h₃⟩
  · have hd₂ : 2 ≤ Fintype.card ι := by
      rw [hd]
      exact Nat.one_lt_two_pow (by omega)
    obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*j) (by omega) (by omega)
    have hrD : r ∣ Fintype.card ι^2-1 := by
      rw [hd,← pow_mul,mul_comm j 2]
      exact hr.dvd
    have h := primitive_period_le_even_orthogonal_capacity A (by omega) hModel hr
      (hrD.trans (degree_sq_sub_one_dvd_projective_order ρ hd₂ h₂))
    omega
  · obtain ⟨k,hk,r,hr,hrP⟩ := dyadic_form_moment_three_projective_period ρ T hT hPres h₃ hj hd
    have h := primitive_period_le_even_orthogonal_capacity A (by omega) hModel hr hrP
    omega

/-- In either original dyadic fourth-moment branch, the bounded rank-four
binary models are excluded, as are all other parameters below the
field-rank capacity required by the actual degree. -/
theorem no_even_orthogonal_socle_below_dyadic_capacity
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f j : ℕ} {split : Bool}
    (hj : 5 ≤ j) (hd : Fintype.card ι = 2^j)
    (hCap : evenOrthogonalPeriodCapacity split a f + 1 < j)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    False :=
  (not_le_of_gt hCap) (even_orthogonal_capacity_of_dyadic_moment ρ A hj hd hModel hm)

end Complex
end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
