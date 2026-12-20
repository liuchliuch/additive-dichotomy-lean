import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedSpectrum

/-! The two point projection traces at a field-three involution cannot realize the
form-adjoint trace when some line is moved to a nonorthogonal line. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open Matrix
open scoped BigOperators

noncomputable section

/-- The scaled projection trace has a nonzero contribution from every moved
nonorthogonal point. The two fixed-point terms and the closed-perp row size
cancel in the difference. -/
theorem field_three_involution_trace_obstruction
    {X : Type*} [Fintype X] [DecidableEq X]
    (τ : X ≃ X) (O A PPos PNeg : Matrix X X ℂ) (c : X → ℂ)
    {z k w : ℂ} (hO : ∀ x, O (τ x) x=0 ∨ O (τ x) x=1)
    (hmove : ∃ x, O (τ x) x=0)
    (hc : ∀ x, τ x=x → c x=1)
    (hcA : ∀ x, c x*A (τ x) x=1-O (τ x) x)
    (hk : k=(Fintype.card X : ℂ)-3*z^2)
    (hw : w*(Fintype.card X : ℂ)=3*(k-z))
    (hPos : ∀ x, 4*z*PPos (τ x) x=3*z*(if τ x=x then 1 else 0)-3*O (τ x) x+w)
    (hNeg : ∀ x, 4*z*PNeg (τ x) x=3*z*(if τ x=x then 1 else 0)-A (τ x) x)
    (htrace : (∑ x, PPos (τ x) x) - (∑ x, c x*PNeg (τ x) x) + 1 =
      (-9*z+1)/4) : False := by
  classical
  have hentry (x : X) : 4*z*(PPos (τ x) x-c x*PNeg (τ x) x) =
      4*(1-O (τ x) x)+w-3 := by
    have hfix : c x*(3*z*(if τ x=x then (1:ℂ) else 0)) =
        3*z*(if τ x=x then (1:ℂ) else 0) := by
      by_cases hx : τ x=x
      · simp [hx,hc x hx]
      · simp [hx]
    calc
      4*z*(PPos (τ x) x-c x*PNeg (τ x) x) =
          4*z*PPos (τ x) x - c x*(4*z*PNeg (τ x) x) := by ring
      _ = 4*(1-O (τ x) x)+w-3 := by rw [hPos,hNeg,mul_sub,hfix,hcA]; ring
  have hsum : 4*z*((∑ x, PPos (τ x) x)-(∑ x, c x*PNeg (τ x) x)) =
      4*(∑ x, (1-O (τ x) x))+(Fintype.card X : ℂ)*w-3*(Fintype.card X : ℂ) := by
    calc
      _ = ∑ x, 4*z*(PPos (τ x) x-c x*PNeg (τ x) x) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      _ = ∑ x, (4*(1-O (τ x) x)+w-3) := Finset.sum_congr rfl (fun x _ => hentry x)
      _ = _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        ring
  have hsum' := congrArg (fun t : ℂ => 4*z*t) htrace
  have hzsum : (∑ x : X, (1-O (τ x) x)) = 0 := by
    rw [mul_add,mul_one] at hsum'
    have hconst : (Fintype.card X : ℂ)*w = 3*((Fintype.card X : ℂ)-3*z^2-z) := by
      rw [mul_comm,hw,hk]
    linear_combination (hsum' - hsum - hconst) / 4
  let Y := {x : X // O (τ x) x=0}
  letI : Fintype Y := Fintype.ofFinite _
  have hcSum : (∑ x : X, (1-O (τ x) x)) = (Fintype.card Y : ℂ) := by
    calc
      _ = ∑ x : X, (if O (τ x) x=0 then (1:ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        rcases hO x with hx | hx <;> simp [hx]
      _ = _ := by
        rw [Finset.sum_boole]
        exact_mod_cast (Fintype.card_of_subtype (Finset.univ.filter fun x : X => O (τ x) x=0)
          (by intro x; simp)).symm
  rw [hcSum] at hzsum
  obtain ⟨x,hx⟩ := hmove
  letI : Nonempty Y := ⟨⟨x,hx⟩⟩
  exact (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card Y ≠ 0)) hzsum

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
