import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryLineProjection

/-! Coefficients of the unitary line projection selected by the larger
nonconstant irreducible constituent. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.ClassicalGroups.UnitaryFlag CFSG.LinearGroups
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem unitary_line_projection_coefficients {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (A P : Matrix X X ℂ) (x k c α β γ : ℂ)
    (diag : ∀ t, A t t = 1)
    (orth : ∃ u v, u ≠ v ∧ A u v = 1) (nonorth : ∃ u v, u ≠ v ∧ A u v = 0)
    (hAJ : A * rankThreeAllOnes X = k • rankThreeAllOnes X)
    (hJA : rankThreeAllOnes X * A = k • rankThreeAllOnes X)
    (hAA : A * A = (x ^ 2 / 2) • (1 : Matrix X X ℂ) +
      (x / 2) • A + c • rankThreeAllOnes X)
    (hsub : (Fintype.card X : ℂ) - k = 2*x^2)
    (hP : P = α • 1 + β • A + γ • rankThreeAllOnes X)
    (hPP : P * P = P) (hP1 : P * rankThreeAllOnes X = 0) (htr0 : P.trace ≠ 0)
    (htr₁ : P.trace ≠ (Fintype.card X : ℂ) - 1)
    (htr₂ : 3 * P.trace ≠ (Fintype.card X : ℂ) - 1 + 4*x)
    (hx : x ≠ 0) :
    P = (2/3 : ℂ) • 1 - (2/(3*x)) • A +
      ((2/(3*x)) * (k-x)/(Fintype.card X:ℂ)) • rankThreeAllOnes X := by
  let N := (Fintype.card X : ℂ)
  let J := rankThreeAllOnes X
  have hJJ : J * J = N • J := by
    ext i j
    simp [J, N, rankThreeAllOnes, Matrix.mul_apply]
  have hPJ : P * J = (α + β*k + γ*N) • J := by
    rw [hP]
    change (α • 1 + β • A + γ • J) * J = _
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, show A*J = k • J from hAJ,
      hJJ, smul_smul, add_smul]
  have hconst : α+β*k+γ*N = 0 := by
    rw [show P*J = 0 from hP1] at hPJ
    obtain ⟨i⟩ := (inferInstance : Nonempty X)
    simpa [J, rankThreeAllOnes] using congrArg (fun M : Matrix X X ℂ => M i i) hPJ.symm
  have htrace : P.trace = α*(N-1) + 2*β*x^2 := by
    have hA : A.trace = N := by simp [Matrix.trace, diag, N]
    have hJ : J.trace = N := by simp [Matrix.trace, J, rankThreeAllOnes, N]
    have ht : P.trace = α*N + β*N + γ*N := by
      rw [hP]
      change (α • 1 + β • A + γ • J).trace = _
      simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hA, hJ, N]
    exact (show P.trace = α*(N-1) + β*(N-k) by linear_combination ht + hconst).trans
      (by rw [show N-k = 2*x^2 from hsub]; ring)
  let θ := 2*α*γ + β^2*c + 2*β*γ*k + γ^2*N
  have hsquare : P*P = (α^2 + β^2*(x^2/2)) • (1 : Matrix X X ℂ) +
      (2*α*β + β^2*(x/2)) • A + θ • J := by
    rw [hP]
    change (α • 1 + β • A + γ • J) * (α • 1 + β • A + γ • J) = _
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, show A*J = k • J from hAJ, show J*A = k • J from hJA,
      show A*A = _ + c • J from hAA, hJJ, smul_smul, smul_add]
    dsimp only [θ]
    module
  have hcoef : (α^2 + β^2*(x^2/2)-α) • (1 : Matrix X X ℂ) +
      (2*α*β + β^2*(x/2)-β) • A + (θ-γ) • J = 0 := by
    rw [hsquare, hP] at hPP
    linear_combination (norm := module) hPP
  obtain ⟨i, j, hij, h0⟩ := nonorth
  have hγ : θ-γ = 0 := by
    simpa [J, rankThreeAllOnes, Matrix.one_apply, hij, h0] using
      congrArg (fun M : Matrix X X ℂ => M i j) hcoef
  obtain ⟨q, t, hqt, h1⟩ := orth
  have hβ : 2*α*β + β^2*(x/2)-β = 0 := by
    simpa [hγ, J, rankThreeAllOnes, Matrix.one_apply, hqt, h1] using
      congrArg (fun M : Matrix X X ℂ => M q t) hcoef
  have hα : α^2 + β^2*(x^2/2)-α = 0 := by
    simpa [hγ, hβ] using congrArg (fun M : Matrix X X ℂ => M i i) hcoef
  by_cases hb0 : β = 0
  · have hprod : α*(α-1) = 0 := by rw [hb0] at hα; linear_combination hα
    rcases mul_eq_zero.mp hprod with h | h
    · exact (htr0 (by simp [htrace,hb0,h])).elim
    · exact (htr₁ (by simpa [N, hb0, sub_eq_zero.mp h] using htrace)).elim
  have ht : 2*α + β*x/2 - 1 = 0 := by
    refine (mul_eq_zero.mp (show (2*α+β*x/2-1)*β = 0 by linear_combination hβ)).resolve_right hb0
  have hβsq : (3*β*x/2)^2 = 1 := by
    linear_combination 4*hα - ((4*α-2-β*x)/2)*ht
  obtain hs | hs := mul_self_eq_one_iff.mp (by simpa only [pow_two] using hβsq)
  · exfalso
    apply htr₂
    change 3 * P.trace = N-1+4*x
    linear_combination 3*htrace + (3/2)*(N-1)*ht - ((N-1)/2-4*x)*hs
  have hβ' : β = -(2/(3*x)) := by
    field_simp [hx]
    linear_combination 2*hs
  have hα' : α = 2/3 := by linear_combination (1/2)*ht - (1/6)*hs
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hγ' : γ = (2/(3*x)) * (k-x)/N := by
    rw [hα',hβ'] at hconst
    field_simp [hx,hN] at hconst ⊢
    linear_combination hconst
  rw [hP,hα',hβ',hγ',neg_smul]
  simp only [sub_eq_add_neg]
  rfl

private theorem unitary_projection_square_obstructions {x : ℤ} {d : ℕ} (hx₄ : 4 ∣ x)
    (v : ℂ) (hv : v = (16*(x:ℂ)^2+4*x-2)/6) :
    ((d:ℂ)^2-1 ≠ v-1) ∧ (3*((d:ℂ)^2-1) ≠ v-1+4*x) := by
  obtain ⟨t,rfl⟩ := hx₄
  constructor <;> intro h
  · have hz : 3*(d:ℤ)^2 = 8*(4*t)^2+2*(4*t)-1 := by
      exact_mod_cast (show 3*(d:ℂ)^2 = 8*(4*(t:ℂ))^2+2*(4*(t:ℂ))-1 by
        push_cast at hv
        linear_combination 3*h+3*hv)
    have hz := congrArg (fun z : ℤ => (z:ZMod 8)) hz
    push_cast at hz
    have h8 : (8 : ZMod 8) = 0 := by decide
    have hbad : ∀ a : ZMod 8, 3*a^2 ≠ -1 := by decide
    apply hbad (d:ZMod 8)
    simpa only [mul_assoc, show (2:ZMod 8)*4 = 0 by decide, zero_mul, h8, zero_add, zero_sub] using
      (show 3*(d:ZMod 8)^2 = 8*(4*(t:ZMod 8))^2+(2*4)*(t:ZMod 8)-1 by
        simpa only [mul_assoc] using hz)
  · have hz : 9*(d:ℤ)^2 = 8*(4*t)^2+14*(4*t)+5 := by
      exact_mod_cast (show 9*(d:ℂ)^2 = 8*(4*(t:ℂ))^2+14*(4*(t:ℂ))+5 by
        push_cast at hv h
        linear_combination 3*h+3*hv)
    have hz := congrArg (fun z : ℤ => (z:ZMod 8)) hz
    push_cast at hz
    have h8 : (8 : ZMod 8) = 0 := by decide
    have hbad : ∀ a : ZMod 8, 9*a^2 ≠ 5 := by decide
    apply hbad (d:ZMod 8)
    have h14 : (14:ZMod 8)*(4*(t:ZMod 8)) = 0 := by
      rw [←mul_assoc,show (14:ZMod 8)*4=0 by decide,zero_mul]
    simpa only [h14,h8,zero_mul,zero_add] using hz

/-- The complete unitary line projection of trace `d²-1`. -/
theorem unitaryLine_projection_moment_two_formula {F : Type} [Field F] {r ε : ℕ}
    (h : UnitaryFieldData 2 1 F) (hr : 2 ≤ r) [DecidableEq (UnitaryLines h r ε)]
    [Fintype (UnitaryLines h r ε)]
    (P : Matrix (UnitaryLines h r ε) (UnitaryLines h r ε) ℂ)
    (hP : ∀ (g : hypSU h r ε) L M, P (g • L) (g • M) = P L M)
    (hPP : P*P=P) (hPJ : P*rankThreeAllOnes (UnitaryLines h r ε)=0)
    {d : ℕ} (hd : 2 ≤ d) (htr : P.trace=(d:ℂ)^2-1)
    (L M : UnitaryLines h r ε) (hLM : ¬ LineOrth h L M) :
    let x := unitaryLineParameter r ε
    let k := 1+4*(x^2+x-2)/6
    P = (2/3:ℂ) • 1 - (2/(3*x)) • unitaryLineIncidence h r ε +
      ((2/(3*x))*(k-x)/(Fintype.card (UnitaryLines h r ε):ℂ)) •
        rankThreeAllOnes (UnitaryLines h r ε) := by
  let X := UnitaryLines h r ε
  let x := unitaryLineParameter r ε
  let c := (x^2+x-2)/6
  let k := 1+4*(x^2+x-2)/6
  let A := unitaryLineIncidence h r ε
  let _ : Nonempty X := ⟨L⟩
  have hv : (Fintype.card X : ℂ) = (16*x^2+4*x-2)/6 := by
    rw [←Nat.card_eq_fintype_card]
    exact unitaryLines_card_eq h hr
  have hsub : (Fintype.card X : ℂ)-k = 2*x^2 := by rw [hv]; dsimp only [k]; ring
  obtain ⟨α,β,γ,hcoef⟩ := unitaryLine_invariant_coefficients h hr P hP
  have hne : L ≠ M := fun he => hLM (he ▸ lineOrth_self h L)
  have hnonorth : ∃ u v : X, u ≠ v ∧ A u v = 0 :=
    ⟨L,M,hne,by simp [A,unitaryLineIncidence,hLM]⟩
  have hp (m : ℕ) (hm : 1 ≤ m) : 0 < (2:ℤ)^m - (-1)^m := by
    have h₂ : (2:ℤ) ≤ 2^m := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hm
    have hs : ((-1:ℤ)^m)^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
    nlinarith
  have horth : ∃ u v : X, u ≠ v ∧ A u v = 1 := by
    have hc := card_orth_hypLines h hr L
    norm_num at hc
    have hprod := mul_pos (hp (2*r+ε-2) (by omega)) (hp (2*r+ε-2-1) (by omega))
    have hcard : (0:ℤ) < (Nat.card {v : UnitaryLines h r ε // v ≠ L ∧ LineOrth h L v}:ℤ) := by linarith
    have hpos : 0 < Nat.card {v : UnitaryLines h r ε // v ≠ L ∧ LineOrth h L v} := by exact_mod_cast hcard
    obtain ⟨⟨v,hv,hov⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨L,v,hv.symm,by simp [A,unitaryLineIncidence,hov]⟩
  have hAJ : A*rankThreeAllOnes X = k • rankThreeAllOnes X := unitaryLineIncidence_mul_allOnes h hr
  have hJA : rankThreeAllOnes X*A = k • rankThreeAllOnes X := unitaryLineIncidence_allOnes_mul h hr
  have hx : (((-2:ℤ)^(2*r+ε-2):ℤ):ℂ) = x := by push_cast; rfl
  have hx₄ : (4:ℤ) ∣ (-2:ℤ)^(2*r+ε-2) := by
    refine ⟨(-2)^(2*r+ε-4), ?_⟩
    rw [show 2*r+ε-2 = 2+(2*r+ε-4) by omega,pow_add]
    norm_num
  have hbad := unitary_projection_square_obstructions (d := d) hx₄ (Fintype.card X:ℂ) (by simpa only [hx] using hv)
  simp only [hx] at hbad
  have hd' : 1 < d^2 := by have := Nat.pow_le_pow_left hd 2; omega
  have ht₀ : P.trace ≠ 0 := by
    rw [htr]
    exact_mod_cast (show (d:ℤ)^2-1 ≠ 0 by exact sub_ne_zero.mpr (by exact_mod_cast hd'.ne.symm))
  have hPx := unitary_line_projection_coefficients A P x k c α β γ
    (unitaryLineIncidence_diag h) horth hnonorth hAJ hJA (unitaryLineIncidence_sq h hr)
    hsub hcoef hPP hPJ ht₀ (fun he => hbad.1 (htr.symm.trans he)) (fun he => hbad.2 (by simpa only [htr] using he)) (by simp [x,unitaryLineParameter])
  exact hPx

/-- The exact unitary line projection of trace `d²-1` and its nonorthogonal entry. -/
theorem unitaryLine_projection_nonorthogonal_entry {F : Type} [Field F] {r ε : ℕ}
    (h : UnitaryFieldData 2 1 F) (hr : 2 ≤ r) [DecidableEq (UnitaryLines h r ε)]
    [Fintype (UnitaryLines h r ε)]
    (P : Matrix (UnitaryLines h r ε) (UnitaryLines h r ε) ℂ)
    (hP : ∀ (g : hypSU h r ε) L M, P (g • L) (g • M) = P L M)
    (hPP : P*P=P) (hPJ : P*rankThreeAllOnes (UnitaryLines h r ε)=0)
    {d : ℕ} (hd : 2 ≤ d) (htr : P.trace=(d:ℂ)^2-1)
    (L M : UnitaryLines h r ε) (hLM : ¬ LineOrth h L M) :
    let x := unitaryLineParameter r ε
    let k := 1+4*(x^2+x-2)/6
    P L M = (2/(3*x))*(k-x)/(Fintype.card (UnitaryLines h r ε):ℂ) := by
  have hP' := unitaryLine_projection_moment_two_formula h hr P hP hPP hPJ hd htr L M hLM
  have hne : L ≠ M := fun he => hLM (he ▸ lineOrth_self h L)
  simpa [unitaryLineIncidence,hLM,Matrix.one_apply,hne,rankThreeAllOnes] using
    congrArg (fun Q : Matrix (UnitaryLines h r ε) (UnitaryLines h r ε) ℂ => Q L M) hP'

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
