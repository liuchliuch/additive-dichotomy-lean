import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryLineIncidence
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryLineTrace
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryLineArithmetic

/-! Idempotent traces on isotropic lines for the actual unitary action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.ClassicalGroups.UnitaryFlag CFSG.LinearGroups
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open Module
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] {r ε : ℕ} (h : UnitaryFieldData 2 1 K)

private theorem unitary_pow_sub_sign_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < (2:ℤ)^n - (-1)^n := by
  have htwo : (2:ℤ) ≤ 2^n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hn
  have hs : ((-1:ℤ)^n)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  nlinarith

theorem unitaryLines_nonempty (hr : 2 ≤ r) : Nonempty (UnitaryLines h r ε) := by
  have hc := card_hypLines (r := r) (ε := ε) h (by omega)
  norm_num at hc
  have hpos := mul_pos (unitary_pow_sub_sign_pos (2*r+ε) (by omega))
    (unitary_pow_sub_sign_pos (2*r+ε-1) (by omega))
  have hcard : 0 < (Nat.card (UnitaryLines h r ε) : ℤ) := by linarith
  exact (Nat.card_pos_iff.mp (by exact_mod_cast hcard)).1

private theorem exists_unitaryLine_orth (hr : 2 ≤ r) (L : UnitaryLines h r ε) :
    ∃ M : UnitaryLines h r ε, M ≠ L ∧ LineOrth h L M := by
  have hc := card_orth_hypLines h hr L
  norm_num at hc
  have hpos := mul_pos (unitary_pow_sub_sign_pos (2*r+ε-2) (by omega))
    (unitary_pow_sub_sign_pos (2*r+ε-2-1) (by omega))
  have hcard : (0 : ℤ) < (Nat.card {M : UnitaryLines h r ε // M ≠ L ∧ LineOrth h L M} : ℤ) := by
    linarith
  have hp : 0 < Nat.card {M : UnitaryLines h r ε // M ≠ L ∧ LineOrth h L M} := by exact_mod_cast hcard
  obtain ⟨M⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨M.val,M.property⟩

private theorem exists_unitaryLine_not_orth (hr : 2 ≤ r) (L : UnitaryLines h r ε) :
    ∃ M : UnitaryLines h r ε, ¬ LineOrth h L M := by
  let _ : Finite K := h.finite
  have hc := card_not_orth_hypLines h hr L
  have hn : Nat.card {M : UnitaryLines h r ε // ¬ LineOrth h L M} ≠ 0 := by
    rw [hc]
    positivity
  obtain ⟨M⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hn) |>.1
  exact ⟨M.val,M.property⟩

private theorem exists_unitaryLine_pairs (hr : 2 ≤ r) :
    ∃ L O N : UnitaryLines h r ε, L ≠ O ∧ L ≠ N ∧
      LineOrth h L O ∧ ¬ LineOrth h L N := by
  obtain ⟨L⟩ := unitaryLines_nonempty (ε := ε) h hr
  obtain ⟨O,hOL,ho⟩ := exists_unitaryLine_orth h hr L
  obtain ⟨N,hn⟩ := exists_unitaryLine_not_orth h hr L
  exact ⟨L,O,N,Ne.symm hOL,fun he => hn (he ▸ lineOrth_self h L),ho,hn⟩

variable [DecidableEq (UnitaryLines h r ε)]

/-- A matrix invariant under the literal unitary line action has its three
entries determined by equality, orthogonality, and nonorthogonality. -/
theorem unitaryLine_invariant_coefficients (hr : 2 ≤ r)
    (P : Matrix (UnitaryLines h r ε) (UnitaryLines h r ε) ℂ)
    (hP : ∀ (g : hypSU h r ε) L M, P (g • L) (g • M) = P L M) :
    ∃ α β γ : ℂ, P = α • 1 + β • unitaryLineIncidence h r ε +
      γ • rankThreeAllOnes (UnitaryLines h r ε) := by
  obtain ⟨L₀,O₀,N₀,hO,hN,ho,hn⟩ := exists_unitaryLine_pairs h hr
  refine ⟨P L₀ L₀-P L₀ O₀, P L₀ O₀-P L₀ N₀, P L₀ N₀, ?_⟩
  ext L M
  by_cases he : L = M
  · subst M
    obtain ⟨T,hT⟩ := exists_unitaryLine_not_orth h hr L
    have hLT : L ≠ T := fun he => hT (he ▸ lineOrth_self h L)
    obtain ⟨g,hg,-⟩ := (hyp_pair_orbits h hN hLT).2 (iff_of_false hn hT)
    have hs := hP g L₀ L₀
    rw [hg] at hs
    rw [hs]
    simp [ rankThreeAllOnes]
  by_cases hom : LineOrth h L M
  · obtain ⟨g,hg,hg'⟩ := (hyp_pair_orbits h hO he).2 (iff_of_true ho hom)
    have hs := hP g L₀ O₀
    rw [hg,hg'] at hs
    rw [hs]
    simp [ he, unitaryLineIncidence, hom, rankThreeAllOnes]
  · obtain ⟨g,hg,hg'⟩ := (hyp_pair_orbits h hN he).2 (iff_of_false hn hom)
    have hs := hP g L₀ N₀
    rw [hg,hg'] at hs
    rw [hs]
    simp [ he, unitaryLineIncidence, hom, rankThreeAllOnes]

variable [Fintype (UnitaryLines h r ε)]

/-- The exact three integer trace equations for a nontrivial projection
on the actual unitary line model, annihilating the constant functions. -/
theorem unitaryLine_projection_trace_coefficients (hr : 2 ≤ r)
    (P : Matrix (UnitaryLines h r ε) (UnitaryLines h r ε) ℂ)
    (hP : ∀ (g : hypSU h r ε) L M, P (g • L) (g • M) = P L M)
    (hPP : P*P = P) (hconst : P*rankThreeAllOnes (UnitaryLines h r ε) = 0)
    (ht0 : P.trace ≠ 0) :
    let X := UnitaryLines h r ε
    let x := unitaryLineParameter r ε
    let N := (Fintype.card X : ℂ)
    let k := 1+4*(x^2+x-2)/6
    ∃ α β γ : ℂ, P=α•1+β•unitaryLineIncidence h r ε+γ•rankThreeAllOnes X ∧
      α+β*k+γ*N=0 ∧
      ((P.trace=N-1 ∧ α=1 ∧ β=0) ∨
       (3*P.trace=N-1+4*x ∧ α=1/3 ∧ 3*β*x=2) ∨
       (3*P.trace=2*(N-1)-4*x ∧ α=2/3 ∧ 3*β*x= -2)) := by
  let X := UnitaryLines h r ε
  let x := unitaryLineParameter r ε
  let c := (x^2+x-2)/6
  let k := 1+4*c
  let A := unitaryLineIncidence h r ε
  obtain ⟨L,O,N,hO,hN,ho,hn⟩ := exists_unitaryLine_pairs h hr
  let _ : Nonempty X := ⟨L⟩
  obtain ⟨α,β,γ,hcoeff⟩ := unitaryLine_invariant_coefficients h hr P hP
  have hv : (Fintype.card X : ℂ) = (16*x^2+4*x-2)/6 := by
    dsimp only [X,x]
    rw [← Nat.card_eq_fintype_card]
    exact unitaryLines_card_eq h hr
  have hsub : (Fintype.card X : ℂ)-k = 2*x^2 := by
    rw [hv]
    dsimp only [k,c]
    ring
  have horth : ∃ L M : X, L ≠ M ∧ A L M = 1 :=
    ⟨L,O,hO,by simp [A,unitaryLineIncidence,ho]⟩
  have hnonorth : ∃ L M : X, L ≠ M ∧ A L M = 0 :=
    ⟨L,N,hN,by simp [A,unitaryLineIncidence,hn]⟩
  have hk' : k = 1+4*(x^2+x-2)/6 := by dsimp only [k,c]; ring
  have hAJ : A*rankThreeAllOnes X = k • rankThreeAllOnes X := by
    rw [hk']
    exact unitaryLineIncidence_mul_allOnes h hr
  have hJA : rankThreeAllOnes X*A = k • rankThreeAllOnes X := by
    rw [hk']
    exact unitaryLineIncidence_allOnes_mul h hr
  refine ⟨α,β,γ,hcoeff,?_⟩
  rw [←hk']
  exact unitary_line_projection_trace_coefficient_cases A P x k c α β γ
    (unitaryLineIncidence_diag h) horth hnonorth hAJ hJA
    (unitaryLineIncidence_sq h hr) hsub hcoeff hPP hconst ht0

/-- The exact integer dimensions of the nontrivial point projections. -/
theorem unitaryLine_projection_trace_eqs (hr : 2 ≤ r)
    (P : Matrix (UnitaryLines h r ε) (UnitaryLines h r ε) ℂ)
    (hP : ∀ (g : hypSU h r ε) L M, P (g • L) (g • M) = P L M)
    (hPP : P*P = P) (hconst : P*rankThreeAllOnes (UnitaryLines h r ε) = 0)
    {t : ℕ} (ht : P.trace = (t:ℂ)) (ht0 : t ≠ 0) :
    let x := (-2:ℤ)^(2*r+ε-2)
    3*(t:ℤ) = 8*x^2+2*x-4 ∨
      9*(t:ℤ) = 8*x^2+14*x-4 ∨
      9*(t:ℤ) = 16*x^2-8*x-8 := by
  obtain ⟨α,β,γ,_,_,hcases⟩ := unitaryLine_projection_trace_coefficients h hr P hP hPP hconst
    (fun he => ht0 (by simpa [ht] using he))
  have hv : (Fintype.card (UnitaryLines h r ε):ℂ)=
      (16*(unitaryLineParameter r ε)^2+4*unitaryLineParameter r ε-2)/6 := by
    rw [←Nat.card_eq_fintype_card]
    exact unitaryLines_card_eq h hr
  have he : P.trace=(Fintype.card (UnitaryLines h r ε):ℂ)-1 ∨
      3*P.trace=(Fintype.card (UnitaryLines h r ε):ℂ)-1+4*unitaryLineParameter r ε ∨
      3*P.trace=2*((Fintype.card (UnitaryLines h r ε):ℂ)-1)-4*unitaryLineParameter r ε := by
    rcases hcases with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  rw [ht] at he
  have hx : (((-2:ℤ)^(2*r+ε-2):ℤ):ℂ)=unitaryLineParameter r ε := by push_cast; rfl
  rw [←hx] at hv he
  exact unitary_line_spectral_trace_eqs hv he

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
