import AdditiveDichotomyRebuild.NativeCyclicWeilGoodWidths
import AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing

/-! Arithmetic elimination for the same two degrees appearing in the
even cyclic sectors and in the odd tetrahedral multiplicities. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open NativeFiniteLocalMomentDegreesWithPairing NativeDyadicMomentDegrees
open SparseDegreeArithmetic OddBaseSparseDimensions ExactDyadicResonance

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem not_prime_power_of_primitive_charge {m d : ℕ} (hm : 6 ≤ m) (he : Even m)
    (hd : 3*d+1=2^m) {p a : ℕ} (hp : p.Prime) (hpow : d=p^a) : False := by
  obtain ⟨k,hk⟩ := he
  have hk3 : 3 ≤ k := by omega
  let x : ℕ := 2^k
  have hx : 8 ≤ x := by
    change 2^3 ≤ 2^k
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hk3
  have hx2 : 2 ∣ x := dvd_pow_self 2 (by omega)
  have hxOdd : Odd (x-1) := by
    rw [Nat.dvd_iff_mod_eq_zero] at hx2
    exact Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime (x-1) (x+1) := by
    rw [show x+1=(x-1)+2 by omega,Nat.coprime_self_add_right,Nat.coprime_two_right]
    exact hxOdd
  have hprod : (x-1)*(x+1)=3*d := by
    have hxx : x*x=2^m := by dsimp [x]; rw [←pow_add,←hk]
    rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,hxx]
    omega
  have aux (u : ℕ) (hu : 3 < u) (hud : u ∣ 3*d) : p ∣ u := by
    by_contra hpu
    have hc : Nat.Coprime u (p^a) := (hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right a
    rw [hpow] at hud
    exact (not_le_of_gt hu) (Nat.le_of_dvd (by decide) (hc.dvd_of_dvd_mul_right hud))
  have hpLeft := aux (x-1) (by omega) (hprod ▸ dvd_mul_right (x-1) (x+1))
  have hpRight := aux (x+1) (by omega) (hprod ▸ dvd_mul_left (x+1) (x-1))
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpLeft hpRight)

theorem cyclic_degree_not_prime_power {m d : ℕ} (hm : 6 ≤ m) (he : Even m)
    (i : Bool) (hD : (d:ℝ) = cyclicDegree i m)
    (hNoTwo : ¬ ∃ a : ℕ, cyclicDegree i m=(2:ℝ)^a)
    {p a : ℕ} (hp : p.Prime) (hpow : d = p^a) : False := by
  cases i
  · have hR : 3*(d:ℝ)+1 = (2:ℝ)^m := by
      rw [hD]
      simp only [cyclicDegree,Bool.false_eq_true,if_false]
      ring
    exact not_prime_power_of_primitive_charge hm he (by exact_mod_cast hR) hp hpow
  · have hR : 3*(d:ℝ) = (2:ℝ)^m+2 := by
      rw [hD]
      simp only [cyclicDegree,if_true]
      ring
    have hNat : 3*d=2^m+2 := by exact_mod_cast hR
    have hd : 2 ∣ 3*d := by
      rw [hNat]
      exact Nat.dvd_add (dvd_pow_self 2 (by omega)) (dvd_refl 2)
    have h2 : 2 ∣ d := (Nat.prime_two.dvd_mul.mp hd).resolve_left (by decide)
    rw [hpow] at h2
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)
    subst p
    exact hNoTwo ⟨a,by
      rw [←hD]
      exact_mod_cast hpow⟩

theorem cyclic_degree_not_odd_Weil {m : ℕ} {i : Bool}
    (hGood : m ∉ cyclicDegreeExceptions ∅) {kind : NumericalRepresentationType}
    {d : ℕ} (hd : (d:ℝ)=cyclicDegree i m) :
    ¬ OddBaseWeilDegree kind d := by
  have hgood : m ∉ oddDegreeExceptions ∅ (cyclicDegree i) := by
    cases i
    · exact fun h => hGood (Or.inl h)
    · exact fun h => hGood (Or.inr h)
  intro h
  apply hgood
  apply Or.inr
  cases kind with
  | unitary =>
      obtain ⟨a,_,s,hs,he⟩ := h
      have hR : 2 * (d:ℝ) = (3:ℝ)^a + (s:ℝ) := by exact_mod_cast he
      apply Or.inl
      rcases hs with rfl | rfl
      · exact Or.inr ⟨a,by norm_num at hR ⊢; linarith⟩
      · exact Or.inl ⟨a,by norm_num at hR ⊢; linarith⟩
  | orthogonal =>
      obtain ⟨a,_,he⟩ := h
      have hR : 2 * (d:ℝ) = (5:ℝ)^a + 1 := by exact_mod_cast he
      exact Or.inr (Or.inr ⟨a,by norm_num; linarith⟩)
  | symplectic =>
      obtain ⟨a,_,he⟩ := h
      have hR : 2 * (d:ℝ) = (5:ℝ)^a - 1 := by exact_mod_cast he
      exact Or.inr (Or.inl ⟨a,by norm_num; linarith⟩)

theorem cyclic_type_of_local_degree {m d : ℕ} (hm : 6 ≤ m) (he : Even m) (i : Bool)
    (hd : (d:ℝ)=cyclicDegree i m) (hGood : m ∉ cyclicDegreeExceptions ∅)
    (hLarge : (1333:ℝ) < cyclicDegree i m)
    (hNoTwo : ¬ ∃ a : ℕ, cyclicDegree i m=(2:ℝ)^a)
    {Γ : Type} [Group Γ] (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    {kind : NumericalRepresentationType} (h : LocalDegreeWithPairing kind A) :
    (kind = if i then .orthogonal else .unitary) ∧
      ∃ s : ℤ, WeilTypeRestriction kind m s ∧ 3 * (d:ℤ) = 2^m+s := by
  rcases h with ⟨p,hp,_,a,_,hpow,_,_,_⟩ | hOdd | ⟨a,_,s,hs,hEq⟩ | hEx
  · exact (cyclic_degree_not_prime_power hm he i hd hNoTwo hp hpow).elim
  · exact (cyclic_degree_not_odd_Weil hGood hd hOdd).elim
  · have hR : 3*(d:ℝ) = (2:ℝ)^a+(s:ℝ) := by exact_mod_cast hEq
    obtain ⟨rfl,hKind⟩ := cyclic_binary_degree_forces_type i
      (by omega) he hs (by linarith)
    exact ⟨hKind,s,hs,hEq⟩
  · have hB : d ≤ 1333 := by
      cases kind <;> simp [exceptionalDegrees] at hEx <;> omega
    have hR : (d:ℝ) ≤ 1333 := by exact_mod_cast hB
    linarith

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
