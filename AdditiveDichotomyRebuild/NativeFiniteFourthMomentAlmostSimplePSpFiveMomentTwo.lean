import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSignedExclusion
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSignedRootsMomentTwo

/-! The signed and unsigned point spectra are disjoint for the actual
trace-zero conjugation constituent at fourth moment two. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

private theorem five_not_dvd_of_moment_two_signed_trace {a d : ℕ} (ha : a ≠ 0) :
    let q := (5 : ℂ) ^ a
    let N := (q^2-1)/4
    let D := (d : ℂ)^2-1
    (D=N ∨ 2*D=N) → ¬5 ∣ d := by
  dsimp only
  intro h hd
  have hZ : ∃ c : ℤ, (c=4 ∨ c=8) ∧ c*((d : ℤ)^2-1) = ((5 : ℤ)^a)^2-1 := by
    rcases h with h | h
    · refine ⟨4, Or.inl rfl, ?_⟩
      exact_mod_cast (show (4 : ℂ)*((d : ℂ)^2-1)=((5 : ℂ)^a)^2-1 by
        linear_combination 4*h)
    · refine ⟨8, Or.inr rfl, ?_⟩
      exact_mod_cast (show (8 : ℂ)*((d : ℂ)^2-1)=((5 : ℂ)^a)^2-1 by
        linear_combination 4*h)
  obtain ⟨c,hc,he⟩ := hZ
  have hm := congrArg (fun z : ℤ => (z : ZMod 5)) he
  push_cast at hm
  have hd0 : (d : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [hd0, show (5 : ZMod 5) = 0 by decide, zero_pow ha] at hm
  rcases hc with rfl | rfl
  · exact (by decide : (4 : ZMod 5)*(0^2-1) ≠ (0 : ZMod 5)^2-1) hm
  · exact (by decide : (8 : ZMod 5)*(0^2-1) ≠ (0 : ZMod 5)^2-1) hm

private theorem five_unsigned_signed_moment_two_incompatible {a d : ℕ} (ha : 2 ≤ a) :
    let q := (5 : ℂ)^a
    let N := (q^2-1)/4
    let D := (d : ℂ)^2-1
    (D=N ∨ 2*D=N) →
    (D=N-1 ∨ 2*D=N-1+q ∨ 2*D=N-1-q) → False := by
  dsimp only
  intro hs hu
  let q : ℚ := (5 : ℚ)^a
  let N : ℚ := (q^2-1)/4
  let D : ℚ := (d : ℚ)^2-1
  have hs' : D=N ∨ 2*D=N := by
    rcases hs with h|h
    · left
      apply Rat.cast_injective (α := ℂ)
      push_cast [D,N,q]
      exact h
    · right
      apply Rat.cast_injective (α := ℂ)
      push_cast [D,N,q]
      exact h
  have hu' : D=N-1 ∨ 2*D=N-1+q ∨ 2*D=N-1-q := by
    rcases hu with h|h|h
    · left
      apply Rat.cast_injective (α := ℂ)
      push_cast [D,N,q]
      exact h
    · right; left
      apply Rat.cast_injective (α := ℂ)
      push_cast [D,N,q]
      exact h
    · right; right
      apply Rat.cast_injective (α := ℂ)
      push_cast [D,N,q]
      exact h
  have hq : 25 ≤ q := by
    change (25 : ℚ) ≤ (5 : ℚ)^a
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) ha : (5 : ℕ)^2 ≤ 5^a)
  have hN : q+1<N := by
    change _ < (q^2-1)/4
    have hprod : 0 < (q-6)*q := mul_pos (by linarith) (by linarith)
    nlinarith only [hq,hprod]
  rcases hs' with h|h <;> rcases hu' with h'|h'|h' <;> linarith only [h,h',hq,hN]

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- An actual prime-five symplectic socle of rank at least two cannot
occur at fourth moment two, in any represented degree at least two. -/
theorem no_psp_prime_five_socle_of_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a : ℕ} (ha : 2 ≤ a) (hK : LieModel K .PSp a 5 1) :
    False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have : IsIrreducible W.toRepresentation := traceZero_irreducible ρ hd hm
  let T : Module.End ℂ (Mat ι) := LinearMap.id - formTraceScalar
  have hTV (M : Mat ι) : T M = (traceFree M).val := by
    change M - formTraceScalar M = M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1
    rw [formTraceScalar_apply, div_eq_inv_mul]
  have hT (g : G) (M : Mat ι) :
      conjugationRepresentation (matrixUnitHom ρ) g (T M) =
        T (conjugationRepresentation (matrixUnitHom ρ) g M) := by
    rw [hTV, hTV, traceFree_conjugation]
  have hmem : ∀ {F : Type} [Field F] [Fintype F] {r : ℕ}
      (ef : ZMod 5 ≃+* F) (β : StatedSp r F →* G) (v : LongRootSpace r F),
      T (signedRoot ef ρ β v) ∈ W.toSubmodule := by
    intro F _ _ r ef β v
    rw [hTV]
    exact (traceFree _).property
  have hseed : ∀ {F : Type} [Field F] [Fintype F] [CharP F 5] {r : ℕ}
      (ef : ZMod 5 ≃+* F) (β : StatedSp r F →* G) (v : LongRootSpace r F),
      β (spTransvection v 1) ∉ Subgroup.center G → T (signedRoot ef ρ β v) ≠ 0 := by
    intro F _ _ _ r ef β v hcen h
    rw [hTV] at h
    exact signedRoot_not_scalar ef ρ hρ β v hcen _ (sub_eq_zero.mp h)
  have hs := psp_five_signed_trace_cases_of_component ρ W T hT hmem hseed A e ha hK
  have hx : (finrank ℂ W.toSubmodule : ℂ) = (Fintype.card ι : ℂ)^2-1 := by
    change (finrank ℂ (TraceZero ι) : ℂ) = _
    rw [finrank_traceZero, Nat.cast_sub (by have := Nat.pow_le_pow_left hd 2; omega)]
    norm_num
  dsimp only at hs
  rw [hx] at hs
  have hnd := five_not_dvd_of_moment_two_signed_trace (by omega : a ≠ 0) hs
  have hu := psp_odd_prime_moment_two_point_trace_cases ρ hρ hd hm A e ha (by decide) (by decide) (by omega) hK hnd
  apply five_unsigned_signed_moment_two_incompatible ha hs
  dsimp only at hu
  simpa only [Nat.cast_ofNat, show (5 : ℂ)-1=4 by norm_num] using hu

/-- The prime-five moment-two exclusion in symplectic ranks at least three. -/
theorem no_psp_five_socle_of_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a : ℕ} (ha : 3 ≤ a) (hK : LieModel K .PSp a 5 1) :
    False :=
  no_psp_prime_five_socle_of_moment_two ρ hρ hd hm A e (by omega) hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
