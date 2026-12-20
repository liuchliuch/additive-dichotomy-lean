import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenLargeExclusion

/-! Full ordinary characteristic-two symplectic exclusion at
sufficiently large arbitrary complex degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open Module Representation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private theorem four_field_point_square_contradiction {a d N : ℕ} (ha : 3 ≤ a)
    (hN : 3*N=(4^a)^2-1) (hD : d^2=N+1 ∨ d^2=2*N+1) : False := by
  have hN0 : 1 ≤ ((4:ℕ)^a)^2 :=
    Nat.succ_le_of_lt (pow_pos (pow_pos (by decide : 0 < (4 : ℕ)) a) 2)
  have h := congrArg (fun n : ℕ => (n:ZMod 8)) hN
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hN0,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one] at h
  have h4 : (4:ZMod 8)^a=0 :=
    pow_eq_zero_of_le (by omega : 2≤a) (by decide : (4:ZMod 8)^2=0)
  rw [h4,zero_pow (by decide : 2≠0)] at h
  have h5 : (N:ZMod 8)=5 := (by decide : ∀ n : ZMod 8, 3*n=0-1 → n=5) _ h
  rcases hD with hd|hd
  · have hz := congrArg (fun n : ℕ => (n:ZMod 8)) hd
    push_cast at hz
    rw [h5] at hz
    exact (by decide : ∀ d : ZMod 8, d^2 ≠ 5+1) _ hz
  · have hz := congrArg (fun n : ℕ => (n:ZMod 8)) hd
    push_cast at hz
    rw [h5] at hz
    exact (by decide : ∀ d : ZMod 8, d^2 ≠ 2*5+1) _ hz

private theorem eight_field_point_square_contradiction {a d N : ℕ} (ha : 3 ≤ a)
    (hN : 7*N=(8^a)^2-1) (hD : d^2=3*N+1) : False := by
  have hN0 : 1 ≤ ((8:ℕ)^a)^2 :=
    Nat.succ_le_of_lt (pow_pos (pow_pos (by decide : 0 < (8 : ℕ)) a) 2)
  have h := congrArg (fun n : ℕ => (n:ZMod 16)) hN
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hN0,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one] at h
  have h8 : (8:ZMod 16)^a=0 :=
    pow_eq_zero_of_le (by omega : 2≤a) (by decide : (8:ZMod 16)^2=0)
  rw [h8,zero_pow (by decide : 2≠0)] at h
  have h9 : (N:ZMod 16)=9 := (by decide : ∀ n : ZMod 16, 7*n=0-1 → n=9) _ h
  have hz := congrArg (fun n : ℕ => (n:ZMod 16)) hD
  push_cast at hz
  rw [h9] at hz
  exact (by decide : ∀ d : ZMod 16, d^2 ≠ 3*9+1) _ hz

private theorem no_small_extension_psp_higher_ordinary
    {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a f : ℕ} (ha : 3 ≤ a) (hf : f=2 ∨ f=3)
    (hK : LieModel A.simpleSubgroup .PSp a 2 f) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have : W.toRepresentation.IsIrreducible := traceZero_irreducible ρ hd hm
  obtain ⟨N,hNpos,hN,hLo,hHi,hTwo⟩ :=
    even_psp_weighted_component_bounds ρ hρ W (by
      intro F _ _ _ r β η hη v hv
      exact even_root_weight_trace_eq_zero η hη ρ β hv)
      A (MulEquiv.refl _) (a := a) (f := f)
      (by omega : 2 ≤ a) (by omega : 2 ≤ f) hK
  have hDim : finrank ℂ W.toSubmodule = Fintype.card ι^2-1 := finrank_traceZero
  have hOut := (symplectic_model_outer_two_part_bound A.simpleSubgroup a 2 f
    (hK.statedClassicalModel_of_ne_zero (by omega))).2.2.2.2 ha
  have hDen : Nat.gcd 2 ((2:ℕ)^f-1)=1 := by rcases hf with rfl|rfl <;> decide
  rw [hDen,mul_one] at hOut
  have hInd := (index_dvd_card_outer A).trans hOut
  rcases hf with rfl|rfl
  · have h := hTwo hInd
    rw [hDim] at h
    have h₂ : 4≤Fintype.card ι^2 := Nat.pow_le_pow_left hd 2
    apply four_field_point_square_contradiction ha (N:=N) (d:=Fintype.card ι)
    · simpa only [show (2:ℕ)^2=4 by decide,show 4-1=3 by decide] using hN
    · omega
  · have hle : A.simpleSubgroup.index≤3 := Nat.le_of_dvd (by decide) hInd
    have hup := hHi.trans (Nat.mul_le_mul_right N hle)
    have hlo : 3*N≤finrank ℂ W.toSubmodule := by
      simpa only [show ((2:ℕ)^3-2)/2=3 by decide] using hLo
    have h := le_antisymm hup hlo
    rw [hDim] at h
    have h₂ : 4≤Fintype.card ι^2 := Nat.pow_le_pow_left hd 2
    apply eight_field_point_square_contradiction ha (N:=N) (d:=Fintype.card ι)
    · simpa only [show (2:ℕ)^3=8 by decide,show 8-1=7 by decide] using hN
    · omega

/-- No actual symplectic socle in characteristic two occurs at
ordinary moment two and complex degree at least 2^14. -/
theorem no_psp_characteristic_two_socle_of_moment_two_large
    {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^14 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a f : ℕ} (hK : LieModel A.simpleSubgroup .PSp a 2 f) : False := by
  have ha := hK.admissible.2.2.1
  have hf := hK.admissible.2.1
  by_cases h₁ : f=1
  · subst f
    exact no_psp_binary_socle_of_moment_two_large ρ hρ hd hm A hK
  by_cases h₀ : a=2 ∨ 4≤f
  · exact no_psp_even_extension_socle_of_moment_two_large ρ hρ hd hm A (by omega) h₀ hK
  · exact no_small_extension_psp_higher_ordinary ρ hρ (by omega) hm A (by omega) (by omega) hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
