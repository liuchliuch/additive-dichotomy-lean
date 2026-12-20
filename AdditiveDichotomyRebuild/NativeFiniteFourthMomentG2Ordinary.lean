import AdditiveDichotomyRebuild.NativeFiniteFourthMomentG2RootOrbit
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentG2SignedRoot

/-! Large odd defining-characteristic (G_2) is excluded by comparing
the trace-free original moment-two constituent with a signed root orbit. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg.Adjoint CFSG.LieType.Steinberg.RankTwo
open NativeResidualAlmostSimple NativeResidualMultiTensorCoordinatesLiftProduct
open NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives
open Module Matrix Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The actual fourth moment two excludes all (G_2(p^f)) socles
in odd defining characteristic (pge5), at their original degrees. -/
theorem no_g2_good_odd_of_general_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hp₅ : 5 ≤ p) (hK : LieModel A.simpleSubgroup .G2 0 p f) : False := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hp := hK.admissible.1
  have hf := hK.admissible.2.1
  have hq₅ : 5 ≤ p^f := hp₅.trans (Nat.le_self_pow (by omega) p)
  obtain ⟨K,_,_,hKcard,e,B,hB⟩ := g2_actual_lift_model A hq₅ hK
  letI : CharP K p :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic hp hf hKcard
  have h₂ : (2:K) ≠ 0 := by
    intro he
    have hD := (CharP.cast_eq_zero_iff K p 2).mp (by exact_mod_cast he)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < (2:ℕ)) (by omega : 2 < p)) hD
  let β := (socleLift A).subtype.comp B.toMonoidHom
  let u := matrixUnitHom ρ
  let σ := (MultiplicityBellForms.representation ρ).comp β
  have hσ : Function.Injective σ := by
    intro x y he
    apply B.injective
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective he
  have hn : σ (g2Root 7 (1:K)) ≠ 1 := by
    intro he
    have hx := hσ (he.trans σ.map_one.symm)
    rw [← g2Root_zero 7] at hx
    exact one_ne_zero (g2Root_injective (by decide) hx)
  let W := traceZeroSubrepresentation u
  letI : IsIrreducible W.toRepresentation := traceZero_irreducible ρ hd hm
  let M (t : K) : Mat ι := (ρ (β (g2Root 7 t))).val+(ρ (β (g2Root 7 (-t)))).val
  let a (t : K) : W.toSubmodule := traceFree (M t)
  have haNeg (t : K) : a (-t)=a t := by
    simp [a,M,add_comm]
  have ha : a 1 ≠ 0 := by
    intro he
    have hM : M 1 = (Matrix.trace (M 1)/(Fintype.card ι:ℂ)) • 1 :=
      sub_eq_zero.mp (congrArg Subtype.val he)
    apply g2SignedRoot_nonscalar hp hp₅ σ hn (Matrix.trace (M 1)/(Fintype.card ι:ℂ))
    have hσ_apply (x : adjointGroup .G2 K) :
        σ x = Matrix.toLin' (ρ (β x)).val := rfl
    have h := congrArg Matrix.toLin' hM
    simpa only [hσ_apply, M, map_add, map_smul, Matrix.toLin'_one, Module.End.one_eq_id]
      using h
  have hConj (g : G) {s t : K}
      (he : ∀ u : K, (u=s ∨ u= -s) →
        g*β (g2Root 7 u)*g⁻¹ = β (g2Root 7 (if u=s then t else -t)))
      (hs : -s ≠ s) :
      W.toRepresentation g (a s) = a t := by
    have hStep (x y : K) (hxy : g*β (g2Root 7 x)*g⁻¹ = β (g2Root 7 y)) :
        conjugationRepresentation u g (ρ (β (g2Root 7 x))).val = (ρ (β (g2Root 7 y))).val := by
      change (u g : Mat ι) * (u (β (g2Root 7 x)) : Mat ι) * (↑(u g)⁻¹ : Mat ι) =
        (u (β (g2Root 7 y)) : Mat ι)
      rw [← Units.val_mul,← Units.val_mul,← map_inv,← map_mul,← map_mul,hxy]
    have h1 := he s (Or.inl rfl)
    rw [if_pos rfl] at h1
    have h2 := he (-s) (Or.inr rfl)
    rw [if_neg hs] at h2
    apply Subtype.ext
    change conjugationRepresentation u g (traceFree (M s)).val = (traceFree (M t)).val
    rw [traceFree_conjugation,show conjugationRepresentation u g (M s)=M t by
      simp only [M,map_add,hStep s t h1,hStep (-s) (-t) h2]]
  have hm1 : (-1:K) ≠ 1 := by
    intro he
    exact h₂ (by linear_combination -he)
  let P := g2HighestParabolic K
  let J := g2SignGroup K
  have hInner (g : G) : ∃ x : adjointGroup .G2 K,
      W.toRepresentation g (a 1) = W.toRepresentation (β x) (a 1) := by
    obtain ⟨x,hx⟩ := g2_root_actual_conjugates_of_field_fixed A hp hp₅ hf hKcard e B hB g
    have hSame : W.toRepresentation g (a 1) = W.toRepresentation (β x) (a 1) := by
      have hStep (t : K) (ht : t=1 ∨ t= -1) :
         conjugationRepresentation u g (ρ (β (g2Root 7 t))).val =
           conjugationRepresentation u (β x) (ρ (β (g2Root 7 t))).val := by
        change (u g : Mat ι)*(u (β (g2Root 7 t)) : Mat ι)*(↑(u g)⁻¹ : Mat ι) =
          (u (β x) : Mat ι)*(u (β (g2Root 7 t)) : Mat ι)*(↑(u (β x))⁻¹ : Mat ι)
        have hFix (τ : K ≃+* K) : τ t=t := by rcases ht with rfl | rfl <;> simp
        have hGroup : g * β (g2Root 7 t) * g⁻¹ = β (x * g2Root 7 t * x⁻¹) :=
          hx t hFix
        simpa only [← Units.val_mul, ← map_inv, ← map_mul, ← map_inv β, ← map_mul β] using
          congrArg (fun y : G => (u y : Mat ι)) hGroup
      have hMatrix : conjugationRepresentation u g (M 1) =
          conjugationRepresentation u (β x) (M 1) := by
        simp only [M, map_add, hStep 1 (Or.inl rfl), hStep (-1) (Or.inr rfl)]
      apply Subtype.ext
      change conjugationRepresentation (matrixUnitHom ρ) g (traceFree (M 1)).val =
        conjugationRepresentation (matrixUnitHom ρ) (β x) (traceFree (M 1)).val
      rw [traceFree_conjugation ρ g (M 1), traceFree_conjugation ρ (β x) (M 1)]
      exact congrArg (fun T : Mat ι => (traceFree T).val) hMatrix
    exact ⟨x,hSame⟩
  have hPar (r : P) : ∃ s : Kˣ, W.toRepresentation (β r.val) (a 1) = a (s:K) := by
    obtain ⟨s,hs⟩ := g2HighestParabolic_moves_root r
    refine ⟨s,hConj (β r.val) ?_ hm1⟩
    intro t ht
    rw [← map_inv,← map_mul,← map_mul,hs]
    rcases ht with rfl | rfl
    · rw [if_pos rfl,mul_one]
    · rw [if_neg hm1,mul_neg,mul_one]
  have hFix (s t : Kˣ) (ht : t∈J) : a (↑(s*t):K) = a (s:K) := by
    rcases ht with rfl | rfl
    · simp
    · simpa only [mul_neg,mul_one,Units.val_neg] using haNeg (s:K)
  have hCap := g2_component_root_orbit_bound W.toRepresentation β J a ha hInner hPar hFix
  have hDim : finrank ℂ W.toSubmodule = Fintype.card ι ^ 2-1 := finrank_traceZero
  rw [show Nat.card J = 2 from g2SignGroup_card h₂,hDim] at hCap
  let q₀ := Nat.card K
  have hLow := degree_lower_actual_g2 ρ hρ A (by omega) hq₅ hK
  rw [← hKcard] at hLow hq₅
  have hP : q₀^4*(q₀-1)^2 ≤ Fintype.card ι ^ 2 := by
    have h := Nat.pow_le_pow_left hLow 2
    rw [mul_pow,← pow_mul] at h
    exact h
  have hq : 5 ≤ q₀ := hq₅
  have hq_pos : 0 < q₀ := by omega
  have hq_sub_pos : 0 < q₀ - 1 := by omega
  have hQ4Nat : 1 ≤ q₀^4 := Nat.one_le_pow 4 q₀ hq_pos
  have hQ4 : 1 ≤ (q₀:ℤ)^4 := by exact_mod_cast hQ4Nat
  have hQ5 : (5:ℤ) ≤ q₀ := by exact_mod_cast hq
  have hHigh : (q₀:ℤ)^2-4*q₀+2 ≥ 7 := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ (q₀:ℤ)-5 by omega) (show (0:ℤ) ≤ (q₀:ℤ)+1 by omega)]
  have hPos := mul_le_mul hQ4 hHigh (by decide : (0:ℤ) ≤ 7)
    (show 0 ≤ (q₀:ℤ)^4 by positivity)
  have hQ : q₀^6 ≤ 2*(q₀^4*(q₀-1)^2)-2 := by
    have h₁ : 1 ≤ q₀ := by omega
    have hpos : 1 ≤ q₀^4 * (q₀ - 1)^2 :=
      Nat.mul_pos (pow_pos hq_pos 4) (pow_pos hq_sub_pos 2)
    have h₂ : 2 ≤ 2*(q₀^4*(q₀-1)^2) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 hpos
    zify [h₁,h₂]
    nlinarith
  have hContra := hQ.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hP) 2)
  change 2*(Fintype.card ι^2-1) ≤ q₀^6-1 at hCap
  have hzero : 0 < q₀^6 := pow_pos hq_pos 6
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
