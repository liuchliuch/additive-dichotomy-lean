import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPrimitiveCharacters
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Fourier projectors of the actual additive root-group representation. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open AddChar MulChar
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} {ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]

/-- The actual weighted operator of a represented additive group. -/
def weightedParameter
    (η : MulChar F ℂ) (R : Multiplicative F →* (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ :=
  ∑ t : F, η t • (R (Multiplicative.ofAdd t)).val

/-- If the weighted operator is scalar, injectivity of the Gauss
multipliers forces the entire represented additive group to be scalar. -/
theorem parameter_scalar_of_weighted_scalar [Nonempty ι]
    (η : MulChar F ℂ) (hη : Function.Injective η.toUnitHom) (hη1 : η ≠ 1)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (R : Multiplicative F →* (Matrix ι ι ℂ)ˣ)
    {z : ℂ} (hz : weightedParameter η R = z • 1)
    (t : F) : ∃ c : ℂ, (R (Multiplicative.ofAdd t)).val = c • 1 := by
  classical
  let q : ℂ := Fintype.card F
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let m (t : F) := (R (Multiplicative.ofAdd t)).val
  have hm (t u : F) : m t * m u = m (t+u) := by
    change (R (Multiplicative.ofAdd t)).val * (R (Multiplicative.ofAdd u)).val =
      (R (Multiplicative.ofAdd t * Multiplicative.ofAdd u)).val
    rw [map_mul, Units.val_mul]
  have hm0 : m 0 = 1 := by
    change (R (1 : Multiplicative F)).val = _
    rw [map_one, Units.val_one]
  let E (s : F) : Matrix ι ι ℂ := q⁻¹ • ∑ u : F, ψ (-(s*u)) • m u
  have hE : ∑ s : F, E s = 1 := by
    change (∑ s : F, q⁻¹ • ∑ u : F, ψ (-(s*u)) • m u) = _
    rw [← Finset.smul_sum, Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hS (u : F) : (∑ s : F, ψ (-(s*u))) = if u=0 then q else 0 := by
      have he := (Equiv.neg F).bijective.sum_comp (fun s : F => ψ (s*u))
      change (∑ s : F, ψ ((-s)*u)) = _ at he
      rw [sum_mulShift u hψ] at he
      by_cases hu : u=0 <;> simpa only [neg_mul,hu,q,ite_true,ite_false,Nat.cast_zero] using he
    simp_rw [hS]
    rw [Finset.sum_eq_single (0 : F)]
    · rw [ite_eq_left rfl, hm0, smul_smul, inv_mul_cancel₀ hq, one_smul]
    · intro u _ hu
      simp [hu]
    · simp
  have hMove (u s : F) : m u * E s = ψ (s*u) • E s := by
    have hscale (x : F) : ψ (s*u) * ψ (-(s*(u+x))) = ψ (-(s*x)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    have he : (∑ x : F, ψ (-(s*(u+x))) • m (u+x)) = ∑ x : F, ψ (-(s*x)) • m x :=
      (Equiv.addLeft u).bijective.sum_comp (fun x : F => ψ (-(s*x)) • m x)
    change m u * (q⁻¹ • ∑ x : F, ψ (-(s*x)) • m x) = _
    rw [Matrix.mul_smul, Finset.mul_sum]
    simp_rw [Matrix.mul_smul, hm]
    calc
      _ = q⁻¹ • (ψ (s*u) • ∑ x : F, ψ (-(s*(u+x))) • m (u+x)) := by
        congr 1
        rw [Finset.smul_sum]
        simp_rw [smul_smul, hscale]
      _ = ψ (s*u) • E s := by
        rw [he]
        change q⁻¹ • (ψ (s*u) • _) = ψ (s*u) • (q⁻¹ • _)
        rw [smul_smul, smul_smul, mul_comm]
  let W := weightedParameter η R
  have hW (s : F) : W * E s = (∑ x : F, η x * ψ (s*x)) • E s := by
    change (∑ x : F, η x • m x) * E s = _
    rw [Finset.sum_mul]
    simp_rw [Matrix.smul_mul, hMove, smul_smul]
    rw [Finset.sum_smul]
  obtain ⟨s₀, hs₀⟩ : ∃ s, E s ≠ 0 := by
    by_contra! h
    simp only [h, Finset.sum_const_zero, zero_ne_one] at hE
  have hfreq (s : F) (hs : E s ≠ 0) : (∑ x : F, η x * ψ (s*x)) = z := by
    have he := hW s
    rw [show W = z • (1 : Matrix ι ι ℂ) from hz, Matrix.smul_mul, Matrix.one_mul] at he
    exact (smul_left_injective ℂ hs he).symm
  have hunique (s : F) (hs : s ≠ s₀) : E s = 0 := by
    by_contra he
    exact hs (root_parameter_fourier_injective η hη hη1 ψ hψ ((hfreq s he).trans (hfreq s₀ hs₀).symm))
  have hs₁ : E s₀ = 1 := by rwa [Finset.sum_eq_single s₀ (fun s _ hs => hunique s hs) (by simp)] at hE
  refine ⟨ψ (s₀*t), ?_⟩
  have he := hMove t s₀
  simpa only [hs₁, Matrix.mul_one] using he

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
