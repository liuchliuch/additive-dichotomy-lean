import AdditiveDichotomyRebuild.NativeIsotypicUnitaryEvaluation

namespace AdditiveDichotomyRebuild.NativeIsotypicUnitaryEvaluation
noncomputable section
open Representation Matrix NormalizedMultiplicityEvaluation
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance euclideanInner (ι : Type*) [Fintype ι] :
    InnerProductSpace ℂ (EuclideanSpace ℂ ι) := PiLp.innerProductSpace (fun _ : ι => ℂ)

variable {P n v : Type*} [Group P]
  [Fintype n] [Fintype v] [DecidableEq n] [DecidableEq v]
  (σ : P →* Matrix.unitaryGroup n ℂ) (τ : P →* Matrix.unitaryGroup v ℂ)

/-- The literal normalized trace inner product on the actual Hom space. -/
def normalizedHomInner (f g : Hom σ τ) : ℂ :=
  Matrix.trace ((homMatrix f).conjTranspose * homMatrix g) / (Fintype.card v : ℂ)

theorem normalizedHomInner_eq_inner (f g : Hom σ τ) :
    normalizedHomInner σ τ f g = inner ℂ f g / (Fintype.card v : ℂ) := by
  rw [normalizedHomInner, inner_eq_trace]

theorem normalizedHomInner_self_pos [Nonempty v] (f : Hom σ τ) :
    0 < (normalizedHomInner σ τ f f).re ↔ f ≠ 0 := by
  rw [normalizedHomInner_eq_inner]
  have hdim : (0 : ℝ) < Fintype.card v := Nat.cast_pos.mpr Fintype.card_pos
  have h : (inner ℂ f f / (Fintype.card v : ℂ)).re =
      (inner ℂ f f).re / (Fintype.card v : ℝ) := by
    simpa only [Complex.ofReal_natCast] using
      Complex.div_ofReal_re (inner ℂ f f) (Fintype.card v : ℝ)
  rw [h, div_pos_iff_of_pos_right hdim]
  exact re_inner_self_pos (𝕜 := ℂ)

/-- A positive definite inner-product core. It is kept bundled, so it does
not replace the pre-existing Hilbert--Schmidt norm instance. -/
@[instance_reducible] def normalizedHomInnerCore [Nonempty v] : InnerProductSpace.Core ℂ (Hom σ τ) where
  inner := normalizedHomInner σ τ
  conj_inner_symm f g := by
    simp only [normalizedHomInner_eq_inner, map_div₀, map_natCast, inner_conj_symm]
  re_inner_nonneg f := by
    by_cases hf : f = 0
    · simp [hf, normalizedHomInner_eq_inner]
    · exact ((normalizedHomInner_self_pos σ τ f).mpr hf).le
  add_left f g h := by simp only [normalizedHomInner_eq_inner, inner_add_left, add_div]
  smul_left f g c := by
    simp only [normalizedHomInner_eq_inner, inner_smul_left]
    ring
  definite f hf := by
    by_contra hne
    have hp := (normalizedHomInner_self_pos σ τ f).mpr hne
    simp [hf] at hp

theorem normalizedIntertwiner_inner [Nonempty v]
    [IsIrreducible (MultiplicityBellForms.representation τ)]
    (i j : MultiplicityIndex σ τ) :
    normalizedHomInner σ τ (normalizedIntertwiner σ τ i)
      (normalizedIntertwiner σ τ j) = if i = j then 1 else 0 := by
  rw [normalizedHomInner, normalizedIntertwiner_gram, Matrix.trace_smul, Matrix.trace_one]
  have hd : (Fintype.card v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hij : i = j <;> simp [smul_eq_mul, hd, hij]

end
end AdditiveDichotomyRebuild.NativeIsotypicUnitaryEvaluation
