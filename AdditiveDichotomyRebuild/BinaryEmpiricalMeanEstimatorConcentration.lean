import AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimatorComplex
import AdditiveDichotomyRebuild.MixtureConcentration

/-! Arithmetic rounding of an iid empirical mean, connected to the actual
finite-machine output. Independence is supplied by the existing concrete
finite product probability law; the dyadic rounding allowance is derived
from the implemented division algorithm. -/
noncomputable section

namespace AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimator

open scoped BigOperators
open MeasureTheory ProbabilityTheory ComputationalBitModel
open BinaryAlgebraicComplexApproximation

set_option backward.isDefEq.respectTransparency false

def commonPrecisionValue (M : ℕ) (z : ℤ × ℤ) : ℂ :=
  ⟨(z.1 : ℝ) / 2 ^ M, (z.2 : ℝ) / 2 ^ M⟩

def roundedEmpiricalMean {Ω : Type*} (r i : Ω → ℤ) (M N : ℕ) (xs : Fin N → Ω) : ℂ :=
  complexValue (complexMeanApproximation (List.ofFn (fun j => r (xs j)))
    (List.ofFn (fun j => i (xs j))) M N)

theorem complexMean_eq_empiricalMean {Ω : Type*} (r i : Ω → ℤ)
    (M N : ℕ) (xs : Fin N → Ω) :
    complexMean (List.ofFn (fun j => r (xs j))) (List.ofFn (fun j => i (xs j))) M N =
      MixtureConcentration.empiricalMean (fun z => commonPrecisionValue M (r z, i z)) N xs := by
  have hre : (∑ j : Fin N, commonPrecisionValue M (r (xs j), i (xs j))).re =
      ∑ j : Fin N, (r (xs j) : ℝ) / 2 ^ M := by
    exact map_sum Complex.reAddGroupHom _ _
  have him : (∑ j : Fin N, commonPrecisionValue M (r (xs j), i (xs j))).im =
      ∑ j : Fin N, (i (xs j) : ℝ) / 2 ^ M := by
    exact map_sum Complex.imAddGroupHom _ _
  apply Complex.ext <;>
    simp only [complexMean, MixtureConcentration.empiricalMean, List.sum_ofFn,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, hre, him, Int.cast_sum] <;>
    rw [← Finset.sum_div] <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem roundedEmpiricalMean_error {Ω : Type*} (r i : Ω → ℤ)
    (M N : ℕ) (hN : 0 < N) (xs : Fin N → Ω) :
    ‖roundedEmpiricalMean r i M N xs -
      MixtureConcentration.empiricalMean (fun z => commonPrecisionValue M (r z, i z)) N xs‖ ≤
      2 * (2 : ℝ) ^ (-(M : ℤ)) := by
  rw [← complexMean_eq_empiricalMean]
  exact complexMeanApproximation_error _ _ M N hN

/-- Hoeffding concentration for the value actually printed after division.
The threshold includes the two-coordinate dyadic rounding allowance. -/
theorem roundedEmpiricalMean_tail {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (r i : Ω → ℤ) (M N : ℕ)
    (hf : ∀ z, ‖commonPrecisionValue M (r z, i z)‖ ≤ 1)
    (hN : 0 < N) (η : ℝ) (hη : 0 ≤ η) :
    (MixtureConcentration.iidLaw p N).real
      {xs | η + 2 * (2 : ℝ) ^ (-(M : ℤ)) <
        ‖roundedEmpiricalMean r i M N xs -
          ∫ z, commonPrecisionValue M (r z, i z) ∂p.toMeasure‖} ≤
      4 * Real.exp (-(N : ℝ) * η ^ 2 / 8) := by
  have hsub :
      {xs | η + 2 * (2 : ℝ) ^ (-(M : ℤ)) <
        ‖roundedEmpiricalMean r i M N xs -
          ∫ z, commonPrecisionValue M (r z, i z) ∂p.toMeasure‖} ⊆
      {xs | η < ‖MixtureConcentration.empiricalMean
        (fun z => commonPrecisionValue M (r z, i z)) N xs -
          ∫ z, commonPrecisionValue M (r z, i z) ∂p.toMeasure‖} := by
    intro xs hx
    have he := roundedEmpiricalMean_error r i M N hN xs
    have ht := norm_sub_le_norm_sub_add_norm_sub
      (roundedEmpiricalMean r i M N xs)
      (MixtureConcentration.empiricalMean (fun z => commonPrecisionValue M (r z, i z)) N xs)
      (∫ z, commonPrecisionValue M (r z, i z) ∂p.toMeasure)
    change η < _
    change η + _ < _ at hx
    linarith
  exact (measureReal_mono hsub).trans
    (MixtureConcentration.empiricalMean_complex_tail p
      (fun z => commonPrecisionValue M (r z, i z)) hf N hN η hη)

/-- Decoding the real machine on a finite bank gives the rounded mean to
which the preceding concentration bound applies. -/
theorem complexOutput_sampleBank {Ω : Type*} (r i : Ω → ℤ)
    (clock : Binary) (N : ℕ) (xs : Fin N → Ω) :
    ∃ d : DyadicComplex,
      complexCodec.decode
        (complexOutput (sampleRequest clock (List.ofFn (fun j => (r (xs j), i (xs j)))))) = some d ∧
      complexValue d = roundedEmpiricalMean r i clock.length N xs := by
  let samples := List.ofFn (fun j => (r (xs j), i (xs j)))
  refine ⟨complexMeanApproximation (samples.map Prod.fst) (samples.map Prod.snd)
    clock.length samples.length, ?_, ?_⟩
  · rw [complexOutput_on_samples]
    exact complexCodec.decode_put _
  · simp only [samples, List.map_ofFn, Function.comp_def, List.length_ofFn,
      roundedEmpiricalMean]

end AdditiveDichotomyRebuild.BinaryEmpiricalMeanEstimator
