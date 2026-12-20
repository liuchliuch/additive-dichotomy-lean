import AdditiveDichotomyRebuild.NativeFullCommutantNoRays
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Topology.Instances.Matrix

/-! Distinct regular projective zeros contribute independent powers to the
full replica commutant once the width is sufficiently large. -/
namespace AdditiveDichotomyRebuild.NativeFullCommutantDimension

open GateSemantics ProjectiveTower HomogeneousRayReflection ReplicaTensorEquations
open CoherentExcitationDecay ResidualNativeBulkAssembly FiniteSingularTensorCover SingularTensorCover
open NativePolynomialJacobianBridge NativeFullCommutantNoRays
open NativeTwoReplicaBulkExclusion SymmetricCommutantContractions Filter
open scoped Topology Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem coherentTensor_inner {α : Type*} [Fintype α]
    (n : ℕ) (x y : EuclideanSpace ℂ α) :
    inner ℂ (coherentTensor n x) (coherentTensor n y) = inner ℂ x y ^ n := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro w _
  change (∏ i : Fin n, y (w i)) * star (∏ i : Fin n, x (w i)) =
    ∏ i : Fin n, y (w i) * star (x (w i))
  rw [star_prod, ← Finset.prod_mul_distrib]

theorem eventually_coherentTensor_linearIndependent {α ι : Type*} [Fintype α] [Fintype ι]
    (z : ι → EuclideanSpace ℂ α) (hz : ∀ i, ‖z i‖ = 1)
    (hd : ∀ i j, i ≠ j → ∀ c : ℂ, c ≠ 0 → z j ≠ c • z i) :
    ∀ᶠ n : ℕ in atTop, LinearIndependent ℂ (fun i => coherentTensor n (z i)) := by
  classical
  let A (n : ℕ) : Matrix ι ι ℂ := Matrix.gram ℂ (fun i => coherentTensor n (z i))
  have hA : Tendsto A atTop (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun n => inner ℂ (coherentTensor n (z i)) (coherentTensor n (z j)))
      atTop (𝓝 ((1 : Matrix ι ι ℂ) i j))
    simp only [coherentTensor_inner]
    by_cases hij : i = j
    · subst j
      simp [inner_self_eq_norm_sq_to_K, hz]
    · rw [Matrix.one_apply_ne hij]
      apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      have hle : ‖inner ℂ (z i) (z j)‖ ≤ 1 := by
        simpa [hz] using norm_inner_le_norm (𝕜 := ℂ) (z i) (z j)
      apply lt_of_le_of_ne hle
      intro he
      have hne (k : ι) : z k ≠ 0 := by
        intro h0
        simpa [h0] using hz k
      obtain ⟨c,hc,hr⟩ := (norm_inner_eq_norm_iff (hne i) (hne j)).mp (by simpa [hz] using he)
      exact hd i j hij c hc hr
  have hdet : Tendsto (fun n => (A n).det) atTop (𝓝 1) := by
    have hc : Continuous (fun x : Matrix ι ι ℂ => x.det) := continuous_id.matrix_det
    have hlim := (hc.tendsto (1 : Matrix ι ι ℂ)).comp hA
    rw [Matrix.det_one] at hlim
    exact hlim
  filter_upwards [hdet (IsOpen.mem_nhds isOpen_compl_singleton (one_ne_zero : (1 : ℂ) ≠ 0))]
    with n hn
  exact Matrix.linearIndependent_of_det_gram_ne_zero hn

theorem full_second_commutant_finrank_eq_regularRays (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (h : homogeneousRaySet G = ∅) :
    ∀ᶠ n in atTop,
      Module.finrank ℂ (nativeCompressedCommutant G n 1) = Nat.card (RegularRay G) := by
  let : Fintype (RegularRay G) := (residual_regularNativeRays_finite hf hp hm).fintype
  have hne (i j : RegularRay G) (hij : i ≠ j) (c : ℂ) (hc : c ≠ 0) :
      normalizedRegularVector j ≠ c • normalizedRegularVector i := by
    intro hvec
    apply hij
    apply Subtype.ext
    rw [← normalizedRegularMatrix_ray i, ← normalizedRegularMatrix_ray j, hvec, map_smul,
      matrixRay_smul hc]
  filter_upwards [full_second_commutant_eq G hf hp hm h,
    eventually_coherentTensor_linearIndependent normalizedRegularVector
      normalizedRegularVector_norm hne] with n hn hi
  let E : TensorHilbert n (Bits 2 × Bits 2) ≃ₗ[ℂ] SiteMatrix n 2 :=
    (WithLp.linearEquiv 2 ℂ _).trans (coefficientMatrixEquiv n 2)
  have hi' := hi.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  rw [hn, nativeCompressedRaySpan, Nat.card_eq_fintype_card]
  have hgen : (fun i : RegularRay G => replicated 2 (1 : QubitMatrix n) *
      homogeneous (BulkTensorGeometry.legMatrix (Equiv.refl _) (normalizedRegularVector i)) n *
      replicated 2 (1 : QubitMatrix n)) =
      E.toLinearMap ∘ fun i => coherentTensor n (normalizedRegularVector i) := by
    funext i
    rw [ReplicaTensorEquations.replicated_one, one_mul, mul_one]
    rfl
  rw [hgen]
  exact finrank_span_eq_card hi'

end
end AdditiveDichotomyRebuild.NativeFullCommutantDimension
