import AdditiveDichotomyRebuild.BulkCoherentMassBounds
import AdditiveDichotomyRebuild.CoherentLocalizationOriginal

/-!
# Coherent localization and cofinal failure witnesses

The contradiction in `analytic:bulk` uses finite-dimensional orthogonal
witnesses only along the widths where the conclusion fails. The final
submodule result assumes that the original commutant is the symmetric
polynomial kernel and that compressed-ray orthogonality transfers to
coherent tensors.
-/
namespace AdditiveDichotomyRebuild.BulkLocalizationContradiction

open MeasureTheory Filter Metric Set
open scoped Topology
open CoherentExcitationDecay PolynomialAnnihilationBridge
open ArbitraryVacuumExcitationDecay CoherentSphereResolution CoherentFiniteZeroCaps
open BulkCoherentMassBounds CoherentLocalizationOriginal
noncomputable section

/-- Negating eventual absence selects witnesses only along a strictly
increasing bad-width sequence. No inhabitant at an omitted width is used. -/
theorem eventually_no_witness_of_no_cofinal_sequence
    {X : ℕ → Type*} (P : ∀ n, X n → Prop)
    (hno : ∀ (w : ℕ → ℕ), Tendsto w atTop atTop →
      ∀ (x : ∀ k, X (w k)), (∀ k, P (w k) (x k)) → False) :
    ∀ᶠ n in atTop, ¬ ∃ x : X n, P n x := by
  classical
  by_contra hn
  obtain ⟨w, hmono, hw⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have hex : ∀ k, ∃ x : X (w k), P (w k) x := fun k => not_not.mp (hw k)
  choose x hx using hex
  exact hno w hmono.tendsto_atTop x hx

/-- Proper inclusion of finite-dimensional complex submodules produces an
actual unit vector in the larger submodule orthogonal to the smaller one. -/
theorem exists_unit_orthogonal_of_ne
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S K : Submodule ℂ E) (hSK : S ≤ K) (hne : S ≠ K) :
    ∃ x : E, x ∈ K ∧ x ∈ Sᗮ ∧ ‖x‖ = 1 := by
  have hI : Sᗮ ⊓ K ≠ ⊥ := by
    intro h
    have hs := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hSK
    rw [h, sup_bot_eq] at hs
    exact hne hs
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let c : ℂ := (‖x‖ : ℂ)⁻¹
  refine ⟨c • x, K.smul_mem c hx.2, Sᗮ.smul_mem c hx.1, ?_⟩
  simp [c, norm_smul, norm_ne_zero_iff.mpr hx0]

/-- Literal failure-of-eventual-equality extraction. The tensors are
chosen only at strictly increasing failure widths, not at missing widths. -/
theorem exists_cofinal_unit_orthogonal_of_not_eventually_eq
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℂ (E n)] [∀ n, FiniteDimensional ℂ (E n)]
    (S K : ∀ n, Submodule ℂ (E n)) (hSK : ∀ n, S n ≤ K n)
    (hfail : ¬ ∀ᶠ n in atTop, S n = K n) :
    ∃ w : ℕ → ℕ, StrictMono w ∧ ∃ x : ∀ k, E (w k),
      ∀ k, S (w k) ≠ K (w k) ∧ x k ∈ K (w k) ∧ x k ∈ (S (w k))ᗮ ∧ ‖x k‖ = 1 := by
  classical
  obtain ⟨w, hmono, hw⟩ := extraction_of_frequently_atTop (not_eventually.mp hfail)
  have hex := fun k => exists_unit_orthogonal_of_ne (S (w k)) (K (w k)) (hSK (w k)) (hw k)
  choose x hx using hex
  exact ⟨w, hmono, x, fun k => ⟨hw k, hx k⟩⟩

/-- The cofinal failure argument for a varying finite-dimensional space.
Both the orthogonal unit witnesses and their bad widths are derived. -/
theorem eventually_submodule_eq_of_no_cofinal_unit_orthogonal
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℂ (E n)] [∀ n, FiniteDimensional ℂ (E n)]
    (S K : ∀ n, Submodule ℂ (E n)) (hSK : ∀ n, S n ≤ K n)
    (hno : ∀ (w : ℕ → ℕ), Tendsto w atTop atTop →
      ∀ (x : ∀ k, E (w k)),
        (∀ k, x k ∈ K (w k) ∧ x k ∈ (S (w k))ᗮ ∧ ‖x k‖ = 1) → False) :
    ∀ᶠ n in atTop, S n = K n := by
  have ht := eventually_no_witness_of_no_cofinal_sequence
    (fun n (x : E n) => x ∈ K n ∧ x ∈ (S n)ᗮ ∧ ‖x‖ = 1) hno
  filter_upwards [ht] with n hn
  by_contra hne
  exact hn (exists_unit_orthogonal_of_ne (S n) (K n) (hSK n) hne)

variable {α ν ι : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype ν] [DecidableEq ν] [Fintype ι]

/-- Actual mass tends simultaneously to zero and one, a contradiction.
The pointwise bound is explicit; all measure normalization, polynomial
energy decay, regular-zero cap decay and dimension asymptotics are proved. -/
theorem no_cofinal_sequence_of_dimension_bound
    (a₀ : α) (deg : ν → ℕ) (F : ν → MvPolynomial α ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (deg j))
    (z₀ : ι → EuclideanSpace ℂ α) (hz₀ : ∀ i, ‖z₀ i‖ = 1)
    (hzero : ∀ i j, MvPolynomial.eval (z₀ i).ofLp (F j) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z₀ i))
    (Y : Set (ComplexSphere α))
    (hcover : ∀ z : ComplexSphere α,
      (∀ j, MvPolynomial.eval z.val.ofLp (F j) = 0) →
        z ∈ Y ∨ ∃ i, z ∈ phaseRay (z₀ i))
    (N : Set (ComplexSphere α)) (hN : IsOpen N) (hYN : Y ⊆ N)
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (x : ∀ k, symmetricSector (α := α) (w k))
    (hunit : ∀ k, ‖(x k).val‖ = 1)
    (hker : ∀ k j, polynomialOperator (F j) (sectorEmbedding (w k) (x k)) = 0)
    (horth : ∀ᶠ k in atTop, ∀ i, inner ℂ (coherentTensor (w k) (z₀ i)) (x k).val = 0)
    (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (hcb : c < b) (d : ℕ → ℝ)
    (hd : ∀ᶠ k in atTop, b ^ (w k) ≤ d k)
    (hbound : ∀ᶠ k in atTop, ∀ z ∈ N,
      ‖inner ℂ (coherentTensor (w k) z.val) (x k).val‖ ^ 2 ≤ (1 / d k) * c ^ (w k)) :
    False := by
  have h1 := coherent_localization a₀ deg F hF z₀ hz₀ hzero hjac Y hcover
    w hw x hunit hker horth N hN hYN
  have h0 := coherentMass_tendsto_zero_of_dimension_bound w hw (fun k => (x k).val)
    N hN.measurableSet b c hb hc hcb d hd hbound
  have he : (0 : ℝ) = 1 := tendsto_nhds_unique h0 h1
  norm_num at he

/-- Eventual equality of explicitly supplied symmetric tensor submodules.
This is an honest conditional application interface, not an identification
of an original group commutant. In particular hKker and hSorth must be
proved from the original polynomial equations and compressed span. -/
theorem eventually_submodule_eq_of_localization
    (a₀ : α) (deg : ν → ℕ) (F : ν → MvPolynomial α ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (deg j))
    (z₀ : ι → EuclideanSpace ℂ α) (hz₀ : ∀ i, ‖z₀ i‖ = 1)
    (hzero : ∀ i j, MvPolynomial.eval (z₀ i).ofLp (F j) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z₀ i))
    (Y : Set (ComplexSphere α))
    (hcover : ∀ z : ComplexSphere α,
      (∀ j, MvPolynomial.eval z.val.ofLp (F j) = 0) →
        z ∈ Y ∨ ∃ i, z ∈ phaseRay (z₀ i))
    (N : Set (ComplexSphere α)) (hN : IsOpen N) (hYN : Y ⊆ N)
    (S K : ∀ n, Submodule ℂ (TensorHilbert n α)) (hSK : ∀ n, S n ≤ K n)
    (hKsym : ∀ n, K n ≤ symmetricSector (α := α) n)
    (hKker : ∀ n (x : symmetricSector (α := α) n), x.val ∈ K n →
      ∀ j, polynomialOperator (F j) (sectorEmbedding n x) = 0)
    (hSorth : ∀ n (x : TensorHilbert n α), x ∈ K n → x ∈ (S n)ᗮ →
      ∀ i, inner ℂ (coherentTensor n (z₀ i)) x = 0)
    (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (hcb : c < b) (d : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, b ^ n ≤ d n)
    (hbound : ∀ᶠ n in atTop, ∀ x : TensorHilbert n α, x ∈ K n → ‖x‖ = 1 →
      ∀ z ∈ N, ‖inner ℂ (coherentTensor n z.val) x‖ ^ 2 ≤ (1 / d n) * c ^ n) :
    ∀ᶠ n in atTop, S n = K n := by
  apply eventually_submodule_eq_of_no_cofinal_unit_orthogonal S K hSK
  intro w hw x hx
  let y : ∀ k, symmetricSector (α := α) (w k) := fun k => ⟨x k, hKsym (w k) (hx k).1⟩
  apply no_cofinal_sequence_of_dimension_bound a₀ deg F hF z₀ hz₀ hzero hjac Y hcover
    N hN hYN w hw y (fun k => (hx k).2.2)
    (fun k => hKker (w k) (y k) (hx k).1)
    (Eventually.of_forall (fun k => hSorth (w k) (x k) (hx k).1 (hx k).2.1))
    b c hb hc hcb (fun k => d (w k)) (hw.eventually hd)
  filter_upwards [hw.eventually hbound] with k hk
  exact hk (x k) (hx k).1 (hx k).2.2

/-- With no residual zero locus, eventual equality follows from original
localization alone: no bulk dimension or pointwise overlap hypothesis. -/
theorem eventually_submodule_eq_when_all_zeros_regular
    (a₀ : α) (deg : ν → ℕ) (F : ν → MvPolynomial α ℂ)
    (hF : ∀ j, (F j).IsHomogeneous (deg j))
    (z₀ : ι → EuclideanSpace ℂ α) (hz₀ : ∀ i, ‖z₀ i‖ = 1)
    (hzero : ∀ i j, MvPolynomial.eval (z₀ i).ofLp (F j) = 0)
    (hjac : ∀ i, ProjectiveJacobianInjective F (z₀ i))
    (hcover : ∀ z : ComplexSphere α,
      (∀ j, MvPolynomial.eval z.val.ofLp (F j) = 0) → ∃ i, z ∈ phaseRay (z₀ i))
    (S K : ∀ n, Submodule ℂ (TensorHilbert n α)) (hSK : ∀ n, S n ≤ K n)
    (hKsym : ∀ n, K n ≤ symmetricSector (α := α) n)
    (hKker : ∀ n (x : symmetricSector (α := α) n), x.val ∈ K n →
      ∀ j, polynomialOperator (F j) (sectorEmbedding n x) = 0)
    (hSorth : ∀ n (x : TensorHilbert n α), x ∈ K n → x ∈ (S n)ᗮ →
      ∀ i, inner ℂ (coherentTensor n (z₀ i)) x = 0) :
    ∀ᶠ n in atTop, S n = K n := by
  apply eventually_submodule_eq_of_no_cofinal_unit_orthogonal S K hSK
  intro w hw x hx
  let y : ∀ k, symmetricSector (α := α) (w k) := fun k => ⟨x k, hKsym (w k) (hx k).1⟩
  exact no_sequence_when_all_zeros_regular a₀ deg F hF z₀ hz₀ hzero hjac hcover
    w hw y (fun k => (hx k).2.2)
    (fun k => hKker (w k) (y k) (hx k).1)
    (Eventually.of_forall (fun k => hSorth (w k) (x k) (hx k).1 (hx k).2.1))

end
end AdditiveDichotomyRebuild.BulkLocalizationContradiction
