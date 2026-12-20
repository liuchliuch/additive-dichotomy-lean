import AdditiveDichotomyRebuild.MultiplicityDeficitBounds
import AdditiveDichotomyRebuild.FiniteCharacterConjugation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Exponential multiplicities in the physical bulk

Assume an invariant splitting of the physical tensor powers into an
exceptional space and its complement, with the stated subleading bound
on the exceptional dimension. Splitting the intertwiner space separates
the discarded multiplicities from the full character estimate.

The finite-order character bound gives a uniform exponential lower bound
on the remaining multiplicity for every simple type whose central
character is compatible with the width. The type may vary with the width.
-/

namespace AdditiveDichotomyRebuild.BulkMultiplicityOccurrence

open Representation Filter GateSemantics
open FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open MultiplicityDeficitBounds
open scoped Topology MonoidAlgebra

noncomputable section

/-- A polynomial times any exponential below log 2 is negligible against 2^n. -/
theorem exponential_polynomial_littleO (D κ : ℝ) (d : ℕ) (hκ : κ < Real.log 2) :
    (fun n : ℕ => D * (Real.exp (κ * n) * (n : ℝ) ^ d)) =o[atTop]
      (fun n : ℕ => (2 : ℝ) ^ n) := by
  have h := (isLittleO_exp_mul_rpow_of_lt (d : ℝ) hκ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : ∀ n : ℕ, Real.exp (Real.log 2 * n) = (2 : ℝ) ^ n := by
    intro n
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h' := (h.const_mul_left D).congr_right (fun n => he n)
  simpa only [Function.comp_apply, Real.rpow_natCast] using h'

/-- A strict exponential character remainder can be absorbed uniformly in n. -/
theorem character_remainder_littleO (C ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) :
    (fun n : ℕ => C * ρ ^ n) =o[atTop] (fun n : ℕ => (2 : ℝ) ^ n) := by
  apply Asymptotics.isLittleO_of_tendsto (fun n h => False.elim ((pow_pos (by norm_num : (0 : ℝ) < 2) n).ne' h))
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ ρ / 2 by positivity) (show ρ / 2 < 1 by linarith)).const_mul C
  simpa only [div_pow, ← mul_div_assoc, mul_zero] using h

/-- A quantitative version of the exact Hom deficit, ready for the source's
character estimate. All dimensions are actual intertwiner-space dimensions. -/
theorem bulk_lower_bound_of_error
    {L V H : Type*} [Group L] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]
    (τ : Representation ℂ L V) [IsIrreducible τ] (σ : Representation ℂ L H)
    (P Q : Subrepresentation σ) (h : IsCompl P.toSubmodule Q.toSubmodule)
    {a E w : ℝ} (herr : |(Module.finrank ℂ (IntertwiningMap τ σ) : ℝ) - a| ≤ E)
    (hw : (Module.finrank ℂ P.toSubmodule : ℝ) ≤ w) :
    a - E - w ≤ (Module.finrank ℂ (IntertwiningMap τ Q.toRepresentation) : ℝ) := by
  have hf := (abs_le.mp herr).1
  have hd := multiplicity_deficit_le_real τ σ P Q h
  linarith

variable {L : Subgroup U2} [Fintype L]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The literal tensor power scales by the nth power of its scalar. -/
theorem tensorPower_smul (z : ℂ) (A : UnaryMatrix) (n : ℕ) :
    tensorPower (z • A) n = z ^ n • tensorPower A n := by
  ext y x
  simp [tensorPower, Finset.prod_mul_distrib]

omit [Fintype L] in
/-- The physical action has exactly the source's central scalar character. -/
theorem physicalRepresentation_allowedAt (n : ℕ) :
    AllowedAt (physicalRepresentation L n) n := by
  intro a ha
  change Matrix.toLin' (tensorPower (matrix a.val) n) = _
  rw [scalar_matrix ha, tensorPower_smul, tensorPower_one]
  simp

omit [Fintype L] [FiniteDimensional ℂ V] in
/-- Scalar central-character compatibility descends along an actual injective
intertwiner, independently of irreducibility or occurrence conventions. -/
theorem allowedAt_of_injective_intertwiner
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (τ : Representation ℂ L V) (σ : Representation ℂ L H) {n : ℕ}
    (hσ : AllowedAt σ n) (f : IntertwiningMap τ σ) (hf : Function.Injective f) :
    AllowedAt τ n := by
  intro a ha
  apply LinearMap.ext
  intro v
  apply hf
  calc
    f (τ a v) = σ a (f v) := congrArg (fun F : V →ₗ[ℂ] H => F v) (f.isIntertwining' a)
    _ = scalarCoefficient a ^ n • f v := by rw [hσ a ha]; rfl
    _ = f ((scalarCoefficient a ^ n • LinearMap.id) v) := (map_smul f _ _).symm

omit [Fintype L] in
/-- Every actual invariant subspace inherits the allowed central character. -/
theorem allowedAt_subrepresentation
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (σ : Representation ℂ L H) {n : ℕ} (hσ : AllowedAt σ n)
    (Q : Subrepresentation σ) : AllowedAt Q.toRepresentation n := by
  intro a ha
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change σ a v.1 = scalarCoefficient a ^ n • v.1
  rw [hσ a ha]
  rfl

omit [Fintype L] in
/-- In particular the genuine physical bulk is allowed at its own width. -/
theorem physical_subrepresentation_allowedAt (n : ℕ)
    (Q : Subrepresentation (physicalRepresentation L n)) :
    AllowedAt Q.toRepresentation n :=
  allowedAt_subrepresentation (physicalRepresentation L n) (physicalRepresentation_allowedAt n) Q

omit [Fintype L] in
/-- Actual simple types chosen inside a physical bulk have the correct allowed
character at that width. Simplicity is not needed for this scalar assertion. -/
theorem physical_bulk_submodule_allowedAt (n : ℕ)
    (Q : Subrepresentation (physicalRepresentation L n))
    (T : Submodule ℂ[L] Q.toRepresentation.asModule) :
    AllowedAt (L := L)
      (V := (Subrepresentation.ofSubmodule' (ρ := Q.toRepresentation) T).toSubmodule)
      (Subrepresentation.ofSubmodule' (ρ := Q.toRepresentation) T).toRepresentation n :=
  allowedAt_subrepresentation Q.toRepresentation (physical_subrepresentation_allowedAt n Q)
    (Subrepresentation.ofSubmodule' (ρ := Q.toRepresentation) T)

/-- A finite-order operator has trace norm at most the actual dimension.
The proof counts the roots of its characteristic polynomial, with multiplicity. -/
theorem finite_order_trace_norm_le (f : Module.End ℂ V) {m : ℕ}
    (hm : m ≠ 0) (hf : f ^ m = 1) :
    ‖LinearMap.trace ℂ V f‖ ≤ (Module.finrank ℂ V : ℝ) := by
  classical
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits f.charpoly)]
  have hroot : ∀ z ∈ f.charpoly.roots, ‖z‖ ≤ (1 : ℝ) := by
    intro z hz
    have heig := (f.hasEigenvalue_iff_isRoot_charpoly z).mpr
      ((Polynomial.mem_roots f.charpoly_monic.ne_zero).mp hz)
    exact (Complex.norm_eq_one_of_pow_eq_one
      (FiniteCharacterConjugation.eigenvalue_pow_eq_one f hf heig) hm).le
  calc
    _ ≤ (f.charpoly.roots.map (fun z => ‖z‖)).sum := norm_multiset_sum_le _
    _ ≤ (f.charpoly.roots.map (fun z => ‖z‖)).card • (1 : ℝ) := by
      apply Multiset.sum_le_card_nsmul
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
      exact hroot w hw
    _ = (Module.finrank ℂ V : ℝ) := by
      rw [Multiset.card_map, ← (IsAlgClosed.splits f.charpoly).natDegree_eq_card_roots,
        f.charpoly_natDegree]
      simp

/-- Uniform in the representation, including every actual simple L-submodule. -/
theorem finite_character_norm_le_dimension (τ : Representation ℂ L V) (a : L) :
    ‖τ.character a‖ ≤ (Module.finrank ℂ V : ℝ) := by
  apply finite_order_trace_norm_le (τ a) (orderOf_pos a).ne'
  rw [← map_pow, pow_orderOf_eq_one, map_one]

/-- The character remainder constant is bounded by the type dimension.
This avoids a choice of finitely many irreducible representatives. -/
theorem remainderConstant_le_dimension (τ : Representation ℂ L V) :
    remainderConstant τ ≤ (Module.finrank ℂ V : ℝ) := by
  classical
  unfold remainderConstant
  have hL : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  apply (inv_mul_le_iff₀ hL).mpr
  calc
    _ ≤ ∑ a : L, ‖τ.character a‖ := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ _a : L, (Module.finrank ℂ V : ℝ) :=
      Finset.sum_le_sum (fun a _ => finite_character_norm_le_dimension τ a)
    _ = _ := by simp [mul_comm]

/-- A chosen trace gap works for every representation, with error at most
its dimension times ρ^n. All multiplicities remain the actual physical Hom spaces. -/
theorem physical_multiplicity_error_of_trace_gap (τ : Representation ℂ L V)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ a : L, a ∉ scalarKernel L → ‖Matrix.trace (matrix a.val)‖ ≤ ρ)
    (n : ℕ) (hn : AllowedAt τ n) :
    |(Module.finrank ℂ (multiplicitySpace τ n) : ℝ) -
      ((Module.finrank ℂ V : ℝ) / Nat.card (projectiveImage L)) * 2 ^ n| ≤
      (Module.finrank ℂ V : ℝ) * ρ ^ n := by
  have he : ‖(Module.finrank ℂ (multiplicitySpace τ n) : ℂ) -
      ((Module.finrank ℂ V : ℂ) / Nat.card (projectiveImage L)) * 2 ^ n‖ ≤
      remainderConstant τ * ρ ^ n := by
    rw [← FiniteCharacterConjugation.characterAverage_eq_multiplicity,
      characterAverage_eq_leading_add_remainder τ hn, add_sub_cancel_left]
    exact nonscalarRemainder_norm_le τ n hρ
  have hc : (Module.finrank ℂ (multiplicitySpace τ n) : ℂ) -
      ((Module.finrank ℂ V : ℂ) / Nat.card (projectiveImage L)) * 2 ^ n =
      (((Module.finrank ℂ (multiplicitySpace τ n) : ℝ) -
      ((Module.finrank ℂ V : ℝ) / Nat.card (projectiveImage L)) * 2 ^ n : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc, Complex.norm_real, Real.norm_eq_abs] at he
  exact he.trans (mul_le_mul_of_nonneg_right (remainderConstant_le_dimension τ)
    (pow_nonneg hρ0 n))

/-- Conversion of the established physical character asymptotic to real error. -/
theorem physical_multiplicity_real_error (τ : Representation ℂ L V) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 ∧ 0 ≤ remainderConstant τ ∧
      ∀ n : ℕ, AllowedAt τ n →
        |(Module.finrank ℂ (multiplicitySpace τ n) : ℝ) -
          ((Module.finrank ℂ V : ℝ) / Nat.card (projectiveImage L)) * 2 ^ n| ≤
          remainderConstant τ * ρ ^ n := by
  obtain ⟨ρ, h0, h2, hC, he⟩ :=
    (FiniteCharacterConjugation.source_character_multiplicity_asymptotic τ).2
  refine ⟨ρ, h0, h2, hC, ?_⟩
  intro n hn
  have he' := he n hn
  have hc : (Module.finrank ℂ (multiplicitySpace τ n) : ℂ) -
      ((Module.finrank ℂ V : ℂ) / Nat.card (projectiveImage L)) * 2 ^ n =
      (((Module.finrank ℂ (multiplicitySpace τ n) : ℝ) -
      ((Module.finrank ℂ V : ℝ) / Nat.card (projectiveImage L)) * 2 ^ n : ℝ) : ℂ) := by
    push_cast
    rfl
  rwa [hc, Complex.norm_real, Real.norm_eq_abs] at he'

/-- Every allowed simple type has an exponential bulk multiplicity after
subtracting an exponentially smaller exceptional space. No nonzero Hom is assumed. -/
theorem eventually_physical_bulk_lower_bound
    (τ : Representation ℂ L V) [IsIrreducible τ]
    (P Q : (n : ℕ) → Subrepresentation (physicalRepresentation L n))
    (hPQ : ∀ n, IsCompl (P n).toSubmodule (Q n).toSubmodule)
    (D κ : ℝ) (d : ℕ) (hκ : κ < Real.log 2)
    (hP : ∀ᶠ n : ℕ in atTop, (Module.finrank ℂ (P n).toSubmodule : ℝ) ≤
      D * (Real.exp (κ * n) * (n : ℝ) ^ d)) :
    ∀ᶠ n : ℕ in atTop, AllowedAt τ n →
      (1 / (2 * (Nat.card (projectiveImage L) : ℝ))) * 2 ^ n ≤
        (Module.finrank ℂ (IntertwiningMap τ (Q n).toRepresentation) : ℝ) := by
  classical
  have hK : (0 : ℝ) < Nat.card (projectiveImage L) := by
    exact_mod_cast Nat.card_pos (α := projectiveImage L)
  have : Nontrivial V := IsSimpleModule.nontrivial ℂ[L] τ.asModule
  have he : (1 : ℝ) ≤ Module.finrank ℂ V := by
    exact_mod_cast Module.finrank_pos (R := ℂ) (M := V)
  let a : ℝ := (Module.finrank ℂ V : ℝ) / Nat.card (projectiveImage L)
  have ha : 0 < a := div_pos (lt_of_lt_of_le (by norm_num) he) hK
  obtain ⟨ρ, hρ0, hρ2, _, herr⟩ := physical_multiplicity_real_error τ
  have hrem := (character_remainder_littleO (remainderConstant τ) ρ hρ0.le hρ2).bound
    (show 0 < a / 4 by positivity)
  have hexc := (exponential_polynomial_littleO D κ d hκ).bound
    (show 0 < a / 4 by positivity)
  filter_upwards [hP, hrem, hexc] with n hPn hrn hen
  intro hn
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hr : remainderConstant τ * ρ ^ n ≤ a / 4 * 2 ^ n := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_pos hp] using hrn)
  have hd : (Module.finrank ℂ (P n).toSubmodule : ℝ) ≤ a / 4 * 2 ^ n :=
    hPn.trans ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_pos hp] using hen))
  have hb := bulk_lower_bound_of_error τ (physicalRepresentation L n) (P n) (Q n)
    (hPQ n) (herr n hn) hd
  have hcoeff : 1 / (2 * (Nat.card (projectiveImage L) : ℝ)) ≤ a / 2 := by
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have h := div_le_div_of_nonneg_right he hK.le
    convert h using 1; field_simp
  have hc := mul_le_mul_of_nonneg_right hcoeff hp.le
  dsimp [a] at hb hr hc ⊢
  nlinarith

/-- Positive exponential dimension yields an actual nonzero multiplicity space. -/
theorem eventually_physical_bulk_occurrence
    (τ : Representation ℂ L V) [IsIrreducible τ]
    (P Q : (n : ℕ) → Subrepresentation (physicalRepresentation L n))
    (hPQ : ∀ n, IsCompl (P n).toSubmodule (Q n).toSubmodule)
    (D κ : ℝ) (d : ℕ) (hκ : κ < Real.log 2)
    (hP : ∀ᶠ n : ℕ in atTop, (Module.finrank ℂ (P n).toSubmodule : ℝ) ≤
      D * (Real.exp (κ * n) * (n : ℝ) ^ d)) :
    ∀ᶠ n : ℕ in atTop, AllowedAt τ n →
      Nontrivial (IntertwiningMap τ (Q n).toRepresentation) := by
  classical
  have hK : (0 : ℝ) < Nat.card (projectiveImage L) := by
    exact_mod_cast Nat.card_pos (α := projectiveImage L)
  filter_upwards [eventually_physical_bulk_lower_bound τ P Q hPQ D κ d hκ hP] with n hn
  intro ha
  apply Module.nontrivial_of_finrank_pos (R := ℂ)
  have hp : (0 : ℝ) < 1 / (2 * (Nat.card (projectiveImage L) : ℝ)) * 2 ^ n := by
    positivity
  exact_mod_cast hp.trans_le (hn ha)

/-- Uniform exponential bulk dimension and occurrence for an arbitrary family
of simple types, not necessarily finite. The trace gap is chosen once from L,
while the proved character bound is uniform after scaling by the type dimension. -/
theorem uniform_physical_bulk_occurrence_all_types
    {ι : Type*} {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)]
    (τ : (i : ι) → Representation ℂ L (U i)) [∀ i, IsIrreducible (τ i)]
    (P Q : (n : ℕ) → Subrepresentation (physicalRepresentation L n))
    (hPQ : ∀ n, IsCompl (P n).toSubmodule (Q n).toSubmodule)
    (D κ : ℝ) (d : ℕ) (hκ : κ < Real.log 2)
    (hP : ∀ᶠ n : ℕ in atTop, (Module.finrank ℂ (P n).toSubmodule : ℝ) ≤
      D * (Real.exp (κ * n) * (n : ℝ) ^ d)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι, AllowedAt (τ i) n →
      c * 2 ^ n ≤ (Module.finrank ℂ (IntertwiningMap (τ i) (Q n).toRepresentation) : ℝ) ∧
      Nontrivial (IntertwiningMap (τ i) (Q n).toRepresentation) := by
  classical
  let K : ℝ := Nat.card (projectiveImage L)
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast Nat.card_pos (α := projectiveImage L)
  let r : ℝ := 1 / (4 * K)
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨ρ, hρ0, hρ2, hρ⟩ := finite_lift_trace_gap L
  have hrem := (character_remainder_littleO 1 ρ hρ0.le hρ2).bound hr
  have hexc := (exponential_polynomial_littleO D κ d hκ).bound hr
  have hevent : ∀ᶠ n : ℕ in atTop, ∀ i : ι, AllowedAt (τ i) n →
      (2 * r) * 2 ^ n ≤
        (Module.finrank ℂ (IntertwiningMap (τ i) (Q n).toRepresentation) : ℝ) := by
    filter_upwards [hP, hrem, hexc] with n hPn hremn hexcn
    intro i hi
    have : Nontrivial (U i) := IsSimpleModule.nontrivial ℂ[L] (τ i).asModule
    let e : ℝ := Module.finrank ℂ (U i)
    have he : 1 ≤ e := by
      dsimp [e]
      exact_mod_cast Module.finrank_pos (R := ℂ) (M := U i)
    have he0 : 0 ≤ e := le_trans (by norm_num) he
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have hrn : ρ ^ n ≤ r * 2 ^ n := by
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hρ0.le n),
        abs_of_pos hp] using hremn
    have hdn : (Module.finrank ℂ (P n).toSubmodule : ℝ) ≤ r * 2 ^ n :=
      hPn.trans ((le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs, abs_of_pos hp] using hexcn))
    have hb := bulk_lower_bound_of_error (τ i) (physicalRepresentation L n) (P n) (Q n)
      (hPQ n) (physical_multiplicity_error_of_trace_gap (τ i) hρ0.le hρ n hi) hdn
    have hre := mul_le_mul_of_nonneg_left hrn he0
    have hmain : (e / K) * 2 ^ n = 4 * (e * (r * 2 ^ n)) := by
      dsimp [r]
      field_simp
    have heprod := mul_nonneg (sub_nonneg.mpr he) (mul_nonneg hr.le hp.le)
    change (e / K) * 2 ^ n - e * ρ ^ n - r * 2 ^ n ≤ _ at hb
    nlinarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨2 * r, by positivity, N, ?_⟩
  intro n hn i hi
  refine ⟨hN n hn i hi, ?_⟩
  apply Module.nontrivial_of_finrank_pos (R := ℂ)
  have hp : (0 : ℝ) < (2 * r) * 2 ^ n := by positivity
  exact_mod_cast hp.trans_le (hN n hn i hi)

/-- Even an infinite or n-dependent collection of allowed simple types obeys
one uniform exponential lower bound and has actual bulk occurrence. -/
theorem arbitrary_varying_allowed_type_bulk_occurrence
    {ι : Type*} {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)]
    (τ : (i : ι) → Representation ℂ L (U i)) [∀ i, IsIrreducible (τ i)]
    (P Q : (n : ℕ) → Subrepresentation (physicalRepresentation L n))
    (hPQ : ∀ n, IsCompl (P n).toSubmodule (Q n).toSubmodule)
    (D κ : ℝ) (d : ℕ) (hκ : κ < Real.log 2)
    (hP : ∀ᶠ n : ℕ in atTop, (Module.finrank ℂ (P n).toSubmodule : ℝ) ≤
      D * (Real.exp (κ * n) * (n : ℝ) ^ d)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ choice : ℕ → ι,
      (∀ n, AllowedAt (τ (choice n)) n) → ∀ n ≥ N,
        c * 2 ^ n ≤
          (Module.finrank ℂ (IntertwiningMap (τ (choice n)) (Q n).toRepresentation) : ℝ) ∧
        Nontrivial (IntertwiningMap (τ (choice n)) (Q n).toRepresentation) := by
  obtain ⟨c, hc, N, hN⟩ := uniform_physical_bulk_occurrence_all_types τ P Q hPQ D κ d hκ hP
  exact ⟨c, hc, N, fun choice hchoice n hn => hN n hn (choice n) (hchoice n)⟩

/-- A single positive coefficient and threshold work for every type in any
finite family. The spaces V_i may differ; compatibility is tested at each n. -/
theorem uniform_physical_bulk_occurrence
    {ι : Type*} [Finite ι] {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)]
    (τ : (i : ι) → Representation ℂ L (U i)) [∀ i, IsIrreducible (τ i)]
    (P Q : (n : ℕ) → Subrepresentation (physicalRepresentation L n))
    (hPQ : ∀ n, IsCompl (P n).toSubmodule (Q n).toSubmodule)
    (D κ : ℝ) (d : ℕ) (hκ : κ < Real.log 2)
    (hP : ∀ᶠ n : ℕ in atTop, (Module.finrank ℂ (P n).toSubmodule : ℝ) ≤
      D * (Real.exp (κ * n) * (n : ℝ) ^ d)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι, AllowedAt (τ i) n →
      c * 2 ^ n ≤ (Module.finrank ℂ (IntertwiningMap (τ i) (Q n).toRepresentation) : ℝ) ∧
      Nontrivial (IntertwiningMap (τ i) (Q n).toRepresentation) := by
  classical
  let c : ℝ := 1 / (2 * (Nat.card (projectiveImage L) : ℝ))
  have hK : (0 : ℝ) < Nat.card (projectiveImage L) := by
    exact_mod_cast Nat.card_pos (α := projectiveImage L)
  have hc : 0 < c := by dsimp [c]; positivity
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i : ι, AllowedAt (τ i) n →
      c * 2 ^ n ≤ (Module.finrank ℂ (IntertwiningMap (τ i) (Q n).toRepresentation) : ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    exact eventually_physical_bulk_lower_bound (τ i) P Q hPQ D κ d hκ hP
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
  refine ⟨c, hc, N, ?_⟩
  intro n hn i hi
  refine ⟨hN n hn i hi, ?_⟩
  apply Module.nontrivial_of_finrank_pos (R := ℂ)
  have hp : (0 : ℝ) < c * 2 ^ n := mul_pos hc (by positivity)
  exact_mod_cast hp.trans_le (hN n hn i hi)

/-- Allowed types may change with n. No fixed type is asserted to be allowed
at every n, and the exponential constant and threshold do not depend on the choice. -/
theorem varying_allowed_type_bulk_occurrence
    {ι : Type*} [Finite ι] {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)]
    (τ : (i : ι) → Representation ℂ L (U i)) [∀ i, IsIrreducible (τ i)]
    (P Q : (n : ℕ) → Subrepresentation (physicalRepresentation L n))
    (hPQ : ∀ n, IsCompl (P n).toSubmodule (Q n).toSubmodule)
    (D κ : ℝ) (d : ℕ) (hκ : κ < Real.log 2)
    (hP : ∀ᶠ n : ℕ in atTop, (Module.finrank ℂ (P n).toSubmodule : ℝ) ≤
      D * (Real.exp (κ * n) * (n : ℝ) ^ d)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ choice : ℕ → ι,
      (∀ n, AllowedAt (τ (choice n)) n) → ∀ n ≥ N,
        c * 2 ^ n ≤
          (Module.finrank ℂ (IntertwiningMap (τ (choice n)) (Q n).toRepresentation) : ℝ) ∧
        Nontrivial (IntertwiningMap (τ (choice n)) (Q n).toRepresentation) := by
  obtain ⟨c, hc, N, hN⟩ := uniform_physical_bulk_occurrence τ P Q hPQ D κ d hκ hP
  exact ⟨c, hc, N, fun choice hchoice n hn => hN n hn (choice n) (hchoice n)⟩

end
end AdditiveDichotomyRebuild.BulkMultiplicityOccurrence
