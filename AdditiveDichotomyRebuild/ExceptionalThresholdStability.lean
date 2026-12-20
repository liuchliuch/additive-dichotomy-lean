import AdditiveDichotomyRebuild.CanonicalExceptionalSpace
import AdditiveDichotomyRebuild.NativePolynomialCommutantBridge
import AdditiveDichotomyRebuild.SymmetricOccupationDimension
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Tactic

/-!
# Stability of exceptional subspaces under changes of threshold

Assuming `HasIrreducibleDimensionGap`, the sum of the small isotypic
components eventually agrees for any two fixed exponential cutoffs
with rates strictly between zero and log 2. A polynomial bound on the
commutant dimension then gives a subexponential dimension bound for
this sum.

For the native width groups, unitarity and the polynomial commutant
bound follow from the action. The dimension gap remains a hypothesis.
-/

open Filter
open scoped MonoidAlgebra Topology

namespace AdditiveDichotomyRebuild.ExceptionalThresholdStability

noncomputable section

/-- Integer cutoff exactly equivalent to the source's inclusive real cutoff. -/
def threshold (κ : ℝ) (n : ℕ) : ℕ := ⌊Real.exp (κ * n)⌋₊

@[simp] theorem le_threshold_iff (d n : ℕ) (κ : ℝ) :
    d ≤ threshold κ n ↔ (d : ℝ) ≤ Real.exp (κ * n) :=
  Nat.le_floor_iff (Real.exp_pos _).le

/-- No rounding loss occurs at equality with the exponential threshold. -/
theorem threshold_cast_le (κ : ℝ) (n : ℕ) :
    (threshold κ n : ℝ) ≤ Real.exp (κ * n) :=
  Nat.floor_le (Real.exp_pos _).le

/-- Every fixed real polynomial is eventually bounded by each positive
exponential rate. No positivity of its coefficients is required. -/
theorem polynomial_eventually_le_exp (p : Polynomial ℝ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, p.eval (n : ℝ) ≤ Real.exp (a * n) := by
  let q := p.comp (Polynomial.C a⁻¹ * Polynomial.X)
  have ht : Tendsto (fun n : ℕ => a * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have heval (n : ℕ) : q.eval (a * n) = p.eval (n : ℝ) := by
    simp [q, Polynomial.eval_comp, ← mul_assoc, inv_mul_cancel₀ ha.ne']
  have hlim : Tendsto (fun n : ℕ => p.eval (n : ℝ) / Real.exp (a * n))
      atTop (𝓝 0) := by
    convert q.tendsto_div_exp_atTop.comp ht using 1
    funext n
    simp only [Function.comp_apply, heval]
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with n hn
  exact ((div_lt_one (Real.exp_pos _)).mp hn).le

/-- A rate strictly below log 2 lies eventually below every positive
multiple of 2^n. The inequality is strict, as needed to exclude the large branch. -/
theorem exp_eventually_lt_mul_two_pow (κ c : ℝ) (hκ : κ < Real.log 2) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.exp (κ * n) < c * (2 : ℝ) ^ n := by
  have ht : Tendsto (fun n : ℕ => (Real.log 2 - κ) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hκ)
  have hlim : Tendsto (fun n : ℕ => Real.exp (-((Real.log 2 - κ) * n)))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  filter_upwards [hlim.eventually (gt_mem_nhds hc)] with n hn
  have hpow : Real.exp (Real.log 2 * n) = (2 : ℝ) ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have heq : Real.exp (κ * n) =
      Real.exp (-((Real.log 2 - κ) * n)) * (2 : ℝ) ^ n := by
    rw [← hpow, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact mul_lt_mul_of_pos_right hn (by positivity)

section OneRepresentation

variable {Γ H : Type*} [Group Γ] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- Equal cutoff decisions on actual irreducible submodules give equality
of the actual canonical sums, without choosing simple representatives. -/
theorem exceptional_eq_of_simple_cutoffs (ρ : Representation ℂ Γ H) (D E : ℕ)
    (h : ∀ S : Submodule ℂ[Γ] ρ.asModule, IsSimpleModule ℂ[Γ] S →
      (Module.finrank ℂ S ≤ D ↔ Module.finrank ℂ S ≤ E)) :
    CanonicalExceptionalSpace.exceptional ρ D =
      CanonicalExceptionalSpace.exceptional ρ E := by
  have hsmall (c : isotypicComponents ℂ[Γ] ρ.asModule) :
      IsotypicDimensionBounds.SmallComponent ℂ[Γ] ρ.asModule D c ↔
      IsotypicDimensionBounds.SmallComponent ℂ[Γ] ρ.asModule E c := by
    constructor
    · rintro ⟨S, hS, heq, hdim⟩
      exact ⟨S, hS, heq, (h S hS).mp hdim⟩
    · rintro ⟨S, hS, heq, hdim⟩
      exact ⟨S, hS, heq, (h S hS).mpr hdim⟩
  unfold CanonicalExceptionalSpace.exceptional IsotypicDimensionBounds.exceptional
  congr 1
  apply iSup_congr
  intro c
  rw [propext (hsmall c)]

end OneRepresentation

section Families

variable {Γ H : ℕ → Type*} [∀ n, Group (Γ n)] [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)] [∀ n, FiniteDimensional ℂ (H n)]

/-- The source's actual threshold-small irreducible isotypic sum at width n. -/
def exceptionalAt (ρ : ∀ n, Representation ℂ (Γ n) (H n)) (κ : ℝ) (n : ℕ) :
    Subrepresentation (ρ n) :=
  CanonicalExceptionalSpace.exceptional (ρ n) (threshold κ n)

/-- Explicit upstream spectral gap. The quantifiers range over the actual
simple group-algebra submodules of each representation, for every positive
rate below log 2. The positive constant and eventual index may depend on κ. -/
def HasIrreducibleDimensionGap (ρ : ∀ n, Representation ℂ (Γ n) (H n)) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < Real.log 2 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ S : Submodule ℂ[Γ n] (ρ n).asModule, IsSimpleModule ℂ[Γ n] S →
        (Module.finrank ℂ S : ℝ) ≤ Real.exp (κ * n) ∨
          c * (2 : ℝ) ^ n ≤ (Module.finrank ℂ S : ℝ)

omit [∀ n, FiniteDimensional ℂ (H n)] in
/-- Every smaller positive threshold gives the same canonical space
 eventually. This is a separate eventual statement for each κ, not an
 unsupported uniform index for all positive κ. -/
theorem eventually_exceptional_eq (ρ : ∀ n, Representation ℂ (Γ n) (H n))
    (hgap : HasIrreducibleDimensionGap ρ) (κ₀ κ : ℝ)
    (hκ : 0 < κ) (hκκ₀ : κ ≤ κ₀) (hκ₀ : κ₀ < Real.log 2) :
    ∀ᶠ n : ℕ in atTop, exceptionalAt ρ κ₀ n = exceptionalAt ρ κ n := by
  obtain ⟨c, hc, hdim⟩ := hgap κ hκ (hκκ₀.trans_lt hκ₀)
  filter_upwards [hdim, exp_eventually_lt_mul_two_pow κ₀ c hκ₀ hc] with n hn hlarge
  apply exceptional_eq_of_simple_cutoffs
  intro S hS
  simp only [le_threshold_iff]
  constructor
  · intro hsmall
    rcases hn S hS with h | h
    · exact h
    · exact False.elim (not_le_of_gt hlarge (h.trans hsmall))
  · intro hsmall
    exact hsmall.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hκκ₀ (Nat.cast_nonneg n)))

/-- The actual initial dimension estimate at the real exponential cutoff. -/
theorem exceptionalAt_finrank_le (ρ : ∀ n, Representation ℂ (Γ n) (H n))
    (hρ : ∀ n, CanonicalExceptionalSpace.IsUnitary (ρ n)) (κ : ℝ) (n : ℕ) :
    (Module.finrank ℂ (exceptionalAt ρ κ n).toSubmodule : ℝ) ≤
      Real.exp (κ * n) *
        (Module.finrank ℂ (FiniteMomentCommutant.commutant (ρ n)) : ℝ) := by
  have hb := CanonicalExceptionalSpace.exceptional_finrank_le (ρ n) (hρ n) (threshold κ n)
  have hb' : (Module.finrank ℂ (exceptionalAt ρ κ n).toSubmodule : ℝ) ≤
      (threshold κ n : ℝ) *
        (Module.finrank ℂ (FiniteMomentCommutant.commutant (ρ n)) : ℝ) := by
    exact_mod_cast hb
  exact hb'.trans (mul_le_mul_of_nonneg_right (threshold_cast_le κ n) (Nat.cast_nonneg _))

/-- A fully quantified upper bound; the eventual index may depend on ε. -/
def Subexponential (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ Real.exp (ε * n)

/-- The stabilized canonical exceptional space has subexponential dimension
from the irreducible gap and a polynomial bound on the actual commutant.
The polynomial and the unitary representations are genuine input data, not
postulated dimensions or an arbitrary preselected exceptional subspace. -/
theorem exceptional_subexponential_of_polynomial_commutant
    (ρ : ∀ n, Representation ℂ (Γ n) (H n))
    (hρ : ∀ n, CanonicalExceptionalSpace.IsUnitary (ρ n))
    (hgap : HasIrreducibleDimensionGap ρ) (p : Polynomial ℝ)
    (hcomm : ∀ᶠ n : ℕ in atTop,
      (Module.finrank ℂ (FiniteMomentCommutant.commutant (ρ n)) : ℝ) ≤ p.eval (n : ℝ))
    (κ₀ : ℝ) (hκ₀pos : 0 < κ₀) (hκ₀ : κ₀ < Real.log 2) :
    Subexponential (fun n => Module.finrank ℂ (exceptionalAt ρ κ₀ n).toSubmodule) := by
  intro ε hε
  let κ := min (κ₀ / 2) (ε / 2)
  have hκ : 0 < κ := lt_min (half_pos hκ₀pos) (half_pos hε)
  have hκκ₀ : κ ≤ κ₀ := (min_le_left _ _).trans (by linarith)
  have hκε : κ ≤ ε / 2 := min_le_right _ _
  have hdiff : 0 < ε - κ := by linarith
  filter_upwards [eventually_exceptional_eq ρ hgap κ₀ κ hκ hκκ₀ hκ₀,
    hcomm, polynomial_eventually_le_exp p (ε - κ) hdiff] with n heq hcn hpn
  rw [heq]
  calc
    (Module.finrank ℂ (exceptionalAt ρ κ n).toSubmodule : ℝ) ≤
        Real.exp (κ * n) *
          (Module.finrank ℂ (FiniteMomentCommutant.commutant (ρ n)) : ℝ) :=
      exceptionalAt_finrank_le ρ hρ κ n
    _ ≤ Real.exp (κ * n) * p.eval (n : ℝ) :=
      mul_le_mul_of_nonneg_left hcn (Real.exp_pos _).le
    _ ≤ Real.exp (κ * n) * Real.exp ((ε - κ) * n) :=
      mul_le_mul_of_nonneg_left hpn (Real.exp_pos _).le
    _ = Real.exp (ε * n) := by rw [← Real.exp_add]; congr 1; ring

/-- Every family of actual commuting operators with subexponential rank has
range in the fixed positive-threshold canonical space eventually. This
capture needs no spectral-gap or polynomial-commutant hypothesis. -/
theorem subexponential_commutant_range_eventually
    (ρ : ∀ n, Representation ℂ (Γ n) (H n))
    (hρ : ∀ n, CanonicalExceptionalSpace.IsUnitary (ρ n))
    (T : ∀ n, FiniteMomentCommutant.commutant (ρ n))
    (hT : Subexponential (fun n => Module.finrank ℂ (T n).1.range))
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀) :
    ∀ᶠ n : ℕ in atTop, ∀ x : H n, (T n).1 x ∈ exceptionalAt ρ κ₀ n := by
  filter_upwards [hT κ₀ hκ₀] with n hn
  exact CanonicalExceptionalSpace.small_rank_commutant_range (ρ n) (hρ n)
    (threshold κ₀ n) (T n) ((le_threshold_iff _ n κ₀).mpr hn)

/-- Equivalent literal range inclusion for the same low-rank capture. -/
theorem subexponential_commutant_range_le_eventually
    (ρ : ∀ n, Representation ℂ (Γ n) (H n))
    (hρ : ∀ n, CanonicalExceptionalSpace.IsUnitary (ρ n))
    (T : ∀ n, FiniteMomentCommutant.commutant (ρ n))
    (hT : Subexponential (fun n => Module.finrank ℂ (T n).1.range))
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀) :
    ∀ᶠ n : ℕ in atTop,
      (T n).1.range ≤ (exceptionalAt ρ κ₀ n).toSubmodule := by
  filter_upwards [subexponential_commutant_range_eventually ρ hρ T hT κ₀ hκ₀]
    with n hn
  rintro _ ⟨x, rfl⟩
  exact hn x

end Families

/-! ## The actual native width-group representation and its polynomial bound -/

open GateSemantics ProjectiveTower ReplicaTensorEquations SymmetricCommutantContractions
open NativePolynomialCommutantBridge SymmetricOccupationDimension

/-- The literal replicated matrix action of the actual ordinary width group,
now on its Euclidean Hilbert space. No finiteness of the width group is used. -/
def nativeRepresentation (G : GateLibrary) (t n : ℕ) :
    Representation ℂ (widthGroup G n) (EuclideanSpace ℂ (SiteBits n t)) where
  toFun u := Matrix.toEuclideanLin (replicated t (u.val : QubitMatrix n))
  map_one' := by
    change Matrix.toEuclideanLin (replicated t (1 : QubitMatrix n)) = 1
    rw [replicated_one]
    exact Matrix.toLpLin_one 2
  map_mul' u v := by
    change Matrix.toEuclideanLin (replicated t
      ((u.val : QubitMatrix n) * (v.val : QubitMatrix n))) = _
    rw [replicated_mul]
    exact Matrix.toLpLin_mul_same _ _ _

/-- Unitarity follows from the actual width matrices, their replicated
matrix identities, and the Euclidean matrix/adjoint correspondence. -/
theorem nativeRepresentation_isUnitary (G : GateLibrary) (t n : ℕ) :
    CanonicalExceptionalSpace.IsUnitary (nativeRepresentation G t n) := by
  intro u x y
  let A := replicated t (u.val : QubitMatrix n)
  have hu : GateSemantics.IsUnitary A :=
    replicated_isUnitary t (widthGroup_isUnitary u.property)
  have hA : A.conjTranspose.toEuclideanLin.comp A.toEuclideanLin = LinearMap.id := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
      using congrArg (fun B : SiteMatrix n t => B.toEuclideanLin) hu.1
  change inner ℂ (A.toEuclideanLin x) (A.toEuclideanLin y) = inner ℂ x y
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change inner ℂ x ((A.conjTranspose.toEuclideanLin.comp A.toEuclideanLin) y) = _
  rw [hA]
  rfl

/-- A commuting Hilbert-space operator gives its actual commuting matrix.
The map is the standard matrix-coordinate equivalence, restricted to the
actual commutant, rather than an assumed commutant-dimension identification. -/
def nativeCommutantMatrixEmbedding (G : GateLibrary) (n t : ℕ) :
    FiniteMomentCommutant.commutant (nativeRepresentation G t n) →ₗ[ℂ]
      actualWidthCommutant G n t where
  toFun T := ⟨Matrix.toEuclideanLin.symm T.val, by
    apply (commutesWithReplicatedWidthGroup_iff G n t _).mpr
    intro u hu
    apply Matrix.toEuclideanLin.injective
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearEquiv.apply_symm_apply]
    exact ((FiniteMomentCommutant.mem_commutant_iff _ _).mp T.property ⟨u, hu⟩).symm⟩
  map_add' T U := by apply Subtype.ext; exact map_add _ _ _
  map_smul' c T := by apply Subtype.ext; exact map_smul _ _ _

theorem nativeCommutantMatrixEmbedding_injective (G : GateLibrary) (n t : ℕ) :
    Function.Injective (nativeCommutantMatrixEmbedding G n t) := by
  intro T U h
  apply Subtype.ext
  exact Matrix.toEuclideanLin.symm.injective (congrArg Subtype.val h)

/-- The native commutant's actual dimension is bounded by the actual symmetric
sector dimension, via explicit injective linear maps. -/
theorem native_commutant_finrank_le_symmetricDimension (G : GateLibrary) (n t : ℕ) :
    Module.finrank ℂ (FiniteMomentCommutant.commutant (nativeRepresentation G t n)) ≤
      CoherentSphereResolution.symmetricDimension (α := Bits t × Bits t) n := by
  let f := (commutantSectorEmbedding G n t).comp (nativeCommutantMatrixEmbedding G n t)
  have hf : Function.Injective f :=
    (commutantSectorEmbedding_injective G n t).comp
      (nativeCommutantMatrixEmbedding_injective G n t)
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [finrank_symmetricSector_eq_dimension] at h
  exact h

/-- For the single physical copy the dimension bound is precisely binomial(n+3,3). -/
theorem native_unary_commutant_finrank_le_choose (G : GateLibrary) (n : ℕ) :
    Module.finrank ℂ (FiniteMomentCommutant.commutant (nativeRepresentation G 1 n)) ≤
      (n + 3).choose 3 := by
  have h := native_commutant_finrank_le_symmetricDimension G n 1
  simpa [CoherentSphereResolution.symmetricDimension, Bits, Bit] using h

/-- The source's initial estimate holds for the actual canonical native space. -/
theorem native_exceptional_finrank_le_exp_choose (G : GateLibrary) (κ : ℝ) (n : ℕ) :
    (Module.finrank ℂ
      (exceptionalAt (nativeRepresentation G 1) κ n).toSubmodule : ℝ) ≤
        Real.exp (κ * n) * ((n + 3).choose 3 : ℝ) := by
  exact (exceptionalAt_finrank_le (nativeRepresentation G 1)
    (nativeRepresentation_isUnitary G 1) κ n).trans
      (mul_le_mul_of_nonneg_left
        (by exact_mod_cast native_unary_commutant_finrank_le_choose G n)
        (Real.exp_pos _).le)

/-- The polynomial bound is proved for the native family, not supplied as
an extra premise to the native subexponential theorem. -/
theorem native_unary_commutant_finrank_le_polynomial (G : GateLibrary) (n : ℕ) :
    (Module.finrank ℂ (FiniteMomentCommutant.commutant (nativeRepresentation G 1 n)) : ℝ) ≤
      ((n : ℝ) + 3) ^ 3 := by
  exact_mod_cast (native_unary_commutant_finrank_le_choose G n).trans
    (Nat.choose_le_pow (n + 3) 3)

/-- The one-copy Hilbert space has the source's actual dimension 2^n. -/
theorem native_unary_hilbert_finrank (n : ℕ) :
    Module.finrank ℂ (EuclideanSpace ℂ (SiteBits n 1)) = 2 ^ n := by
  simp [SiteBits, Bits, Bit]

/-- Canonical threshold stabilization for the actual ordinary width groups. -/
theorem native_exceptional_stabilizes (G : GateLibrary)
    (hgap : HasIrreducibleDimensionGap (nativeRepresentation G 1))
    (κ₀ κ : ℝ) (hκ : 0 < κ) (hκκ₀ : κ ≤ κ₀) (hκ₀ : κ₀ < Real.log 2) :
    ∀ᶠ n : ℕ in atTop,
      exceptionalAt (nativeRepresentation G 1) κ₀ n =
        exceptionalAt (nativeRepresentation G 1) κ n :=
  eventually_exceptional_eq (nativeRepresentation G 1) hgap κ₀ κ hκ hκκ₀ hκ₀

/-- Native low-rank families are captured by the canonical exceptional space,
with the actual unitary action discharged rather than supplied as a premise. -/
theorem native_subexponential_commutant_range (G : GateLibrary)
    (T : ∀ n, FiniteMomentCommutant.commutant (nativeRepresentation G 1 n))
    (hT : Subexponential (fun n => Module.finrank ℂ (T n).1.range))
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀) :
    ∀ᶠ n : ℕ in atTop,
      (T n).1.range ≤ (exceptionalAt (nativeRepresentation G 1) κ₀ n).toSubmodule :=
  subexponential_commutant_range_le_eventually (nativeRepresentation G 1)
    (nativeRepresentation_isUnitary G 1) T hT κ₀ hκ₀

/-- Native unary-bootstrap threshold extraction, conditional only on the
explicit upstream irreducible spectral gap. The unitary action and the
polynomial commutant bound are both discharged for the actual width group. -/
theorem native_exceptional_subexponential (G : GateLibrary)
    (hgap : HasIrreducibleDimensionGap (nativeRepresentation G 1))
    (κ₀ : ℝ) (hκ₀pos : 0 < κ₀) (hκ₀ : κ₀ < Real.log 2) :
    Subexponential (fun n => Module.finrank ℂ
      (exceptionalAt (nativeRepresentation G 1) κ₀ n).toSubmodule) := by
  apply exceptional_subexponential_of_polynomial_commutant
    (nativeRepresentation G 1) (nativeRepresentation_isUnitary G 1) hgap
    ((Polynomial.X + Polynomial.C 3) ^ 3) _ κ₀ hκ₀pos hκ₀
  filter_upwards [] with n
  simpa using native_unary_commutant_finrank_le_polynomial G n

end
end AdditiveDichotomyRebuild.ExceptionalThresholdStability
