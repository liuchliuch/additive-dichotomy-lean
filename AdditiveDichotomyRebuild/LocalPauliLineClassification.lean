import AdditiveDichotomyRebuild.PortLocalAxisGeometry

/-!
# Local coefficient spaces under signed one-site overlaps

Each comparison with a reference port gives a single commutation sign
for the whole family of coefficients at the other port. For two
noncommuting reference coefficients, the four possible sign pairs
select the scalar line or one of the three lines of a common Pauli triad.

The proof constructs Hermitian expansions with independent factors and
selects the reference pair when the common-axis alternative fails.
The dichotomy concerns local coefficient spaces. Global factorization
and a unitary change of frame require further arguments.
-/

namespace AdditiveDichotomyRebuild.LocalPauliLineClassification

open GateSemantics (QubitMatrix)
open OneSitePauliAlgebra OneSiteCoefficientExtraction HermitianSchmidtExpansion
open PortLocalAxisGeometry
open scoped BigOperators Matrix

noncomputable section

/-! ## Coordinate geometry used by the four sign cases -/

theorem dot_swap (u v : Coordinates) : dot u v = dot v u := by
  simp only [dot]
  ring

/-- The vector triple-product identity, proved coordinate by coordinate. -/
theorem cross_cross (u v w : Coordinates) :
    cross (cross u v) w =
      vecAdd (scale (dot u w) v) (scale (-(dot v w)) u) := by
  ext <;> simp only [cross, dot, vecAdd, scale] <;> ring

theorem third_axis_normSq {u v : Coordinates}
    (hu : normSq u = 1) (hv : normSq v = 1) (horth : dot u v = 0) :
    normSq (scale (-1) (cross u v)) = 1 := by
  rw [normSq_scale, normSq_cross_of_unit_orthogonal hu hv horth]
  norm_num

theorem parallel_to_both_is_zero {u v w : Coordinates}
    (hu : normSq u = 1) (hv : normSq v = 1) (horth : dot u v = 0)
    (huw : cross u w = zeroCoordinates) (hvw : cross v w = zeroCoordinates) :
    w = zeroCoordinates := by
  obtain ⟨t, ht⟩ := (cross_eq_zero_iff_parallel (ne_zero_of_normSq_one hu)).mp huw
  have hvu : cross v u ≠ zeroCoordinates :=
    ne_zero_of_normSq_one (normSq_cross_of_unit_orthogonal hv hu
      ((dot_swap v u).trans horth))
  have hz : scale t (cross v u) = zeroCoordinates := by
    calc
      scale t (cross v u) = cross v (scale t u) := by
        simpa only [scale_one, one_mul] using (cross_scale 1 t v u).symm
      _ = cross v w := by rw [← ht]
      _ = zeroCoordinates := hvw
  have ht0 := ((scale_eq_zero_iff t (cross v u)).mp hz).resolve_right hvu
  simpa only [ht0, scale_zero] using ht

/-- A vector perpendicular to both orthogonal references lies along the
actual third axis i P Q, whose coordinates have the negative orientation. -/
theorem perpendicular_to_both_is_third {u v w : Coordinates}
    (hu : normSq u = 1) (hv : normSq v = 1) (horth : dot u v = 0)
    (hwu : dot w u = 0) (hwv : dot w v = 0) :
    ∃ t : ℝ, w = scale t (scale (-1) (cross u v)) := by
  have hc : cross (cross u v) w = zeroCoordinates := by
    rw [cross_cross, dot_swap u w, dot_swap v w, hwu, hwv]
    simp
  have hc' : cross (scale (-1) (cross u v)) w = zeroCoordinates := by
    have hs := cross_scale (-1) 1 (cross u v) w
    simpa only [scale_one, mul_one, hc, scale_zeroCoordinates] using hs
  exact (cross_eq_zero_iff_parallel
    (ne_zero_of_normSq_one (third_axis_normSq hu hv horth))).mp hc'

/-! ## One signed relation and the complete four-case classification -/

def SignedRelation (ε : ℂ) (P M : UnaryMatrix) : Prop :=
  P * M = ε • (M * P)

theorem commutes_of_positive {P M : UnaryMatrix}
    (h : SignedRelation 1 P M) : P * M = M * P := by
  simpa only [SignedRelation, one_smul] using h

theorem anticommutes_of_negative {P M : UnaryMatrix}
    (h : SignedRelation (-1) P M) : anticommutator M P = 0 := by
  have hh : P * M = -(M * P) := by
    simpa only [SignedRelation, neg_one_smul] using h
  simp only [anticommutator, hh, add_neg_cancel]

/-- The comparison is with an actual nonzero reference coefficient c P.
Removing c preserves the ONE sign already shared by the entire family. -/
theorem signedRelation_of_real_smul {ε : ℂ} {P M : UnaryMatrix}
    (c : ℝ) (hc : c ≠ 0) (h : SignedRelation ε ((c : ℂ) • P) M) :
    SignedRelation ε P M := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have he : (c : ℂ) • (P * M) = (c : ℂ) • (ε • (M * P)) := by
    unfold SignedRelation at h
    rw [smul_mul_assoc, mul_smul_comm, smul_comm] at h
    exact h
  have hcancel (K : UnaryMatrix) : (c : ℂ)⁻¹ • ((c : ℂ) • K) = K := by
    rw [smul_smul, inv_mul_cancel₀ hc', one_smul]
  have hh := congrArg (fun K : UnaryMatrix => (c : ℂ)⁻¹ • K) he
  exact (hcancel (P * M)).symm.trans (hh.trans (hcancel (ε • (M * P))))

inductive LineLabel where
  | identity
  | first
  | second
  | third
  deriving DecidableEq

/-- The third generator is literally i P Q, rather than an assumed axis. -/
def lineGenerator (u v : Coordinates) : LineLabel → UnaryMatrix
  | .identity => 1
  | .first => axis u
  | .second => axis v
  | .third => Complex.I • (axis u * axis v)

/-- Every generator is a Hermitian involution, including the scalar one. -/
theorem lineGenerator_hermitian {u v : Coordinates}
    (hu : normSq u = 1) (hv : normSq v = 1) (horth : dot u v = 0)
    (l : LineLabel) : Hermitian (lineGenerator u v l) := by
  cases l with
  | identity => simpa only [lineGenerator, matrix_one] using
      matrix_hermitian 1 zeroCoordinates
  | first => exact matrix_hermitian 0 u
  | second => exact matrix_hermitian 0 v
  | third => exact (i_product_isUnaryAxis hu hv horth).1

theorem lineGenerator_square_one {u v : Coordinates}
    (hu : normSq u = 1) (hv : normSq v = 1) (horth : dot u v = 0)
    (l : LineLabel) : lineGenerator u v l * lineGenerator u v l = 1 := by
  cases l with
  | identity => simp only [lineGenerator, one_mul]
  | first => exact (axis_square_eq_one_iff u).mpr hu
  | second => exact (axis_square_eq_one_iff v).mpr hv
  | third => exact (i_product_isUnaryAxis hu hv horth).2.2

theorem lineGenerator_ne_zero {u v : Coordinates}
    (hu : normSq u = 1) (hv : normSq v = 1) (horth : dot u v = 0)
    (l : LineLabel) : lineGenerator u v l ≠ 0 := by
  intro hzero
  have hs := lineGenerator_square_one hu hv horth l
  rw [hzero, zero_mul] at hs
  have hentry := congrArg (fun M : UnaryMatrix => M 0 0) hs
  norm_num at hentry

def InRealLine (M G : UnaryMatrix) : Prop := ∃ c : ℝ, M = (c : ℂ) • G

/-- Positive against both reference axes gives the scalar line. No scalar
part is removed in advance, and zero is included. -/
theorem two_positive_is_scalar {M : UnaryMatrix} {u v : Coordinates}
    (hM : Hermitian M) (hu : normSq u = 1) (hv : normSq v = 1)
    (horth : dot u v = 0)
    (hP : SignedRelation 1 (axis u) M) (hQ : SignedRelation 1 (axis v) M) :
    InRealLine M 1 := by
  have hm := hermitian_reconstruct hM
  have huw : cross u (vectorPart M) = zeroCoordinates := by
    apply (matrix_commute_iff 0 (scalarPart M) u (vectorPart M)).mp
    simpa only [axis, hm] using commutes_of_positive hP
  have hvw : cross v (vectorPart M) = zeroCoordinates := by
    apply (matrix_commute_iff 0 (scalarPart M) v (vectorPart M)).mp
    simpa only [axis, hm] using commutes_of_positive hQ
  have hw := parallel_to_both_is_zero hu hv horth huw hvw
  refine ⟨scalarPart M, ?_⟩
  calc
    M = matrix (scalarPart M) zeroCoordinates := by simpa only [hw] using hm.symm
    _ = (scalarPart M : ℂ) • (1 : UnaryMatrix) := by
      simpa only [scale_zero, Complex.ofReal_zero, zero_smul, add_zero] using
        affine_axis_eq (scalarPart M) 0 u

/-- Positive against P and negative against Q gives the P line. The negative
comparison derives, rather than assumes, vanishing of the scalar part. -/
theorem positive_negative_is_first {M : UnaryMatrix} {u v : Coordinates}
    (hM : Hermitian M) (hu : normSq u = 1) (hv : normSq v = 1)
    (hP : SignedRelation 1 (axis u) M) (hQ : SignedRelation (-1) (axis v) M) :
    InRealLine M (axis u) := by
  have hm := hermitian_reconstruct hM
  have huw : cross u (vectorPart M) = zeroCoordinates := by
    apply (matrix_commute_iff 0 (scalarPart M) u (vectorPart M)).mp
    simpa only [axis, hm] using commutes_of_positive hP
  obtain ⟨t, ht⟩ := (cross_eq_zero_iff_parallel (ne_zero_of_normSq_one hu)).mp huw
  have ha : scalarPart M = 0 :=
    ((matrix_anticommute_axis_iff (scalarPart M) (vectorPart M) v
      (ne_zero_of_normSq_one hv)).mp
        (by simpa only [hm] using anticommutes_of_negative hQ)).1
  refine ⟨t, ?_⟩
  calc
    M = axis (scale t u) := by simpa only [ha, ht, axis] using hm.symm
    _ = (t : ℂ) • axis u := axis_scale t u

/-- Negative against both references gives the i P Q line, including zero. -/
theorem two_negative_is_third {M : UnaryMatrix} {u v : Coordinates}
    (hM : Hermitian M) (hu : normSq u = 1) (hv : normSq v = 1)
    (horth : dot u v = 0)
    (hP : SignedRelation (-1) (axis u) M) (hQ : SignedRelation (-1) (axis v) M) :
    InRealLine M (Complex.I • (axis u * axis v)) := by
  have hm := hermitian_reconstruct hM
  obtain ⟨ha, hwu⟩ :=
    (matrix_anticommute_axis_iff (scalarPart M) (vectorPart M) u
      (ne_zero_of_normSq_one hu)).mp
        (by simpa only [hm] using anticommutes_of_negative hP)
  have hwv :=
    ((matrix_anticommute_axis_iff (scalarPart M) (vectorPart M) v
      (ne_zero_of_normSq_one hv)).mp
        (by simpa only [hm] using anticommutes_of_negative hQ)).2
  obtain ⟨t, ht⟩ := perpendicular_to_both_is_third hu hv horth hwu hwv
  refine ⟨t, ?_⟩
  calc
    M = axis (scale t (scale (-1) (cross u v))) := by
      simpa only [ha, ht, axis] using hm.symm
    _ = (t : ℂ) • axis (scale (-1) (cross u v)) := axis_scale t _
    _ = (t : ℂ) • (Complex.I • (axis u * axis v)) := by
      rw [← i_axis_product_of_orthogonal horth]

/-- Both signs are chosen before the coefficient index. Consequently this
is containment in ONE line for the entire family, not pointwise containment
in a union of four lines. No nonzero or nonscalar premise on A is needed. -/
theorem uniform_signed_family_in_one_line {κ : Type*}
    (A : κ → UnaryMatrix) (hA : ∀ k, Hermitian (A k))
    {u v : Coordinates} (hu : normSq u = 1) (hv : normSq v = 1)
    (horth : dot u v = 0) (ε δ : ℂ)
    (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hP : ∀ k, SignedRelation ε (axis u) (A k))
    (hQ : ∀ k, SignedRelation δ (axis v) (A k)) :
    ∃ l : LineLabel, ∀ k, InRealLine (A k) (lineGenerator u v l) := by
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
  · exact ⟨.identity, fun k => two_positive_is_scalar (hA k) hu hv horth (hP k) (hQ k)⟩
  · exact ⟨.first, fun k => positive_negative_is_first (hA k) hu hv (hP k) (hQ k)⟩
  · exact ⟨.second, fun k => positive_negative_is_first (hA k) hv hu (hQ k) (hP k)⟩
  · exact ⟨.third, fun k => two_negative_is_third (hA k) hu hv horth (hP k) (hQ k)⟩

private theorem real_smul_unary (c : ℝ) (G : UnaryMatrix) :
    c • G = (c : ℂ) • G := by
  apply Matrix.ext
  intro i j
  change c • (G i j) = (c : ℂ) * G i j
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- The scalar coefficient statements extend to the actual whole real span. -/
theorem local_span_le_line {κ : Type*} (A : κ → UnaryMatrix) (G : UnaryMatrix)
    (h : ∀ k, InRealLine (A k) G) :
    Submodule.span ℝ (Set.range A) ≤ Submodule.span ℝ ({G} : Set UnaryMatrix) := by
  apply Submodule.span_le.mpr
  rintro M ⟨k, rfl⟩
  obtain ⟨c, hc⟩ := h k
  rw [hc, ← real_smul_unary c G]
  exact (Submodule.span ℝ ({G} : Set UnaryMatrix)).smul_mem c
    (Submodule.subset_span (by simp))

/-! ## Selecting actual nonparallel references only when needed -/

theorem recover_from_normalized {w : Coordinates} (hw : w ≠ zeroCoordinates) :
    scale (Real.sqrt (normSq w)) (normalizedCoordinates w) = w := by
  have hs : Real.sqrt (normSq w) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hw))
  unfold normalizedCoordinates
  rw [scale_scale, mul_inv_cancel₀ hs, scale_one]

/-- A noncommuting actual Hermitian pair with a signed overlap is forced to
be a nonzero real multiple of two orthogonal unit axes. The pair need not
already be traceless, or be given in any axis plane. -/
theorem noncommuting_signed_pair_yields_axes {M N : UnaryMatrix}
    (hM : Hermitian M) (hN : Hermitian N) (hnc : M * N ≠ N * M)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hs : SignedRelation ε M N) :
    ∃ u v : Coordinates, ∃ c d : ℝ,
      normSq u = 1 ∧ normSq v = 1 ∧ dot u v = 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      M = (c : ℂ) • axis u ∧ N = (d : ℂ) • axis v := by
  have hm := hermitian_reconstruct hM
  have hn := hermitian_reconstruct hN
  have hnp : cross (vectorPart M) (vectorPart N) ≠ zeroCoordinates := by
    intro h
    apply hnc
    have he := (matrix_commute_iff (scalarPart M) (scalarPart N)
      (vectorPart M) (vectorPart N)).mpr h
    simpa only [hm, hn] using he
  have hnegative : ε = -1 := by
    rcases hε with h | h
    · exact False.elim (hnc (commutes_of_positive (by simpa only [h] using hs)))
    · exact h
  have hanti : anticommutator
      (matrix (scalarPart M) (scale 1 (vectorPart M)))
      (matrix (scalarPart N) (scale 1 (vectorPart N))) = 0 := by
    have he := anticommutes_of_negative (by simpa only [hnegative] using hs)
    simpa only [scale_one, hm, hn, anticommutator, add_comm] using he
  obtain ⟨ha, hb, horth⟩ := (nonparallel_affine_anticommute_iff
    (scalarPart M) 1 (scalarPart N) 1 (vectorPart M) (vectorPart N)
      hnp (by norm_num)).mp hanti
  have hm0 : vectorPart M ≠ zeroCoordinates := by
    intro h
    exact hnp (by simp [h])
  have hn0 : vectorPart N ≠ zeroCoordinates := by
    intro h
    exact hnp (by simp [h])
  refine ⟨normalizedCoordinates (vectorPart M), normalizedCoordinates (vectorPart N),
    Real.sqrt (normSq (vectorPart M)), Real.sqrt (normSq (vectorPart N)),
    normSq_normalized hm0, normSq_normalized hn0, ?_,
    ne_of_gt (Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hm0)),
    ne_of_gt (Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hn0)), ?_, ?_⟩
  · simp only [normalizedCoordinates, dot_scale, horth, mul_zero]
  · calc
      M = axis (vectorPart M) := by simpa only [ha, axis] using hm.symm
      _ = axis (scale (Real.sqrt (normSq (vectorPart M)))
          (normalizedCoordinates (vectorPart M))) := by rw [recover_from_normalized hm0]
      _ = _ := axis_scale _ _
  · calc
      N = axis (vectorPart N) := by simpa only [hb, axis] using hn.symm
      _ = axis (scale (Real.sqrt (normSq (vectorPart N)))
          (normalizedCoordinates (vectorPart N))) := by rw [recover_from_normalized hn0]
      _ = _ := axis_scale _ _

/-! ## An abstract coefficient-family theorem, with uniform pair signs -/

def FamilyCommonAxisPlane {ι : Type*} (r : ι → ℕ)
    (A : (p : ι) → Fin (r p) → UnaryMatrix) : Prop :=
  ∃ P : UnaryMatrix, IsUnaryAxis P ∧
    (∀ p a, ∃ c d : ℝ, A p a = (c : ℂ) • (1 : UnaryMatrix) + (d : ℂ) • P) ∧
    ∀ p, Submodule.span ℝ (Set.range (A p)) ≤
      Submodule.span ℝ ({(1 : UnaryMatrix), P} : Set UnaryMatrix)

def FamilyFourPauliLines {ι : Type*} (r : ι → ℕ)
    (A : (p : ι) → Fin (r p) → UnaryMatrix) : Prop :=
  ∃ u v : Coordinates, normSq u = 1 ∧ normSq v = 1 ∧ dot u v = 0 ∧
    ∀ p, ∃ l : LineLabel,
      (∀ a, InRealLine (A p a) (lineGenerator u v l)) ∧
      Submodule.span ℝ (Set.range (A p)) ≤
        Submodule.span ℝ ({lineGenerator u v l} : Set UnaryMatrix)

/-- The scalar-only boundary has a concrete X-axis choice. This includes
families of arbitrary scalar multiples of I, not just zero matrices. -/
theorem scalar_families_common_axis_plane {ι : Type*}
    (r : ι → ℕ) (A : (p : ι) → Fin (r p) → UnaryMatrix)
    (hscalar : ∀ p a, InRealLine (A p a) 1) : FamilyCommonAxisPlane r A := by
  let u : Coordinates := ⟨1, 0, 0⟩
  have hu : normSq u = 1 := by norm_num [u, normSq, dot]
  have hplane : ∀ p a, ∃ c d : ℝ,
      A p a = (c : ℂ) • (1 : UnaryMatrix) + (d : ℂ) • axis u := by
    intro p a
    obtain ⟨c, hc⟩ := hscalar p a
    exact ⟨c, 0, by simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hc⟩
  exact ⟨axis u, (isUnaryAxis_iff _).mpr ⟨u, hu, rfl⟩, hplane,
    fun p => local_span_le_axis_plane (A p) (axis u) (hplane p)⟩

/-- Zero coefficient families do not require a fictitious nonscalar axis. -/
theorem zero_families_common_axis_plane {ι : Type*} (r : ι → ℕ) :
    FamilyCommonAxisPlane r (fun _ _ => 0) := by
  apply scalar_families_common_axis_plane
  intro p a
  exact ⟨0, by simp⟩

/-- An empty operator/port index type goes to the common-plane branch. -/
theorem empty_family_common_axis_plane {ι : Type*} [IsEmpty ι]
    (r : ι → ℕ) (A : (p : ι) → Fin (r p) → UnaryMatrix) :
    FamilyCommonAxisPlane r A := by
  apply scalar_families_common_axis_plane
  intro p
  exact isEmptyElim p

/-- Empty expansions at every port also go to the common-plane branch,
without selecting any nonexistent coefficient index. -/
theorem empty_coefficients_common_axis_plane {ι : Type*}
    (A : ι → Fin 0 → UnaryMatrix) :
    FamilyCommonAxisPlane (fun _ : ι => 0) A := by
  apply scalar_families_common_axis_plane
  intro p a
  exact Fin.elim0 a

/-- The common plane is chosen if all actual coefficients commute. Only in
the other branch do we choose a noncommuting pair, normalize it, and compare
every remaining family with both references. Thus no unconditional chosen
pair or premise equivalent to the desired dichotomy appears. -/
theorem signed_hermitian_families_dichotomy {ι : Type*}
    (r : ι → ℕ) (A : (p : ι) → Fin (r p) → UnaryMatrix)
    (hA : ∀ p a, Hermitian (A p a))
    (hs : ∀ p q, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ a b, SignedRelation ε (A p a) (A q b)) :
    FamilyCommonAxisPlane r A ∨ FamilyFourPauliLines r A := by
  classical
  by_cases hcomm : ∀ p q a b, A p a * A q b = A q b * A p a
  · left
    let S : Set UnaryMatrix := {M | ∃ p a, A p a = M}
    have hSH : ∀ M ∈ S, Hermitian M := by
      rintro M ⟨p, a, rfl⟩
      exact hA p a
    have hSC : ∀ M ∈ S, ∀ N ∈ S, M * N = N * M := by
      rintro M ⟨p, a, rfl⟩ N ⟨q, b, rfl⟩
      exact hcomm p q a b
    obtain ⟨P, hP, hplane⟩ := commuting_hermitian_family_in_axis_plane S hSH hSC
    have hAP : ∀ p a, ∃ c d : ℝ,
        A p a = (c : ℂ) • (1 : UnaryMatrix) + (d : ℂ) • P := by
      intro p a
      exact hplane (A p a) ⟨p, a, rfl⟩
    exact ⟨P, hP, hAP, fun p => local_span_le_axis_plane (A p) P (hAP p)⟩
  · right
    push_neg at hcomm
    obtain ⟨p, q, a, b, hnc⟩ := hcomm
    obtain ⟨ε, hε, hpq⟩ := hs p q
    obtain ⟨u, v, c, d, hu, hv, horth, hc, hd, hPa, hQb⟩ :=
      noncommuting_signed_pair_yields_axes (hA p a) (hA q b) hnc ε hε (hpq a b)
    refine ⟨u, v, hu, hv, horth, ?_⟩
    intro t
    obtain ⟨εt, hεt, hpt⟩ := hs p t
    obtain ⟨δt, hδt, hqt⟩ := hs q t
    have hP : ∀ k, SignedRelation εt (axis u) (A t k) := by
      intro k
      exact signedRelation_of_real_smul c hc (by simpa only [hPa] using hpt a k)
    have hQ : ∀ k, SignedRelation δt (axis v) (A t k) := by
      intro k
      exact signedRelation_of_real_smul d hd (by simpa only [hQb] using hqt b k)
    obtain ⟨l, hl⟩ := uniform_signed_family_in_one_line (A t) (hA t)
      hu hv horth εt δt hεt hδt hP hQ
    exact ⟨l, hl, local_span_le_line (A t) (lineGenerator u v l) hl⟩

/-! ## The actual operator family: expansions and signed relations derived -/

/-- For a family of finite-width Hermitian operators, suppose all ordered
placements meeting at one site commute or anticommute. The local
coefficients lie either in a common plane spanned by the identity and
one axis, or on one line per port chosen from the scalar line and a
common Pauli triad. The family may be infinite or empty and may include
zero operators and operators of width zero. -/
theorem actual_family_local_dichotomy
    {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t))
    (hT : ∀ t, TailHermitian (T t))
    (hoverlap : ∀ t u, PhysicalOverlapSigned (T t) (T u)) :
    ∃ r : FamilyPort width → ℕ,
      ∃ A : (p : FamilyPort width) → Fin (r p) → UnaryMatrix,
      ∃ B : (p : FamilyPort width) → Fin (r p) →
        Matrix (PortBits p.2) (PortBits p.2) ℂ,
        (∀ p, portMatrix p.2 (T p.1) = expandedOperator (A p) (B p)) ∧
        (∀ p a, Hermitian (A p a)) ∧
        (∀ p a, TailHermitian (B p a)) ∧
        (∀ p, LinearIndependent ℝ (B p)) ∧
        (FamilyCommonAxisPlane r A ∨ FamilyFourPauliLines r A) := by
  classical
  have hexists (p : FamilyPort width) :=
    exists_hermitian_independent_tail_expansion
      (portMatrix p.2 (T p.1)) (portMatrix_hermitian p.2 (hT p.1))
  choose r A B hAH hBH hBI hexp using hexists
  have hs : ∀ p q, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ a b, SignedRelation ε (A p a) (A q b) := by
    intro p q
    obtain ⟨ε, hε, hcoeff⟩ := port_coefficients_signed p.2 q.2
      (T p.1) (T q.1) (A p) (B p) (A q) (B q)
      (hexp p) (hexp q) (hBH p) (hBH q) (hBI p) (hBI q)
      (hoverlap p.1 q.1)
    exact ⟨ε, hε, hcoeff⟩
  exact ⟨r, A, B, hexp, hAH, hBH, hBI,
    signed_hermitian_families_dichotomy r A hAH hs⟩

/-- Compatibility name for the finite-family application; the theorem is
in fact valid for arbitrary operator index types. -/
alias finite_actual_family_local_dichotomy := actual_family_local_dichotomy

end

end AdditiveDichotomyRebuild.LocalPauliLineClassification
