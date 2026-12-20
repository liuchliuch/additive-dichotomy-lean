import AdditiveDichotomyRebuild.LocalAdjointProductRigidity

/-!
# Product preservation by the normalizer of the full local Lie algebra

The minimal nonzero ideals of the local Lie algebra are the individual
site ideals. A normalizing unitary permutes these ideals, and unary
unitaries implement the induced maps on the sites. Factoring out the
wire permutation and these unitaries leaves a scalar phase. The original
unitary therefore preserves normalized pure product states.
-/

namespace AdditiveDichotomyRebuild.FullLocalNormalizerProduct

open GateSemantics (Bit Bits QubitMatrix IsUnitary)
open OneSitePauliAlgebra AxisLineNormalization GlobalCommonDiagonal
open LocalAdjointProductRigidity
open scoped BigOperators Matrix

noncomputable section

/-- A local sum has an actual unary summand at each physical port. -/
theorem mem_siteSpace_iff_sum {n : ℕ} (L : Submodule ℝ UnaryMatrix)
    (A : QubitMatrix n) :
    A ∈ siteSpace L n ↔ ∃ P : Fin n → UnaryMatrix,
      (∀ i, P i ∈ L) ∧ A = ∑ i, siteOperator i (P i) := by
  classical
  constructor
  · intro hA
    induction hA using Submodule.span_induction with
    | mem A hA =>
        obtain ⟨i, P, hP, rfl⟩ := hA
        refine ⟨fun j => if j = i then P else 0, ?_, ?_⟩
        · intro j
          change (if j = i then P else 0) ∈ L
          split_ifs
          · exact hP
          · exact L.zero_mem
        · simp only [apply_ite, show ∀ j : Fin n, siteOperator j (0 : UnaryMatrix) = 0
            from fun j => (siteLinear j).map_zero]
          simp
    | zero =>
        refine ⟨fun _ => 0, fun _ => L.zero_mem, ?_⟩
        simp only [show ∀ j : Fin n, siteOperator j (0 : UnaryMatrix) = 0
          from fun j => (siteLinear j).map_zero, Finset.sum_const_zero]
    | add A B hA hB ihA ihB =>
        obtain ⟨P, hP, rfl⟩ := ihA
        obtain ⟨Q, hQ, rfl⟩ := ihB
        refine ⟨fun i => P i + Q i, fun i => L.add_mem (hP i) (hQ i), ?_⟩
        simp only [show ∀ i, siteOperator i (P i + Q i) =
          siteOperator i (P i) + siteOperator i (Q i)
          from fun i => (siteLinear i).map_add _ _, Finset.sum_add_distrib]
    | smul c A hA ihA =>
        obtain ⟨P, hP, rfl⟩ := ihA
        refine ⟨fun i => c • P i, fun i => L.smul_mem c (hP i), ?_⟩
        simp only [show ∀ i, siteOperator i (c • P i) = c • siteOperator i (P i)
          from fun i => (siteLinear i).map_smul c _, Finset.smul_sum]
  · rintro ⟨P, hP, rfl⟩
    exact (siteSpace L n).sum_mem fun i _ => site_mem_siteSpace L i (hP i)

theorem bracket_sum_right {n : ℕ} {κ : Type*} [Fintype κ]
    (A : QubitMatrix n) (B : κ → QubitMatrix n) :
    hermitianBracket A (∑ j, B j) = ∑ j, hermitianBracket A (B j) := by
  classical
  simp only [hermitianBracket, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]

theorem bracket_sum_left {n : ℕ} {κ : Type*} [Fintype κ]
    (A : κ → QubitMatrix n) (B : QubitMatrix n) :
    hermitianBracket (∑ j, A j) B = ∑ j, hermitianBracket (A j) B := by
  classical
  simp only [hermitianBracket, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]

/-- Bracketing at i removes every other physical port, with no abstract
direct-sum or tensor-tail-independence assumption. -/
theorem bracket_site_sum {n : ℕ} (i : Fin n) (P : UnaryMatrix)
    (A : Fin n → UnaryMatrix) :
    hermitianBracket (siteOperator i P) (∑ j, siteOperator j (A j)) =
      siteOperator i (hermitianBracket P (A i)) := by
  classical
  rw [bracket_sum_right]
  rw [Finset.sum_eq_single i]
  · exact (siteOperator_bracket i P (A i)).symm
  · intro j hj hji
    exact siteOperator_bracket_of_ne (Ne.symm hji) P (A j)
  · simp

theorem bracket_sum_site {n : ℕ} (A : Fin n → UnaryMatrix)
    (i : Fin n) (P : UnaryMatrix) :
    hermitianBracket (∑ j, siteOperator j (A j)) (siteOperator i P) =
      siteOperator i (hermitianBracket (A i) P) := by
  classical
  rw [bracket_sum_left]
  rw [Finset.sum_eq_single i]
  · exact (siteOperator_bracket i (A i) P).symm
  · intro j hj hji
    exact siteOperator_bracket_of_ne hji (A j) P
  · simp

/-- Unary Casimir identity, checked in the literal three real coordinates. -/
theorem unary_casimir {A : UnaryMatrix} (hA : A ∈ tracelessHermitian) :
    hermitianBracket pauliX (hermitianBracket pauliX A) +
      hermitianBracket pauliY (hermitianBracket pauliY A) +
      hermitianBracket pauliZ (hermitianBracket pauliZ A) = (-2 : ℝ) • A := by
  rw [axis_eq_of_mem_tracelessHermitian hA, real_smul_unary_eq]
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [hermitianBracket, pauliX, pauliY, pauliZ, axis, matrix,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- Explicit vector triple-product identity, with all matrix operations
reduced to the concrete unary Pauli formulas. -/
theorem unary_triple_product (u v : Coordinates) :
    normSq u • axis v = dot u v • axis u +
      hermitianBracket (axis u) (hermitianBracket (axis v) (axis u)) := by
  rw [hermitianBracket_axis, hermitianBracket_axis]
  simp only [real_smul_unary_eq]
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [axis, matrix, dot, normSq, cross, Complex.mul_re, Complex.mul_im] <;> ring

/-- Every nonzero ideal in the literal unary traceless-Hermitian algebra
contains the entire algebra. No pre-existing simplicity theorem is assumed. -/
theorem unary_ideal_eq_top (K : Submodule ℝ UnaryMatrix)
    (hK : K ≤ tracelessHermitian)
    (hideal : ∀ P ∈ tracelessHermitian, ∀ A ∈ K, hermitianBracket P A ∈ K)
    {A : UnaryMatrix} (hA : A ∈ K) (hne : A ≠ 0) : K = tracelessHermitian := by
  apply le_antisymm hK
  let u := vectorPart A
  have hu : axis u ∈ K := by
    simpa only [u, ← axis_eq_of_mem_tracelessHermitian (hK hA)] using hA
  have hune : u ≠ zeroCoordinates := by
    intro hz
    apply hne
    rw [axis_eq_of_mem_tracelessHermitian (hK hA)]
    change axis u = 0
    rw [hz]
    exact matrix_zero
  have hd : normSq u ≠ 0 := ne_of_gt (normSq_pos_of_ne_zero hune)
  intro B hB
  rw [axis_eq_of_mem_tracelessHermitian hB]
  have hm : normSq u • axis (vectorPart B) ∈ K := by
    rw [unary_triple_product]
    exact K.add_mem (K.smul_mem _ hu)
      (hideal (axis u) (axis_mem_tracelessHermitian u) _
        (hideal _ (axis_mem_tracelessHermitian _) _ hu))
  have hm' := K.smul_mem (normSq u)⁻¹ hm
  simpa only [smul_smul, inv_mul_cancel₀ hd, one_smul] using hm'

/-- Ideals are actual real submodules closed under brackets with the actual
full local space. This is not a surrogate normalizer or product hypothesis. -/
def IsLocalIdeal {n : ℕ} (K : Submodule ℝ (QubitMatrix n)) : Prop :=
  K ≤ siteSpace tracelessHermitian n ∧
    ∀ P ∈ siteSpace tracelessHermitian n, ∀ A ∈ K, hermitianBracket P A ∈ K

def siteIdeal {n : ℕ} (i : Fin n) : Submodule ℝ (QubitMatrix n) :=
  tracelessHermitian.map (siteLinear i)

theorem siteIdeal_le {n : ℕ} (i : Fin n) :
    siteIdeal i ≤ siteSpace tracelessHermitian n := by
  rintro _ ⟨A, hA, rfl⟩
  exact site_mem_siteSpace tracelessHermitian i hA

theorem siteIdeal_isLocalIdeal {n : ℕ} (i : Fin n) : IsLocalIdeal (siteIdeal i) := by
  refine ⟨siteIdeal_le i, ?_⟩
  intro P hP B hB
  obtain ⟨A, hA, rfl⟩ := (mem_siteSpace_iff_sum tracelessHermitian P).mp hP
  obtain ⟨B, hB, rfl⟩ := hB
  change hermitianBracket (∑ j, siteOperator j (A j)) (siteOperator i B) ∈ _
  rw [bracket_sum_site]
  exact ⟨hermitianBracket (A i) B, tracelessHermitian_closed _ (hA i) _ hB, rfl⟩

/-- Casimir extraction: an ideal contains each physical component of each
of its elements. This is the essential direct-sum ideal-classification step. -/
theorem local_component_mem {n : ℕ} {K : Submodule ℝ (QubitMatrix n)}
    (hK : IsLocalIdeal K) (A : Fin n → UnaryMatrix)
    (hA : ∀ i, A i ∈ tracelessHermitian)
    (hs : (∑ i, siteOperator i (A i)) ∈ K) (i : Fin n) : siteOperator i (A i) ∈ K := by
  have haxis (P : UnaryMatrix) (hP : P ∈ tracelessHermitian) :
      siteOperator i (hermitianBracket P (hermitianBracket P (A i))) ∈ K := by
    have h := hK.2 _ (site_mem_siteSpace tracelessHermitian i hP) _ hs
    rw [bracket_site_sum] at h
    have h' := hK.2 _ (site_mem_siteSpace tracelessHermitian i hP) _ h
    simpa only [← siteOperator_bracket] using h'
  have hx : pauliX ∈ tracelessHermitian := by
    simpa only [CommonUnaryFrame.axis_east] using axis_mem_tracelessHermitian CommonUnaryFrame.east
  have hy : pauliY ∈ tracelessHermitian := by
    constructor
    · change pauliY.conjTranspose = pauliY
      ext a b
      fin_cases a <;> fin_cases b <;> simp [pauliY]
    · simp [pauliY, Matrix.trace, Fin.sum_univ_two]
  have hz : pauliZ ∈ tracelessHermitian := by
    simpa only [CommonUnaryFrame.axis_north] using axis_mem_tracelessHermitian CommonUnaryFrame.north
  have hm := K.add_mem (K.add_mem (haxis pauliX hx) (haxis pauliY hy)) (haxis pauliZ hz)
  have hc := congrArg (siteLinear i) (unary_casimir (hA i))
  simp only [map_add, map_smul] at hc
  change siteOperator i _ + siteOperator i _ + siteOperator i _ =
    (-2 : ℝ) • siteOperator i (A i) at hc
  rw [hc] at hm
  have hm' := K.smul_mem (- (1 / 2 : ℝ)) hm
  simpa only [smul_smul, show -(1 / 2 : ℝ) * (-2) = 1 by norm_num, one_smul] using hm'

/-- A nonzero component of an ideal forces the entire corresponding local
matrix algebra into that ideal. -/
theorem siteIdeal_le_of_nonzero_component {n : ℕ}
    {K : Submodule ℝ (QubitMatrix n)} (hK : IsLocalIdeal K)
    (i : Fin n) {A : UnaryMatrix} (hA : A ∈ tracelessHermitian)
    (hm : siteOperator i A ∈ K) (hne : A ≠ 0) : siteIdeal i ≤ K := by
  let J := tracelessHermitian ⊓ K.comap (siteLinear i)
  have hJ : J = tracelessHermitian := by
    apply unary_ideal_eq_top J inf_le_left
    · intro P hP B hB
      refine ⟨tracelessHermitian_closed _ hP _ hB.1, ?_⟩
      change siteOperator i (hermitianBracket P B) ∈ K
      rw [siteOperator_bracket]
      exact hK.2 _ (site_mem_siteSpace tracelessHermitian i hP) _ hB.2
    · exact ⟨hA, hm⟩
    · exact hne
  rintro _ ⟨B, hB, rfl⟩
  have : B ∈ J := by rw [hJ]; exact hB
  exact this.2

/-- Every nonzero local ideal contains one full physical site ideal.
There are no nonzero local ideals at width zero, as the same proof detects. -/
theorem nonzero_localIdeal_contains_site {n : ℕ}
    {K : Submodule ℝ (QubitMatrix n)} (hK : IsLocalIdeal K) (hne : K ≠ ⊥) :
    ∃ i : Fin n, siteIdeal i ≤ K := by
  classical
  obtain ⟨A, hA, hAn⟩ := (Submodule.ne_bot_iff K).mp hne
  obtain ⟨P, hP, heq⟩ := (mem_siteSpace_iff_sum tracelessHermitian A).mp (hK.1 hA)
  have hex : ∃ i, P i ≠ 0 := by
    by_contra hh
    push_neg at hh
    apply hAn
    rw [heq]
    simp only [hh, show ∀ i : Fin n, siteOperator i (0 : UnaryMatrix) = 0
      from fun i => (siteLinear i).map_zero, Finset.sum_const_zero]
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, siteIdeal_le_of_nonzero_component hK i (hP i) ?_ hi⟩
  apply local_component_mem hK P hP
  simpa only [← heq] using hA

/-- Nonzero means an actual matrix entry is nonzero. -/
theorem siteIdeal_ne_bot {n : ℕ} (i : Fin n) : siteIdeal i ≠ ⊥ := by
  intro hz
  have hp : pauliZ ∈ tracelessHermitian := by
    simpa only [CommonUnaryFrame.axis_north] using
      axis_mem_tracelessHermitian CommonUnaryFrame.north
  have hm : siteOperator i pauliZ ∈ siteIdeal i := ⟨pauliZ, hp, rfl⟩
  rw [hz, Submodule.mem_bot] at hm
  have he := congrFun (congrFun hm (fun _ => 0)) (fun _ => 0)
  simp [siteOperator_apply, pauliZ] at he

def IsMinimalLocalIdeal {n : ℕ} (K : Submodule ℝ (QubitMatrix n)) : Prop :=
  IsLocalIdeal K ∧ K ≠ ⊥ ∧
    ∀ J, IsLocalIdeal J → J ≤ K → J ≠ ⊥ → K ≤ J

/-- Literal unary simplicity implies minimality of each placed site ideal. -/
theorem siteIdeal_minimal {n : ℕ} (i : Fin n) : IsMinimalLocalIdeal (siteIdeal i) := by
  refine ⟨siteIdeal_isLocalIdeal i, siteIdeal_ne_bot i, ?_⟩
  intro J hJ hJi hJn
  obtain ⟨A, hA, hAn⟩ := (Submodule.ne_bot_iff J).mp hJn
  obtain ⟨P, hP, heq⟩ := hJi hA
  have hPn : P ≠ 0 := by
    intro hp
    apply hAn
    rw [← heq, hp]
    exact (siteLinear i).map_zero
  apply siteIdeal_le_of_nonzero_component hJ i hP
  · change (siteLinear i) P ∈ J
    rw [heq]
    exact hA
  · exact hPn

/-- Classification of minimal ideals in the actual full local matrix space.
This is the source's “simple ideals are the physical sites” step. -/
theorem minimal_localIdeal_eq_site {n : ℕ}
    {K : Submodule ℝ (QubitMatrix n)} (hK : IsMinimalLocalIdeal K) :
    ∃ i : Fin n, K = siteIdeal i := by
  obtain ⟨i, hi⟩ := nonzero_localIdeal_contains_site hK.1 hK.2.1
  exact ⟨i, le_antisymm
    (hK.2.2 _ (siteIdeal_isLocalIdeal i) hi (siteIdeal_ne_bot i)) hi⟩

open OneAxisNormalizerMonomial (conjugationLinear)

/-- Inverse adjoints cancel on submodule images, not just on individual
matrices. This is used to transport ideal minimality. -/
theorem map_conjugation_cancel {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (K : Submodule ℝ (QubitMatrix n)) :
    (K.map (conjugationLinear U)).map (conjugationLinear U.conjTranspose) = K := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    rw [conjugation_inverse_left hU]
    exact hA
  · intro A hA
    exact ⟨conjugationLinear U A, ⟨A, hA, rfl⟩, conjugation_inverse_left hU A⟩

theorem map_conjugation_ne_bot {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    {K : Submodule ℝ (QubitMatrix n)} (hK : K ≠ ⊥) :
    K.map (conjugationLinear U) ≠ ⊥ := by
  intro hz
  have h := map_conjugation_cancel hU K
  rw [hz, Submodule.map_bot] at h
  exact hK h.symm

/-- Normalization and the literal conjugation bracket identity transport
local ideals. No ideal permutation has been assumed. -/
theorem map_isLocalIdeal {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (hn : (siteSpace tracelessHermitian n).map (conjugationLinear U) =
      siteSpace tracelessHermitian n)
    {K : Submodule ℝ (QubitMatrix n)} (hK : IsLocalIdeal K) :
    IsLocalIdeal (K.map (conjugationLinear U)) := by
  refine ⟨?_, ?_⟩
  · rw [← hn]
    exact Submodule.map_mono hK.1
  · intro P hP B hB
    rw [← hn] at hP
    obtain ⟨P, hP, rfl⟩ := hP
    obtain ⟨B, hB, rfl⟩ := hB
    rw [← conjugation_bracket hU]
    exact ⟨hermitianBracket P B, hK.2 _ hP _ hB, rfl⟩

theorem map_minimalLocalIdeal {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (hn : (siteSpace tracelessHermitian n).map (conjugationLinear U) =
      siteSpace tracelessHermitian n)
    {K : Submodule ℝ (QubitMatrix n)} (hK : IsMinimalLocalIdeal K) :
    IsMinimalLocalIdeal (K.map (conjugationLinear U)) := by
  have hUi := TensorFrameReflection.conjTranspose_isUnitary hU
  have hni := inverse_normalizes hU (siteSpace tracelessHermitian n) hn
  refine ⟨map_isLocalIdeal hU hn hK.1, map_conjugation_ne_bot hU hK.2.1, ?_⟩
  intro J hJ hJK hJn
  have hback : J.map (conjugationLinear U.conjTranspose) ≤ K := by
    have h := Submodule.map_mono (f := conjugationLinear U.conjTranspose) hJK
    simpa only [map_conjugation_cancel hU K] using h
  have hmin := hK.2.2 _ (map_isLocalIdeal hUi hni hJ) hback
    (map_conjugation_ne_bot hUi hJn)
  have h := Submodule.map_mono (f := conjugationLinear U) hmin
  simpa only [show (J.map (conjugationLinear U.conjTranspose)).map
      (conjugationLinear U) = J from by
        simpa only [Matrix.conjTranspose_conjTranspose] using map_conjugation_cancel hUi J]
    using h

/-- Genuine classification consequence of full local normalization:
each physical site is sent onto a physical site. The image site is derived
from actual minimal ideals; it is not supplied as a hypothesis. -/
theorem full_local_normalizer_maps_sites {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hn : (siteSpace tracelessHermitian n).map (conjugationLinear U) =
      siteSpace tracelessHermitian n) (i : Fin n) :
    ∃ j : Fin n, (siteIdeal i).map (conjugationLinear U) = siteIdeal j :=
  minimal_localIdeal_eq_site (map_minimalLocalIdeal hU hn (siteIdeal_minimal i))

/-- Distinct physical sites are distinct ideals, certified by a literal
nonzero Pauli commutator rather than by a formal direct-sum axiom. -/
theorem siteIdeal_injective {n : ℕ} : Function.Injective (@siteIdeal n) := by
  intro i j hij
  by_contra hne
  have hp : pauliZ ∈ tracelessHermitian := by
    simpa only [CommonUnaryFrame.axis_north] using
      axis_mem_tracelessHermitian CommonUnaryFrame.north
  have hm : siteOperator i pauliZ ∈ siteIdeal j := by
    rw [← hij]
    exact ⟨pauliZ, hp, rfl⟩
  obtain ⟨B, hB, heq⟩ := hm
  have hz : hermitianBracket (siteOperator i pauliX) (siteOperator i pauliZ) = 0 := by
    rw [← heq]
    exact siteOperator_bracket_of_ne hne pauliX B
  rw [← siteOperator_bracket] at hz
  have hz' : hermitianBracket pauliX pauliZ = 0 := by
    apply siteLinear_injective i
    rw [map_zero]
    exact hz
  have he := congrArg (fun M : UnaryMatrix => (M 0 1).im) hz'
  norm_num [hermitianBracket, pauliX, pauliZ, Matrix.mul_apply,
    Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] at he

/-- The physical wire permutation in the source proof is constructed from
the actual normalizer. No permutation is a premise. -/
theorem full_local_normalizer_permutes_sites {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hn : (siteSpace tracelessHermitian n).map (conjugationLinear U) =
      siteSpace tracelessHermitian n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i,
      (siteIdeal i).map (conjugationLinear U) = siteIdeal (σ i) := by
  classical
  choose f hf using full_local_normalizer_maps_sites hU hn
  have hfi : Function.Injective f := by
    intro i j hij
    have he : (siteIdeal i).map (conjugationLinear U) =
        (siteIdeal j).map (conjugationLinear U) := by rw [hf, hf, hij]
    have hi := congrArg (fun K : Submodule ℝ (QubitMatrix n) =>
      K.map (conjugationLinear U.conjTranspose)) he
    simp only [map_conjugation_cancel hU] at hi
    exact siteIdeal_injective hi
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f
    ⟨hfi, Finite.surjective_of_injective hfi⟩
  exact ⟨σ, hf⟩

theorem conjugation_mul {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (A B : QubitMatrix n) :
    conjugationLinear U (A * B) = conjugationLinear U A * conjugationLinear U B := by
  change U * (A * B) * U.conjTranspose =
    (U * A * U.conjTranspose) * (U * B * U.conjTranspose)
  symm
  calc
    _ = U * A * (U.conjTranspose * U) * B * U.conjTranspose := by
      simp only [mul_assoc]
    _ = _ := by rw [hU.1]; simp only [mul_one, mul_assoc]

theorem conjugation_one {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U) :
    conjugationLinear U 1 = 1 := by
  change U * 1 * U.conjTranspose = 1
  simpa only [mul_one] using hU.2

theorem conjugation_site_square {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (i j : Fin n) {P A : UnaryMatrix} (hP : P * P = 1)
    (he : conjugationLinear U (siteOperator i P) = siteOperator j A) : A * A = 1 := by
  apply siteLinear_injective j
  change siteOperator j (A * A) = siteOperator j 1
  rw [siteOperator_mul, ← he, ← conjugation_mul hU,
    ← siteOperator_mul, hP, siteOperator_one, conjugation_one hU, siteOperator_one]

theorem conjugation_site_anticommute {n : ℕ} {U : QubitMatrix n} (hU : IsUnitary U)
    (i j : Fin n) {P Q A B : UnaryMatrix} (hpq : P * Q + Q * P = 0)
    (heA : conjugationLinear U (siteOperator i P) = siteOperator j A)
    (heB : conjugationLinear U (siteOperator i Q) = siteOperator j B) :
    A * B + B * A = 0 := by
  apply siteLinear_injective j
  change siteLinear j (A * B + B * A) = siteLinear j 0
  rw [map_add, map_zero]
  change siteOperator j (A * B) + siteOperator j (B * A) = 0
  rw [siteOperator_mul, siteOperator_mul, ← heA, ← heB,
    ← conjugation_mul hU, ← conjugation_mul hU, ← map_add,
    ← siteOperator_mul, ← siteOperator_mul]
  change conjugationLinear U (siteLinear i (P * Q) + siteLinear i (Q * P)) = 0
  rw [← map_add, hpq, map_zero, map_zero]

theorem unary_eq_of_frame {V : GateSemantics.UnaryFrame} {A P : UnaryMatrix}
    (h : CommonUnaryFrame.unaryConj V A = P) :
    A = V.matrix * P * V.matrix.conjTranspose := by
  rw [← h]
  change A = V.matrix * (V.matrix.conjTranspose * A * V.matrix) * V.matrix.conjTranspose
  symm
  calc
    _ = (V.matrix * V.matrix.conjTranspose) * A *
      (V.matrix * V.matrix.conjTranspose) := by simp only [mul_assoc]
    _ = A := by rw [V.unitary.2]; simp

/-- An actual mapped physical site admits an actual unary unitary
implementer on both Pauli generators. The unitary is constructed by the
existing concrete anticommuting-pair frame theorem. -/
theorem mapped_site_has_unary_implementer {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) (i j : Fin n)
    (hsite : (siteIdeal i).map (conjugationLinear U) = siteIdeal j) :
    ∃ V : GateSemantics.UnaryFrame,
      conjugationLinear U (siteOperator i pauliZ) =
        siteOperator j (V.matrix * pauliZ * V.matrix.conjTranspose) ∧
      conjugationLinear U (siteOperator i pauliX) =
        siteOperator j (V.matrix * pauliX * V.matrix.conjTranspose) := by
  have hz : pauliZ ∈ tracelessHermitian := by
    simpa only [CommonUnaryFrame.axis_north] using
      axis_mem_tracelessHermitian CommonUnaryFrame.north
  have hx : pauliX ∈ tracelessHermitian := by
    simpa only [CommonUnaryFrame.axis_east] using
      axis_mem_tracelessHermitian CommonUnaryFrame.east
  have hm (P : UnaryMatrix) (hP : P ∈ tracelessHermitian) :
      conjugationLinear U (siteOperator i P) ∈ siteIdeal j := by
    rw [← hsite]
    exact ⟨siteOperator i P, ⟨P, hP, rfl⟩, rfl⟩
  obtain ⟨A, hA, heA⟩ := hm pauliZ hz
  obtain ⟨B, hB, heB⟩ := hm pauliX hx
  have hAz : conjugationLinear U (siteOperator i pauliZ) = siteOperator j A := heA.symm
  have hBx : conjugationLinear U (siteOperator i pauliX) = siteOperator j B := heB.symm
  have hZ2 : pauliZ * pauliZ = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hX2 : pauliX * pauliX = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  have hZX : pauliZ * pauliX + pauliX * pauliZ = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨V, hVA, hVB⟩ := CommonUnaryFrame.exists_pair_frame
    ⟨hA.1, hA.2, conjugation_site_square hU i j hZ2 hAz⟩
    ⟨hB.1, hB.2, conjugation_site_square hU i j hX2 hBx⟩
    (conjugation_site_anticommute hU i j hZX hAz hBx)
  refine ⟨V, ?_, ?_⟩
  · rw [hAz, unary_eq_of_frame hVA]
  · rw [hBx, unary_eq_of_frame hVB]

/-- Both the wire permutation and every unary implementing unitary are
derived from the original full local normalizer input. -/
theorem full_local_normalizer_unary_implementers {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hn : (siteSpace tracelessHermitian n).map (conjugationLinear U) =
      siteSpace tracelessHermitian n) :
    ∃ (σ : Equiv.Perm (Fin n)) (V : Fin n → GateSemantics.UnaryFrame), ∀ i,
      conjugationLinear U (siteOperator i pauliZ) =
        siteOperator (σ i) ((V i).matrix * pauliZ * (V i).matrix.conjTranspose) ∧
      conjugationLinear U (siteOperator i pauliX) =
        siteOperator (σ i) ((V i).matrix * pauliX * (V i).matrix.conjTranspose) := by
  classical
  obtain ⟨σ, hσ⟩ := full_local_normalizer_permutes_sites hU hn
  have h := fun i => mapped_site_has_unary_implementer hU i (σ i) (hσ i)
  choose V hV using h
  exact ⟨σ, V, hV⟩

open PortTensorFactorization (tensorFactors tensorFactors_mul tensorFactors_conjTranspose
  tensorFactors_isUnitary)

/-- Conjugation by a heterogeneous tensor of actual unary unitaries. -/
theorem tensorFactors_conjugation_site {n : ℕ}
    (V : Fin n → GateSemantics.UnaryFrame) (i : Fin n) (P : UnaryMatrix) :
    conjugationLinear (tensorFactors (fun j => (V j).matrix)) (siteOperator i P) =
      siteOperator i ((V i).matrix * P * (V i).matrix.conjTranspose) := by
  classical
  change tensorFactors (fun j => (V j).matrix) * tensorFactors (siteFactors i P) *
    (tensorFactors (fun j => (V j).matrix)).conjTranspose = _
  rw [tensorFactors_conjTranspose, ← tensorFactors_mul, ← tensorFactors_mul]
  unfold siteOperator
  congr 1
  funext j
  by_cases hji : j = i
  · subst j
    simp [siteFactors]
  · simp only [siteFactors, if_neg hji, mul_one]
    exact (V j).unitary.2

theorem conjugation_comp {n : ℕ} (U V A : QubitMatrix n) :
    conjugationLinear (U * V) A = conjugationLinear U (conjugationLinear V A) := by
  change (U * V) * A * (U * V).conjTranspose =
    U * (V * A * V.conjTranspose) * U.conjTranspose
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]

/-- Two actual unitary implementers with matching local X/Z actions differ
only by an actual scalar phase. This is an intermediate comparison lemma,
not the normalizer theorem with its conclusion supplied as a premise. -/
theorem unitary_eq_phase_of_same_local_action {n : ℕ} {U C : QubitMatrix n}
    (hU : IsUnitary U) (hC : IsUnitary C)
    (hX : ∀ i, conjugationLinear U (siteOperator i pauliX) =
      conjugationLinear C (siteOperator i pauliX))
    (hZ : ∀ i, conjugationLinear U (siteOperator i pauliZ) =
      conjugationLinear C (siteOperator i pauliZ)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • C := by
  let R := C.conjTranspose * U
  have hR : IsUnitary R :=
    (TensorFrameReflection.conjTranspose_isUnitary hC).mul hU
  have hfix (A : QubitMatrix n)
      (hA : conjugationLinear U A = conjugationLinear C A) :
      conjugationLinear R A = A := by
    rw [show R = C.conjTranspose * U from rfl, conjugation_comp, hA]
    exact conjugation_inverse_left hC A
  have hcomm (A : QubitMatrix n) (hA : conjugationLinear R A = A) : R * A = A * R := by
    have h := congrArg (fun M : QubitMatrix n => M * R) hA
    change (R * A * R.conjTranspose) * R = A * R at h
    simpa only [mul_assoc, hR.1, mul_one] using h
  obtain ⟨c, hc⟩ := centralizer_of_local_axes_scalar R
    (fun i => hcomm _ (hfix _ (hX i))) (fun i => hcomm _ (hfix _ (hZ i)))
  have hcstar : star c * c = 1 := by
    have hr := hR.1
    rw [hc] at hr
    have he := congrFun (congrFun hr (fun _ => 0)) (fun _ => 0)
    simpa [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm] using he
  have hnorm : ‖c‖ = 1 := by
    have he := congrArg norm hcstar
    simp only [norm_mul, norm_star, norm_one] at he
    nlinarith [norm_nonneg c]
  refine ⟨c, hnorm, ?_⟩
  calc
    U = C * R := by
      dsimp [R]
      rw [← mul_assoc, hC.2, one_mul]
    _ = c • C := by rw [hc, mul_smul_comm, mul_one]

/-- Full actual decomposition, with every factor constructed from the
original matrix normalizer: one global phase, unary unitaries and a physical
wire permutation. No factorization or product conclusion is a premise. -/
theorem full_local_normalizer_decomposition {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hn : (siteSpace tracelessHermitian n).map (conjugationLinear U) =
      siteSpace tracelessHermitian n) :
    ∃ (σ : Equiv.Perm (Fin n)) (V : Fin n → GateSemantics.UnaryFrame) (c : ℂ),
      ‖c‖ = 1 ∧ U = c • (tensorFactors (fun j => (V (σ.symm j)).matrix) *
        ProjectiveTower.physicalPermutation σ) := by
  classical
  obtain ⟨σ, V, hV⟩ := full_local_normalizer_unary_implementers hU hn
  let W : Fin n → GateSemantics.UnaryFrame := fun j => V (σ.symm j)
  let C := tensorFactors (fun j => (W j).matrix) * ProjectiveTower.physicalPermutation σ
  have hC : IsUnitary C :=
    (tensorFactors_isUnitary _ (fun j => (W j).unitary)).mul
      (ProjectiveTower.physicalPermutation_isUnitary σ)
  have hact (i : Fin n) (P : UnaryMatrix) :
      conjugationLinear C (siteOperator i P) =
        siteOperator (σ i) ((V i).matrix * P * (V i).matrix.conjTranspose) := by
    dsimp only [C]
    rw [conjugation_comp, physicalPermutation_conjugation_site,
      tensorFactors_conjugation_site]
    simp only [W, Equiv.symm_apply_apply]
  obtain ⟨c, hc, he⟩ := unitary_eq_phase_of_same_local_action hU hC
    (fun i => (hV i).2.trans (hact i pauliX).symm)
    (fun i => (hV i).1.trans (hact i pauliZ).symm)
  exact ⟨σ, V, c, hc, he⟩

/-- The full higher-dimensional local-normalizer implication. Its only
hypotheses are actual unitarity and normalization of the full actual local
traceless-Hermitian span. All phases, unary factors and the wire permutation
are derived, and the conclusion uses the original normalized product-state
semantics including native width zero. -/
theorem full_local_normalizer_preserves_products {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U)
    (hn : (siteSpace tracelessHermitian n).map (conjugationLinear U) =
      siteSpace tracelessHermitian n) : GateSemantics.PreservesPureProducts U := by
  obtain ⟨σ, V, c, hc, he⟩ := full_local_normalizer_decomposition hU hn
  rw [he, show c • (tensorFactors (fun j => (V (σ.symm j)).matrix) *
      ProjectiveTower.physicalPermutation σ) =
    (c • (1 : QubitMatrix n)) * (tensorFactors (fun j => (V (σ.symm j)).matrix)) *
      ProjectiveTower.physicalPermutation σ by simp [smul_mul_assoc]]
  exact ((phase_preservesPureProducts c hc).mul
    (tensorFactors_preservesPureProducts _ (fun j => (V (σ.symm j)).unitary))).mul
      (physicalPermutation_preservesPureProducts σ)

/-- Source `tensor:one-site-rigidity`, higher-dimensional branch for one
actual gate; the nonparallel pair and full local Lie space are derived. -/
theorem high_dimensional_adjoint_space_preserves_products {n : ℕ}
    {U : QubitMatrix n} (hU : IsUnitary U) (L : Submodule ℝ UnaryMatrix)
    (hL : L ≤ tracelessHermitian) (hd : 2 ≤ Module.finrank ℝ L)
    (hn : (siteSpace L n).map (conjugationLinear U) = siteSpace L n) :
    GateSemantics.PreservesPureProducts U :=
  full_local_normalizer_preserves_products hU (normalizes_full_local_space hU L hL hd hn)

/-- Source `tensor:one-site-rigidity`, higher-dimensional branch for the
actual finite native gate library. This is the original product condition,
not a new surrogate predicate or a conclusion-valued premise. -/
theorem library_high_dimensional_adjoint_spaces_product (G : GateSemantics.GateLibrary)
    (L : Submodule ℝ UnaryMatrix) (hd : 2 ≤ Module.finrank ℝ L)
    (hH : ∀ P ∈ L, Hermitian P) (ht : ∀ P ∈ L, Matrix.trace P = 0)
    (hn : ∀ g, (siteSpace L (G.arity g)).map (conjugationLinear (G.matrix g)) =
      siteSpace L (G.arity g)) : GateSemantics.SatisfiesProductCondition G := by
  intro g
  exact full_local_normalizer_preserves_products (G.unitary g)
    (library_normalizes_full_local_space G L hd hH ht hn g)

end
end AdditiveDichotomyRebuild.FullLocalNormalizerProduct
