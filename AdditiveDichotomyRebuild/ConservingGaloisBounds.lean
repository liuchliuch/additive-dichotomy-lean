import AdditiveDichotomyRebuild.NativeConjugateCriterion
import AdditiveDichotomyRebuild.HarmonicSliceProjection
import AdditiveDichotomyRebuild.NativePlacementNormBound

/-!
# Galois bounds for sectors of fixed excitation number

The sectors all use the coefficient field of the vacuum-normalized
library. Identifying bit strings of a given weight with subsets of the
wire set gives rational matrices for wire permutations. These matrices
are unchanged under embeddings of the coefficient field into ℂ.

Under number conservation and projective finiteness at every width,
bounds on the embedded sector representations control every conjugate
of each normalized gate entry.
-/

namespace AdditiveDichotomyRebuild.ConservingGaloisBounds

open GateSemantics ProjectiveTower NumberConservingTower NativeConjugateCriterion
open HarmonicSliceScalars HarmonicSliceProjection
open FiniteMomentCommutant (matrixValue)
open scoped BigOperators ComplexInnerProductSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

/-! ## The literal bitstring/subset basis adapter -/

def occupied {n : ℕ} (x : Bits n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = 1)

@[simp] theorem mem_occupied {n : ℕ} (x : Bits n) (i : Fin n) :
    i ∈ occupied x ↔ x i = 1 := by simp [occupied]

theorem card_occupied {n : ℕ} (x : Bits n) : (occupied x).card = weight x := by
  rw [Finset.card_eq_sum_ones, occupied, Finset.sum_filter]
  unfold weight
  apply Finset.sum_congr rfl
  intro i _
  generalize hb : x i = b
  fin_cases b <;> simp [hb]

def indicatorBits {n : ℕ} (A : Finset (Fin n)) : Bits n :=
  fun i => if i ∈ A then 1 else 0

@[simp] theorem occupied_indicatorBits {n : ℕ} (A : Finset (Fin n)) :
    occupied (indicatorBits A) = A := by
  ext i
  simp [indicatorBits]

@[simp] theorem indicatorBits_occupied {n : ℕ} (x : Bits n) :
    indicatorBits (occupied x) = x := by
  funext i
  generalize hb : x i = b
  fin_cases b <;> simp [indicatorBits, hb]

@[simp] theorem weight_indicatorBits {n : ℕ} (A : Finset (Fin n)) :
    weight (indicatorBits A) = A.card := by
  rw [← card_occupied, occupied_indicatorBits]

/-- This equivalence preserves the actual basis labels, not just dimension. -/
def sectorSliceEquiv (n s : ℕ) : WeightSector n s ≃ Slice n s where
  toFun x := ⟨occupied x.1, (card_occupied x.1).trans x.2⟩
  invFun A := ⟨indicatorBits A.1, (weight_indicatorBits A.1).trans A.2⟩
  left_inv x := Subtype.ext (indicatorBits_occupied x.1)
  right_inv A := Subtype.ext (occupied_indicatorBits A.1)

def sectorWirePerm {n s : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (WeightSector n s) where
  toFun x := ⟨wireAction τ x.1, (weight_wireAction τ x.1).trans x.2⟩
  invFun x := ⟨wireAction τ.symm x.1, (weight_wireAction τ.symm x.1).trans x.2⟩
  left_inv x := by apply Subtype.ext; funext i; simp [wireAction]
  right_inv x := by apply Subtype.ext; funext i; simp [wireAction]

theorem occupied_wireAction {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Bits n) :
    occupied (wireAction τ x) = (occupied x).image τ := by
  ext i
  simp only [mem_occupied, wireAction_apply, Finset.mem_image]
  constructor
  · intro h
    exact ⟨τ.symm i, h, τ.apply_symm_apply i⟩
  · rintro ⟨j, hj, rfl⟩
    simpa using hj

@[simp] theorem sectorSliceEquiv_wire {n s : ℕ}
    (τ : Equiv.Perm (Fin n)) (x : WeightSector n s) :
    sectorSliceEquiv n s (sectorWirePerm τ x) =
      slicePerm τ (sectorSliceEquiv n s x) := by
  apply Subtype.ext
  exact occupied_wireAction τ x.1

/-! ## Literal reindexing and the actual embedded sector homomorphism -/

/-- Reindexing is a ring map, with multiplication proved by the exact
coordinate equivalence. This works for empty sectors as well. -/
def reindexRingHom {X Y R : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Semiring R] (e : X ≃ Y) :
    Matrix X X R →+* Matrix Y Y R where
  toFun A := fun y x => A (e.symm y) (e.symm x)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by ext y x; simp [Matrix.one_apply, e.symm.injective.eq_iff]
  map_mul' A B := by
    ext y x
    change (∑ z : X, A (e.symm y) z * B z (e.symm x)) =
      ∑ z : Y, A (e.symm y) (e.symm z) * B (e.symm z) (e.symm x)
    exact (e.symm.sum_comp (fun z => A (e.symm y) z * B z (e.symm x))).symm

def embeddedSectorRepresentation {G : GateLibrary} (h : LibraryConservesNumber G)
    (σ : normalizedCoefficientField G h →+* ℂ) (n s : ℕ) :
    widthGroup (vacuumNormalizedLibrary G h) n →* (SliceMatrix n s)ˣ :=
  (Units.map ((reindexRingHom (sectorSliceEquiv n s)).comp σ.mapMatrix).toMonoidHom).comp
    (sectorFieldRepresentation (vacuumNormalizedLibrary_conservesNumber h) n s)

/-- The actual embedded entry, as an element of the fixed field, before σ. -/
theorem embeddedSectorRepresentation_apply {G : GateLibrary}
    (h : LibraryConservesNumber G)
    (σ : normalizedCoefficientField G h →+* ℂ) (n s : ℕ)
    (u : widthGroup (vacuumNormalizedLibrary G h) n) (A B : Slice n s) :
    matrixValue (embeddedSectorRepresentation h σ n s) u A B =
      σ (FixedNumberField.widthMatrix (vacuumNormalizedLibrary G h) n u
        ((sectorSliceEquiv n s).symm A).1 ((sectorSliceEquiv n s).symm B).1) := rfl

/-- An actual group element, supplied by the physical-permutation generators. -/
def normalizedWireElement {G : GateLibrary} (h : LibraryConservesNumber G)
    {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    widthGroup (vacuumNormalizedLibrary G h) n :=
  ⟨physicalPermutationHom n τ,
    physicalPermutation_mem_widthGroup (vacuumNormalizedLibrary G h) τ⟩

/-- Physical permutations have only rational entries, so every field
embedding fixes their literal matrices. No conjugation-preservation is used. -/
theorem embedded_wire_matrix {G : GateLibrary} (h : LibraryConservesNumber G)
    (σ : normalizedCoefficientField G h →+* ℂ) {n s : ℕ}
    (τ : Equiv.Perm (Fin n)) :
    matrixValue (embeddedSectorRepresentation h σ n s) (normalizedWireElement h τ) =
      HarmonicSliceScalars.permutationMatrix τ := by
  ext A B
  rw [embeddedSectorRepresentation_apply]
  let a := (sectorSliceEquiv n s).symm A
  let b := (sectorSliceEquiv n s).symm B
  have hf : FixedNumberField.widthMatrix (vacuumNormalizedLibrary G h) n
      (normalizedWireElement h τ) a.1 b.1 =
      if a = sectorWirePerm τ b then 1 else 0 := by
    apply Subtype.ext
    change physicalPermutation τ a.1 b.1 = _
    simp [physicalPermutation, ProjectiveTower.permutationMatrix, sectorWirePerm,
      Subtype.ext_iff]
    split_ifs <;> rfl
  have he : a = sectorWirePerm τ b ↔ A = slicePerm τ B := by
    constructor
    · intro hab
      have he := congrArg (sectorSliceEquiv n s) hab
      simpa only [sectorSliceEquiv_wire, Equiv.apply_symm_apply, a, b] using he
    · intro hab
      apply (sectorSliceEquiv n s).injective
      simpa only [sectorSliceEquiv_wire, Equiv.apply_symm_apply, a, b] using hab
  change σ (FixedNumberField.widthMatrix (vacuumNormalizedLibrary G h) n
    (normalizedWireElement h τ) a.1 b.1) = _
  rw [hf]
  simp [HarmonicSliceScalars.permutationMatrix, he]

theorem embedded_contains_wirePermutations {G : GateLibrary}
    (h : LibraryConservesNumber G) (σ : normalizedCoefficientField G h →+* ℂ)
    (n s : ℕ) : ContainsWirePermutations (embeddedSectorRepresentation h σ n s) := by
  intro τ
  exact ⟨normalizedWireElement h τ, embedded_wire_matrix h σ τ⟩

/-- The source's `‖PAP‖≤1` now holds for the literal embedded normalized
width group. Its finite metric and harmonic scalar are derived upstream. -/
theorem embedded_harmonic_compression {G : GateLibrary}
    (h : LibraryConservesNumber G) (hf : AllWidthsProjectivelyFinite G)
    (σ : normalizedCoefficientField G h →+* ℂ) (n s : ℕ)
    (u : widthGroup (vacuumNormalizedLibrary G h) n) :
    ‖(projection n s).comp
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Slice n s)
        (matrixValue (embeddedSectorRepresentation h σ n s) u)).comp
          (projection n s))‖ ≤ 1 := by
  letI : Finite (widthGroup (vacuumNormalizedLibrary G h) n) :=
    vacuumNormalized_widthGroup_finite h n (hf n)
  letI : Fintype (widthGroup (vacuumNormalizedLibrary G h) n) := Fintype.ofFinite _
  exact harmonic_compression_norm_le_one (embeddedSectorRepresentation h σ n s)
    (embedded_contains_wirePermutations h σ n s) u

/-! ## The endpoint error estimate, for the actual Euclidean projection -/

/-- A reusable analytic estimate. All its hypotheses will be supplied by the
actual matrices below; it does not postulate a native Galois bound. -/
theorem endpoint_bound_of_compression {X : Type*} [Fintype X] [DecidableEq X]
    (H : Submodule ℂ (Hilbert X)) (A : Hilbert X →L[ℂ] Hilbert X)
    (x y : X) (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hA : ‖A‖ ≤ M)
    (hcomp : ‖H.starProjection.comp (A.comp H.starProjection)‖ ≤ 1)
    (hx : ‖basisVector x - H.starProjection (basisVector x)‖ ≤ δ)
    (hy : ‖basisVector y - H.starProjection (basisVector y)‖ ≤ δ) :
    ‖inner ℂ (basisVector y) (A (basisVector x))‖ ≤ 1 + 2 * M * δ := by
  let ex := basisVector x
  let ey := basisVector y
  let P := H.starProjection
  have hpx : ‖P ex‖ ≤ 1 := by simpa [ex, P] using H.norm_starProjection_apply_le ex
  have hpys : inner ℂ (P ey) (A (P ex)) =
      inner ℂ ey (P (A (P ex))) := H.inner_starProjection_left_eq_right _ _
  have hc : ‖inner ℂ (P ey) (A (P ex))‖ ≤ 1 := by
    rw [hpys]
    have ho := (H.starProjection.comp (A.comp H.starProjection)).le_opNorm ex
    have hn := norm_inner_le_norm (𝕜 := ℂ) ey (P (A (P ex)))
    change ‖P (A (P ex))‖ ≤
      ‖H.starProjection.comp (A.comp H.starProjection)‖ * ‖ex‖ at ho
    simp only [ey, ex, norm_basisVector, one_mul, mul_one] at hn ho
    exact hn.trans (ho.trans hcomp)
  have hfirst : ‖inner ℂ (ey - P ey) (A (P ex))‖ ≤ δ * M := by
    calc
      _ ≤ ‖ey - P ey‖ * ‖A (P ex)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ δ * (M * 1) := mul_le_mul hy
        ((A.le_opNorm _).trans (mul_le_mul hA hpx (norm_nonneg _) hM))
        (norm_nonneg _) hδ
      _ = δ * M := by ring
  have hsecond : ‖inner ℂ ey (A (ex - P ex))‖ ≤ M * δ := by
    calc
      _ ≤ ‖ey‖ * ‖A (ex - P ex)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ 1 * (M * δ) := mul_le_mul (by simp [ey])
        ((A.le_opNorm _).trans (mul_le_mul hA hx (norm_nonneg _) hM))
        (norm_nonneg _) zero_le_one
      _ = M * δ := one_mul _
  have heq : inner ℂ ey (A ex) =
      inner ℂ (P ey) (A (P ex)) +
        inner ℂ (ey - P ey) (A (P ex)) + inner ℂ ey (A (ex - P ex)) := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [heq]
  calc
    _ ≤ ‖inner ℂ (P ey) (A (P ex))‖ +
        ‖inner ℂ (ey - P ey) (A (P ex))‖ + ‖inner ℂ ey (A (ex - P ex))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 1 + δ * M + M * δ := add_le_add (add_le_add hc hfirst) hsecond
    _ = 1 + 2 * M * δ := by ring

/-! ## Native generators and complete padded endpoints -/

def initialPlacement {r n : ℕ} (hrn : r ≤ n) : Placement r n where
  toFun i := ⟨i.val, lt_of_lt_of_le i.isLt hrn⟩
  inj' i j hij := Fin.ext (congrArg (fun v : Fin n => v.val) hij)

/-- Literal padding by vacuum, for any ordered distinct-wire placement. -/
def paddedBits {r n : ℕ} (p : Placement r n) (x : Bits r) : Bits n :=
  fillPlacement p (vacuum n) x

@[simp] theorem restrict_paddedBits {r n : ℕ} (p : Placement r n) (x : Bits r) :
    restrict p (paddedBits p x) = x := restrict_fillPlacement p _ _

theorem paddedBits_agreeOff {r n : ℕ} (p : Placement r n) (y x : Bits r) :
    AgreeOff p (paddedBits p y) (paddedBits p x) :=
  (fillPlacement_agreeOff p _ y).trans (fillPlacement_agreeOff p _ x).symm

@[simp] theorem weight_paddedBits {r n : ℕ} (p : Placement r n) (x : Bits r) :
    weight (paddedBits p x) = weight x := by
  rw [weight_decomposition p, restrict_paddedBits]
  have hz : (∑ w : Fin n, if w ∉ Set.range p then
      ((paddedBits p x) w).val else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : w ∈ Set.range p
    · simp [hw]
    · simp [hw, paddedBits, fillPlacement, vacuum]
  rw [hz, add_zero]

def paddedSlice {r n s : ℕ} (p : Placement r n) (x : Bits r)
    (hx : weight x = s) : Slice n s :=
  sectorSliceEquiv n s ⟨paddedBits p x, (weight_paddedBits p x).trans hx⟩

/-- σ acts on actual normalized native entries, using the same F at every n. -/
def embeddedNative {G : GateLibrary} (h : LibraryConservesNumber G)
    (σ : normalizedCoefficientField G h →+* ℂ) (a : Fin G.size) :
    QubitMatrix (G.arity a) := fun y x => σ (normalizedEntry G h a y x)

def normalizedPlacedElement {G : GateLibrary} (h : LibraryConservesNumber G)
    (a : Fin G.size) {n : ℕ} (p : Placement (G.arity a) n) :
    widthGroup (vacuumNormalizedLibrary G h) n :=
  ⟨nativeGateUnit (G := vacuumNormalizedLibrary G h) ⟨a, p⟩,
    nativeGateUnit_mem_widthGroup (G := vacuumNormalizedLibrary G h) ⟨a, p⟩⟩

/-- Applying an embedding commutes with the exact ordered placement; this
uses only its zero/one coefficients, not preservation of complex adjoints. -/
theorem embedded_placed_matrix {G : GateLibrary} (h : LibraryConservesNumber G)
    (σ : normalizedCoefficientField G h →+* ℂ) (a : Fin G.size)
    {n s : ℕ} (p : Placement (G.arity a) n) :
    matrixValue (embeddedSectorRepresentation h σ n s) (normalizedPlacedElement h a p) =
      fun A B => place p (embeddedNative h σ a)
        ((sectorSliceEquiv n s).symm A).1 ((sectorSliceEquiv n s).symm B).1 := by
  ext A B
  rw [embeddedSectorRepresentation_apply]
  let y := ((sectorSliceEquiv n s).symm A).1
  let x := ((sectorSliceEquiv n s).symm B).1
  have he : FixedNumberField.widthMatrix (vacuumNormalizedLibrary G h) n
      (normalizedPlacedElement h a p) y x =
      if AgreeOff p y x then normalizedEntry G h a (restrict p y) (restrict p x) else 0 := by
    apply Subtype.ext
    change place p ((vacuumNormalizedLibrary G h).matrix a) y x = _
    by_cases hoff : AgreeOff p y x <;> simp [place, hoff]
  change σ (FixedNumberField.widthMatrix (vacuumNormalizedLibrary G h) n
    (normalizedPlacedElement h a p) y x) = place p (embeddedNative h σ a) y x
  rw [he]
  by_cases hoff : AgreeOff p y x <;> simp [hoff, place, embeddedNative]

/-- One embedded matrix coefficient is exactly the original native
coefficient, with both endpoints complete computational strings. -/
theorem embedded_padded_entry {G : GateLibrary} (h : LibraryConservesNumber G)
    (σ : normalizedCoefficientField G h →+* ℂ) (a : Fin G.size)
    {n s : ℕ} (p : Placement (G.arity a) n)
    (y x : Bits (G.arity a)) (hy : weight y = s) (hx : weight x = s) :
    matrixValue (embeddedSectorRepresentation h σ n s) (normalizedPlacedElement h a p)
      (paddedSlice p y hy) (paddedSlice p x hx) = σ (normalizedEntry G h a y x) := by
  rw [embedded_placed_matrix]
  simp only [paddedSlice, Equiv.symm_apply_apply]
  simp [place, paddedBits_agreeOff, embeddedNative]

/-- An actual subset coordinate embeds injectively in the full bit basis. -/
def sliceBitsEmbedding (n s : ℕ) : Slice n s ↪ Bits n where
  toFun A := ((sectorSliceEquiv n s).symm A).1
  inj' A B h := (sectorSliceEquiv n s).symm.injective (Subtype.ext h)

/-- Matrix coefficients equal the standard inner products used in the
source estimate; no change of inner product or basis is implicit. -/
theorem matrix_inner_basis {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℂ) (y x : X) :
    inner ℂ (basisVector y) (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := X) A (basisVector x)) = A y x := by
  rw [inner_basisVector, Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, basisVector, EuclideanSpace.single]

/-- Converting the derived squared defect bound to the source's square root. -/
theorem projection_defect_norm_le (n s : ℕ) (hsn : s ≤ n) (A : Slice n s) :
    ‖basisVector A - projection n s (basisVector A)‖ ≤
      Real.sqrt ((s : ℝ) / (n - s + 1 : ℕ)) := by
  have hdef := projection_defect_le n s hsn A
  have hq : 0 ≤ (s : ℝ) / (n - s + 1 : ℕ) := by positivity
  have hsqrt := Real.sq_sqrt hq
  have hn := Real.sqrt_nonneg ((s : ℝ) / (n - s + 1 : ℕ))
  have hd := norm_nonneg (basisVector A - projection n s (basisVector A))
  nlinarith

/-- Fixed scalar coefficients cannot remain above one when these errors
vanish at arbitrarily large actual widths. The proof chooses a width by
the Archimedean property rather than assuming a convergence theorem. -/
theorem le_one_of_all_large_width_bounds (c M : ℝ) (s N : ℕ)
    (hM : 0 ≤ M)
    (hbound : ∀ n : ℕ, N ≤ n →
      c ≤ 1 + 2 * M * Real.sqrt ((s : ℝ) / (n - s + 1 : ℕ))) : c ≤ 1 := by
  by_contra hc
  have hc1 : 0 < c - 1 := by linarith
  let δ : ℝ := (c - 1) / (2 * M + 1)
  have hden : 0 < 2 * M + 1 := by linarith
  have hδ : 0 < δ := div_pos hc1 hden
  have hδeq : δ * (2 * M + 1) = c - 1 := by
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  obtain ⟨k, hk⟩ := exists_nat_gt ((s : ℝ) / δ ^ 2)
  let n : ℕ := N + s + k
  have hN : N ≤ n := by dsimp [n]; omega
  have hks : k ≤ n - s + 1 := by dsimp [n]; omega
  have hds : 0 < ((n - s + 1 : ℕ) : ℝ) := by positivity
  have hs : (s : ℝ) < (k : ℝ) * δ ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hk
  have hkR : (k : ℝ) ≤ (n - s + 1 : ℕ) := by exact_mod_cast hks
  have hsmall : (s : ℝ) / (n - s + 1 : ℕ) < δ ^ 2 := by
    apply (div_lt_iff₀ hds).mpr
    exact hs.trans_le (by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right hkR (sq_nonneg δ))
  have hq : 0 ≤ (s : ℝ) / (n - s + 1 : ℕ) := by positivity
  have hsqrt := Real.sq_sqrt hq
  have hsqrtn := Real.sqrt_nonneg ((s : ℝ) / (n - s + 1 : ℕ))
  have hroot : Real.sqrt ((s : ℝ) / (n - s + 1 : ℕ)) < δ := by nlinarith
  have hh := hbound n hN
  have herr : 2 * M * Real.sqrt ((s : ℝ) / (n - s + 1 : ℕ)) ≤ 2 * M * δ :=
    mul_le_mul_of_nonneg_left hroot.le (by positivity)
  nlinarith

/-! ## All large actual widths, then the native source proposition -/

/-- The constant depends only on the one native matrix and σ. It has NO
width argument. An entrywise sum norm suffices; the sharper operator norm
constant in the manuscript is unnecessary for the limiting argument. -/
def nativeEmbeddingBound {G : GateLibrary} (h : LibraryConservesNumber G)
    (σ : normalizedCoefficientField G h →+* ℂ) (a : Fin G.size) : ℝ :=
  NativePlacementNormBound.nativeBound (embeddedNative h σ a)

theorem nativeEmbeddingBound_nonneg {G : GateLibrary} (h : LibraryConservesNumber G)
    (σ : normalizedCoefficientField G h →+* ℂ) (a : Fin G.size) :
    0 ≤ nativeEmbeddingBound h σ a :=
  NativePlacementNormBound.nativeBound_nonneg _

/-- The actual conjugated sector of a padded native gate has a norm bound
independent of padding width. No standard unitarity after σ is assumed. -/
theorem embedded_placed_norm_le {G : GateLibrary} (h : LibraryConservesNumber G)
    (σ : normalizedCoefficientField G h →+* ℂ) (a : Fin G.size)
    {n s : ℕ} (p : Placement (G.arity a) n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Slice n s) (matrixValue (embeddedSectorRepresentation h σ n s)
      (normalizedPlacedElement h a p))‖ ≤ nativeEmbeddingBound h σ a := by
  rw [embedded_placed_matrix]
  exact NativePlacementNormBound.norm_reindexed_place_le
    (embeddedNative h σ a) p (sliceBitsEmbedding n s)

/-- The precise endpoint estimate of the source, with the fully derived
native-only bound M. All endpoints and all matrices are the literal ones. -/
theorem native_conjugate_endpoint_estimate {G : GateLibrary}
    (h : LibraryConservesNumber G) (hf : AllWidthsProjectivelyFinite G)
    (σ : normalizedCoefficientField G h →+* ℂ) (a : Fin G.size)
    {n s : ℕ} (p : Placement (G.arity a) n) (hsn : s ≤ n)
    (y x : Bits (G.arity a)) (hy : weight y = s) (hx : weight x = s) :
    ‖σ (normalizedEntry G h a y x)‖ ≤
      1 + 2 * nativeEmbeddingBound h σ a * Real.sqrt ((s : ℝ) / (n - s + 1 : ℕ)) := by
  let A := matrixValue (embeddedSectorRepresentation h σ n s)
    (normalizedPlacedElement h a p)
  let X := paddedSlice p x hx
  let Y := paddedSlice p y hy
  have he := endpoint_bound_of_compression (harmonicSpace n s)
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Slice n s) A) X Y (nativeEmbeddingBound h σ a)
    (Real.sqrt ((s : ℝ) / (n - s + 1 : ℕ)))
    (nativeEmbeddingBound_nonneg h σ a) (Real.sqrt_nonneg _)
    (embedded_placed_norm_le h σ a p)
    (embedded_harmonic_compression h hf σ n s (normalizedPlacedElement h a p))
    (projection_defect_norm_le n s hsn X) (projection_defect_norm_le n s hsn Y)
  rw [matrix_inner_basis] at he
  simpa only [A, X, Y, embedded_padded_entry] using he

/-- Number conservation and projective finiteness at every width bound
the modulus of every conjugate of a vacuum-normalized gate entry by one. -/
theorem allNormalizedConjugatesBounded {G : GateLibrary}
    (h : LibraryConservesNumber G) (hf : AllWidthsProjectivelyFinite G) :
    AllNormalizedConjugatesBounded G h := by
  intro a y x σ
  by_cases hweight : weight y = weight x
  · let s := weight x
    let M := nativeEmbeddingBound h σ a
    apply le_one_of_all_large_width_bounds _ M s (max (G.arity a) (2 * s))
      (nativeEmbeddingBound_nonneg h σ a)
    intro n hn
    have hrn : G.arity a ≤ n := le_trans (le_max_left _ _) hn
    have hsn : s ≤ n := by have := le_trans (le_max_right _ _) hn; omega
    exact native_conjugate_endpoint_estimate h hf σ a (initialPlacement hrn) hsn
      y x hweight rfl
  · have hz : normalizedEntry G h a y x = 0 := by
      apply Subtype.ext
      exact library_preservesWeight (vacuumNormalizedLibrary_conservesNumber h) a y x hweight
    simp [hz]

/-- Every nonzero vacuum-normalized native coefficient is a root of unity. -/
theorem normalized_native_positive_power_eq_one {G : GateLibrary}
    (h : LibraryConservesNumber G) (hf : AllWidthsProjectivelyFinite G)
    (a : Fin G.size) (y x : Bits (G.arity a))
    (hz : (vacuumNormalizedLibrary G h).matrix a y x ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ((vacuumNormalizedLibrary G h).matrix a y x) ^ m = 1 :=
  normalizedEntry_pow_eq_one_of_conjugate_bound h hf
    (allNormalizedConjugatesBounded h hf) a y x hz

/-- Source `tensor:conservation-number`, on the ORIGINAL native library.
Only its stated conservation and projective-finiteness hypotheses remain. -/
theorem conserving_native_monomial {G : GateLibrary}
    (h : LibraryConservesNumber G) (hf : AllWidthsProjectivelyFinite G)
    (a : Fin G.size) : IsMonomialUnitary (G.matrix a) :=
  native_monomial_of_conjugate_bounds h hf (allNormalizedConjugatesBounded h hf) a

/-- One common identity frame works for the whole original conserving
library, including the empty library and zero-arity gates. -/
theorem conserving_common_identity_frame {G : GateLibrary}
    (h : LibraryConservesNumber G) (hf : AllWidthsProjectivelyFinite G) :
    SatisfiesMonomialCondition G :=
  common_identity_frame_of_conjugate_bounds h hf (allNormalizedConjugatesBounded h hf)

end

end AdditiveDichotomyRebuild.ConservingGaloisBounds
