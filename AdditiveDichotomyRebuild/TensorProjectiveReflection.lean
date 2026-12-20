import AdditiveDichotomyRebuild.TensorSquarePlacement

/-!
# Tensor squares and projective width groups

A nonzero matrix entry recovers proportionality of two matrices from
proportionality of their tensor squares. This gives an injective map on
projective classes modulo scalar matrices.

Synchronizing gate placements and wire permutations embeds the projective
width group at width `n` into that of `tensorSquareLibrary` at width `n + n`.
Together with the inclusion at equal widths, this gives equivalence of
projective finiteness at all widths. The basis `Fin n → Fin 2` includes
the single empty string at width zero.
-/

namespace AdditiveDichotomyRebuild.TensorProjectiveReflection

open GateSemantics TensorMonomialReflection TensorFrameReflection
open ProjectiveTower TensorSquarePlacement

noncomputable section

/-! ## Contract one nonzero coordinate; do not assume projective faithfulness -/

/-- Proportional nonzero tensor squares have proportional factors. The scalar
of proportionality of the squares is itself proved nonzero, and equals the
square of the factor scalar. No finite or nonempty index assumptions occur.
The conclusion also proves that `B` cannot be zero. -/
theorem exists_nonzero_smul_eq_of_tensorSquare_eq_smul
    {ι κ : Type*} {A B : Matrix ι κ ℂ} (hA : A ≠ 0) {c : ℂ}
    (h : tensorSquare A = c • tensorSquare B) :
    ∃ z : ℂ, z ≠ 0 ∧ A = z • B ∧ z * z = c := by
  classical
  have hex : ∃ i j, A i j ≠ 0 := by
    by_contra hn
    apply hA
    ext i j
    by_contra hij
    exact hn ⟨i, j, hij⟩
  obtain ⟨i₀, j₀, ha⟩ := hex
  have hentry (i : ι) (j : κ) :
      A i j * A i₀ j₀ = c * (B i j * B i₀ j₀) :=
    congrFun (congrFun h (i, i₀)) (j, j₀)
  have hdiag := hentry i₀ j₀
  have hc : c ≠ 0 := by
    intro hc
    have hz : A i₀ j₀ * A i₀ j₀ = 0 := by simpa [hc] using hdiag
    exact mul_ne_zero ha ha hz
  have hb : B i₀ j₀ ≠ 0 := by
    intro hb
    have hz : A i₀ j₀ * A i₀ j₀ = 0 := by simpa [hb] using hdiag
    exact mul_ne_zero ha ha hz
  let z : ℂ := c * B i₀ j₀ / A i₀ j₀
  have hz : z ≠ 0 := div_ne_zero (mul_ne_zero hc hb) ha
  have heq : A = z • B := by
    ext i j
    change A i j = z * B i j
    apply (mul_right_cancel₀ ha)
    calc
      A i j * A i₀ j₀ = c * (B i j * B i₀ j₀) := hentry i j
      _ = (z * B i j) * A i₀ j₀ := by
        dsimp [z]
        field_simp [ha] <;> ring
  refine ⟨z, hz, heq, ?_⟩
  have heq₀ : A i₀ j₀ = z * B i₀ j₀ := congrFun (congrFun heq i₀) j₀
  apply (mul_right_cancel₀ (mul_ne_zero hb hb))
  calc
    (z * z) * (B i₀ j₀ * B i₀ j₀) =
        (z * B i₀ j₀) * (z * B i₀ j₀) := by ring
    _ = A i₀ j₀ * A i₀ j₀ := by rw [← heq₀]
    _ = c * (B i₀ j₀ * B i₀ j₀) := hdiag

/-- If `A ≠ 0` and `tensorSquareQubits A = c • tensorSquareQubits B`, then
`A = z • B` for some nonzero `z` with `z * z = c`. The map `joinBits`
identifies the two consecutive qubit blocks with the product basis. -/
theorem exists_nonzero_smul_eq_of_tensorSquareQubits_eq_smul
    {n : ℕ} {A B : QubitMatrix n} (hA : A ≠ 0) {c : ℂ}
    (h : tensorSquareQubits A = c • tensorSquareQubits B) :
    ∃ z : ℂ, z ≠ 0 ∧ A = z • B ∧ z * z = c := by
  apply exists_nonzero_smul_eq_of_tensorSquare_eq_smul hA
  ext p q
  have he := congrFun (congrFun h (joinBits p)) (joinBits q)
  change tensorSquare A (splitBits (joinBits p)) (splitBits (joinBits q)) =
    c * tensorSquare B (splitBits (joinBits p)) (splitBits (joinBits q)) at he
  simpa only [splitBits_joinBits, Matrix.smul_apply, smul_eq_mul] using he

/-- Exact scalar covariance, with the correct square of the scalar. -/
theorem tensorSquareQubits_smul {n : ℕ} (z : ℂ) (A : QubitMatrix n) :
    tensorSquareQubits (z • A) = (z * z) • tensorSquareQubits A := by
  ext y x
  change
    (z * A (splitBits y).1 (splitBits x).1) *
        (z * A (splitBits y).2 (splitBits x).2) =
      (z * z) * (A (splitBits y).1 (splitBits x).1 *
        A (splitBits y).2 (splitBits x).2)
  ring

/-! ## A genuine diagonal tensor homomorphism on matrix units -/

def tensorSquareMatrixHom (n : ℕ) : QubitMatrix n →* QubitMatrix (n + n) where
  toFun := tensorSquareQubits
  map_one' := tensorSquareQubits_one n
  map_mul' := tensorSquareQubits_mul

/-- Both inverse identities are obtained by tensoring the identities of the
input unit. No unitarity hypothesis is required for this ambient GL map. -/
def tensorSquareUnitHom (n : ℕ) : AmbientGroup n →* AmbientGroup (n + n) where
  toFun u :=
    { val := tensorSquareQubits (u : QubitMatrix n)
      inv := tensorSquareQubits ((u⁻¹ : AmbientGroup n) : QubitMatrix n)
      val_inv := by
        rw [← tensorSquareQubits_mul]
        simpa using tensorSquareQubits_one n
      inv_val := by
        rw [← tensorSquareQubits_mul]
        simpa using tensorSquareQubits_one n }
  map_one' := by
    apply Units.ext
    exact tensorSquareQubits_one n
  map_mul' u v := by
    apply Units.ext
    exact tensorSquareQubits_mul _ _

@[simp] theorem tensorSquareUnitHom_val {n : ℕ} (u : AmbientGroup n) :
    (tensorSquareUnitHom n u : QubitMatrix (n + n)) =
      tensorSquareQubits (u : QubitMatrix n) := rfl

/-- `Bits 0` has one element. This entry argument consequently excludes the
zero matrix even at width zero; an empty matrix index was not substituted. -/
theorem ambientUnit_ne_zero {n : ℕ} (u : AmbientGroup n) :
    (u : QubitMatrix n) ≠ 0 := by
  intro hu
  have heq : (1 : QubitMatrix n) = 0 := by
    calc
      (1 : QubitMatrix n) =
          (u : QubitMatrix n) * ((u⁻¹ : AmbientGroup n) : QubitMatrix n) := by simp
      _ = 0 := by rw [hu, zero_mul]
  have hentry := congrFun (congrFun heq (fun _ => 0)) (fun _ => 0)
  have hcomplex : (1 : ℂ) = 0 := by simpa using hentry
  exact one_ne_zero hcomplex

@[simp] theorem tensorSquareUnitHom_scalarUnit (n : ℕ) (z : ℂˣ) :
    tensorSquareUnitHom n (scalarUnit n z) = scalarUnit (n + n) (z * z) := by
  apply Units.ext
  change tensorSquareQubits ((z : ℂ) • (1 : QubitMatrix n)) =
    ((z * z : ℂˣ) : ℂ) • (1 : QubitMatrix (n + n))
  rw [tensorSquareQubits_smul, tensorSquareQubits_one]
  rfl

/-- The scalar kernel is reflected by the actual tensor map. This is the
entry-level justification of projective injectivity, not its assumption. -/
theorem tensorSquareUnitHom_mem_scalarSubgroup_iff {n : ℕ} (u : AmbientGroup n) :
    tensorSquareUnitHom n u ∈ scalarSubgroup (n + n) ↔ u ∈ scalarSubgroup n := by
  constructor
  · intro hu
    obtain ⟨c, hc⟩ := (mem_scalarSubgroup_iff _).mp hu
    have hsq : tensorSquareQubits (u : QubitMatrix n) =
        (c : ℂ) • tensorSquareQubits (1 : QubitMatrix n) := by
      simpa only [tensorSquareQubits_one, tensorSquareUnitHom_val] using hc
    obtain ⟨z, hz, heq, _⟩ :=
      exists_nonzero_smul_eq_of_tensorSquareQubits_eq_smul (ambientUnit_ne_zero u) hsq
    exact (mem_scalarSubgroup_iff u).mpr ⟨Units.mk0 z hz, heq⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z * z, (tensorSquareUnitHom_scalarUnit n z).symm⟩


/-! ## The induced map modulo the ambient scalar subgroup -/

theorem scalarSubgroup_le_comap_tensorSquareUnitHom (n : ℕ) :
    scalarSubgroup n ≤ (scalarSubgroup (n + n)).comap (tensorSquareUnitHom n) := by
  intro u hu
  exact (tensorSquareUnitHom_mem_scalarSubgroup_iff u).mpr hu

def tensorSquareProjectiveHom (n : ℕ) :
    ProjectiveAmbientGroup n →* ProjectiveAmbientGroup (n + n) :=
  QuotientGroup.map (scalarSubgroup n) (scalarSubgroup (n + n))
    (tensorSquareUnitHom n) (scalarSubgroup_le_comap_tensorSquareUnitHom n)

@[simp] theorem tensorSquareProjectiveHom_projectivize {n : ℕ} (u : AmbientGroup n) :
    tensorSquareProjectiveHom n (projectivize n u) =
      projectivize (n + n) (tensorSquareUnitHom n u) := rfl

/-- Injectivity is a consequence of the coordinate reflection theorem.
The ambient matrix-unit tensor map itself is not injective: `u` and `-u`
have identical squares. The scalar quotient is essential. -/
theorem tensorSquareProjectiveHom_injective (n : ℕ) :
    Function.Injective (tensorSquareProjectiveHom n) := by
  apply (injective_iff_map_eq_one (tensorSquareProjectiveHom n)).mpr
  intro q hq
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup n) q
  change projectivize (n + n) (tensorSquareUnitHom n u) = 1 at hq
  apply (projectivize_eq_one_iff u).mpr
  apply (mem_scalarSubgroup_iff u).mp
  apply (tensorSquareUnitHom_mem_scalarSubgroup_iff u).mp
  exact (mem_scalarSubgroup_iff _).mpr ((projectivize_eq_one_iff _).mp hq)


/-! ## Synchronize one ordered placement on the two actual wire blocks -/

/-- This small embedding duplicates the port map without changing either
copy's order. It is not an arbitrary equivalence of basis cardinalities. -/
def sumEmbedding {α β : Type*} (p : α ↪ β) : α ⊕ α ↪ β ⊕ β where
  toFun := Sum.map p p
  inj' := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (p.injective (Sum.inl.inj hab))
        | inr b => cases hab
    | inr a =>
        cases b with
        | inl b => cases hab
        | inr b => exact congrArg Sum.inr (p.injective (Sum.inr.inj hab))

/-- Port `i` in the first copy occupies wire `p i` in the first register;
port `i` in the second copy occupies wire `p i` in the second register. -/
def synchronizePlacement {k n : ℕ} (p : Placement k n) :
    Placement (k + k) (n + n) :=
  ((blockIndexEquiv k k).symm.toEmbedding.trans (sumEmbedding p)).trans
    (blockIndexEquiv n n).toEmbedding

@[simp] theorem synchronizePlacement_leftIndex {k n : ℕ}
    (p : Placement k n) (i : Fin k) :
    synchronizePlacement p (leftIndex i) = leftIndex (p i) := by
  change joinIndex (Sum.map p p (splitIndex (leftIndex i))) = _
  rw [splitIndex_leftIndex]
  rfl

@[simp] theorem synchronizePlacement_rightIndex {k n : ℕ}
    (p : Placement k n) (i : Fin k) :
    synchronizePlacement p (rightIndex i) = rightIndex (p i) := by
  change joinIndex (Sum.map p p (splitIndex (rightIndex i))) = _
  rw [splitIndex_rightIndex]
  rfl

theorem mem_range_synchronizePlacement_leftIndex {k n : ℕ}
    (p : Placement k n) (w : Fin n) :
    leftIndex (m := n) w ∈ Set.range (synchronizePlacement p) ↔
      w ∈ Set.range p := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨s, rfl⟩ := (blockIndexEquiv k k).surjective t
    rcases s with i | i
    · change synchronizePlacement p (leftIndex i) = leftIndex w at ht
      rw [synchronizePlacement_leftIndex] at ht
      have hv := congrArg Fin.val ht
      exact ⟨i, Fin.ext hv⟩
    · change synchronizePlacement p (rightIndex i) = leftIndex w at ht
      rw [synchronizePlacement_rightIndex] at ht
      have hh := congrArg (splitIndex (n := n) (m := n)) ht
      rw [splitIndex_rightIndex, splitIndex_leftIndex] at hh
      cases hh
  · rintro ⟨i, rfl⟩
    exact ⟨leftIndex i, synchronizePlacement_leftIndex p i⟩

theorem mem_range_synchronizePlacement_rightIndex {k n : ℕ}
    (p : Placement k n) (w : Fin n) :
    rightIndex (n := n) w ∈ Set.range (synchronizePlacement p) ↔
      w ∈ Set.range p := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨s, rfl⟩ := (blockIndexEquiv k k).surjective t
    rcases s with i | i
    · change synchronizePlacement p (leftIndex i) = rightIndex w at ht
      rw [synchronizePlacement_leftIndex] at ht
      have hh := congrArg (splitIndex (n := n) (m := n)) ht
      rw [splitIndex_leftIndex, splitIndex_rightIndex] at hh
      cases hh
    · change synchronizePlacement p (rightIndex i) = rightIndex w at ht
      rw [synchronizePlacement_rightIndex] at ht
      refine ⟨i, ?_⟩
      have hh := congrArg (splitIndex (n := n) (m := n)) ht
      simp only [splitIndex_rightIndex] at hh
      exact Sum.inr.inj hh
  · rintro ⟨i, rfl⟩
    exact ⟨rightIndex i, synchronizePlacement_rightIndex p i⟩

/-- Restriction commutes with the literal bit split, in both copies. -/
theorem splitBits_restrict_synchronizePlacement {k n : ℕ}
    (p : Placement k n) (x : Bits (n + n)) :
    splitBits (restrict (synchronizePlacement p) x) =
      (restrict p (splitBits x).1, restrict p (splitBits x).2) := by
  apply Prod.ext
  · funext i
    change x (synchronizePlacement p (leftIndex i)) = x (leftIndex (p i))
    rw [synchronizePlacement_leftIndex]
  · funext i
    change x (synchronizePlacement p (rightIndex i)) = x (rightIndex (p i))
    rw [synchronizePlacement_rightIndex]

/-- Untouched-wire agreement is imposed separately in the two registers.
This also handles empty native port lists and the zero-wire register. -/
theorem agreeOff_synchronizePlacement_iff {k n : ℕ}
    (p : Placement k n) (y x : Bits (n + n)) :
    AgreeOff (synchronizePlacement p) y x ↔
      AgreeOff p (splitBits y).1 (splitBits x).1 ∧
      AgreeOff p (splitBits y).2 (splitBits x).2 := by
  constructor
  · intro h
    constructor
    · intro w hw
      exact h (leftIndex w) (fun hh => hw
        ((mem_range_synchronizePlacement_leftIndex p w).mp hh))
    · intro w hw
      exact h (rightIndex w) (fun hh => hw
        ((mem_range_synchronizePlacement_rightIndex p w).mp hh))
  · rintro ⟨hl, hr⟩ w hw
    obtain ⟨s, rfl⟩ := (blockIndexEquiv n n).surjective w
    rcases s with w | w
    · exact hl w (fun hh => hw
        ((mem_range_synchronizePlacement_leftIndex p w).mpr hh))
    · exact hr w (fun hh => hw
        ((mem_range_synchronizePlacement_rightIndex p w).mpr hh))

/-- A synchronized native placement is exactly the diagonal tensor of the
original placed matrix, including all Kronecker deltas on unused wires. -/
theorem tensorSquareQubits_place {k n : ℕ} (p : Placement k n)
    (U : QubitMatrix k) :
    tensorSquareQubits (place p U) =
      place (synchronizePlacement p) (tensorSquareQubits U) := by
  classical
  ext y x
  change
    (if AgreeOff p (splitBits y).1 (splitBits x).1 then
      U (restrict p (splitBits y).1) (restrict p (splitBits x).1) else 0) *
    (if AgreeOff p (splitBits y).2 (splitBits x).2 then
      U (restrict p (splitBits y).2) (restrict p (splitBits x).2) else 0) =
    if AgreeOff (synchronizePlacement p) y x then
      U (splitBits (restrict (synchronizePlacement p) y)).1
          (splitBits (restrict (synchronizePlacement p) x)).1 *
      U (splitBits (restrict (synchronizePlacement p) y)).2
          (splitBits (restrict (synchronizePlacement p) x)).2
    else 0
  rw [agreeOff_synchronizePlacement_iff,
    splitBits_restrict_synchronizePlacement, splitBits_restrict_synchronizePlacement]
  by_cases hl : AgreeOff p (splitBits y).1 (splitBits x).1 <;>
    by_cases hr : AgreeOff p (splitBits y).2 (splitBits x).2 <;> simp [hl, hr]

def synchronizeApplication {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) : GateApplication (tensorSquareLibrary G) (n + n) where
  gate := a.gate
  placement := synchronizePlacement a.placement

@[simp] theorem tensorSquareUnitHom_nativeGateUnit {G : GateLibrary} {n : ℕ}
    (a : GateApplication G n) :
    tensorSquareUnitHom n (nativeGateUnit a) = nativeGateUnit (synchronizeApplication a) := by
  apply Units.ext
  exact tensorSquareQubits_place a.placement (G.matrix a.gate)


/-! ## Physical wire permutations synchronize as physical permutations -/

/-- The same wire permutation acts in each block. No arbitrary permutation
of the exponentially many computational basis vectors is added. -/
def synchronizePermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + n)) where
  toFun := synchronizePlacement σ.toEmbedding
  invFun := synchronizePlacement σ.symm.toEmbedding
  left_inv w := by
    obtain ⟨s, rfl⟩ := (blockIndexEquiv n n).surjective w
    rcases s with i | i
    · change synchronizePlacement σ.symm.toEmbedding
        (synchronizePlacement σ.toEmbedding (leftIndex i)) = leftIndex i
      rw [synchronizePlacement_leftIndex, synchronizePlacement_leftIndex]
      exact congrArg leftIndex (σ.symm_apply_apply i)
    · change synchronizePlacement σ.symm.toEmbedding
        (synchronizePlacement σ.toEmbedding (rightIndex i)) = rightIndex i
      rw [synchronizePlacement_rightIndex, synchronizePlacement_rightIndex]
      exact congrArg rightIndex (σ.symm_apply_apply i)
  right_inv w := by
    obtain ⟨s, rfl⟩ := (blockIndexEquiv n n).surjective w
    rcases s with i | i
    · change synchronizePlacement σ.toEmbedding
        (synchronizePlacement σ.symm.toEmbedding (leftIndex i)) = leftIndex i
      rw [synchronizePlacement_leftIndex, synchronizePlacement_leftIndex]
      exact congrArg leftIndex (σ.apply_symm_apply i)
    · change synchronizePlacement σ.toEmbedding
        (synchronizePlacement σ.symm.toEmbedding (rightIndex i)) = rightIndex i
      rw [synchronizePlacement_rightIndex, synchronizePlacement_rightIndex]
      exact congrArg rightIndex (σ.apply_symm_apply i)

@[simp] theorem synchronizePermutation_leftIndex {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    synchronizePermutation σ (leftIndex i) = leftIndex (σ i) :=
  synchronizePlacement_leftIndex σ.toEmbedding i

@[simp] theorem synchronizePermutation_rightIndex {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    synchronizePermutation σ (rightIndex i) = rightIndex (σ i) :=
  synchronizePlacement_rightIndex σ.toEmbedding i

@[simp] theorem synchronizePermutation_symm_leftIndex {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (synchronizePermutation σ).symm (leftIndex i) = leftIndex (σ.symm i) :=
  synchronizePlacement_leftIndex σ.symm.toEmbedding i

@[simp] theorem synchronizePermutation_symm_rightIndex {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (synchronizePermutation σ).symm (rightIndex i) = rightIndex (σ.symm i) :=
  synchronizePlacement_rightIndex σ.symm.toEmbedding i

theorem splitBits_wireAction_synchronizePermutation {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Bits (n + n)) :
    splitBits (wireAction (synchronizePermutation σ) x) =
      (wireAction σ (splitBits x).1, wireAction σ (splitBits x).2) := by
  apply Prod.ext
  · funext i
    change x ((synchronizePermutation σ).symm (leftIndex i)) =
      x (leftIndex (σ.symm i))
    rw [synchronizePermutation_symm_leftIndex]
  · funext i
    change x ((synchronizePermutation σ).symm (rightIndex i)) =
      x (rightIndex (σ.symm i))
    rw [synchronizePermutation_symm_rightIndex]

theorem eq_wireAction_synchronizePermutation_iff {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (y x : Bits (n + n)) :
    y = wireAction (synchronizePermutation σ) x ↔
      (splitBits y).1 = wireAction σ (splitBits x).1 ∧
      (splitBits y).2 = wireAction σ (splitBits x).2 := by
  constructor
  · intro h
    have hs := congrArg (splitBits (n := n) (m := n)) h
    rw [splitBits_wireAction_synchronizePermutation] at hs
    exact ⟨congrArg Prod.fst hs, congrArg Prod.snd hs⟩
  · rintro ⟨hl, hr⟩
    apply (bitsBlockEquiv n n).injective
    change splitBits y = splitBits (wireAction (synchronizePermutation σ) x)
    rw [splitBits_wireAction_synchronizePermutation]
    exact Prod.ext hl hr

theorem tensorSquareQubits_physicalPermutation {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    tensorSquareQubits (physicalPermutation σ) =
      physicalPermutation (synchronizePermutation σ) := by
  classical
  ext y x
  change
    (if (splitBits y).1 = wireAction σ (splitBits x).1 then (1 : ℂ) else 0) *
    (if (splitBits y).2 = wireAction σ (splitBits x).2 then (1 : ℂ) else 0) =
    if y = wireAction (synchronizePermutation σ) x then 1 else 0
  simp only [eq_wireAction_synchronizePermutation_iff]
  by_cases hl : (splitBits y).1 = wireAction σ (splitBits x).1 <;>
    by_cases hr : (splitBits y).2 = wireAction σ (splitBits x).2 <;> simp [hl, hr]

@[simp] theorem tensorSquareUnitHom_physicalPermutationHom {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    tensorSquareUnitHom n (physicalPermutationHom n σ) =
      physicalPermutationHom (n + n) (synchronizePermutation σ) := by
  apply Units.ext
  exact tensorSquareQubits_physicalPermutation σ

/-! ## Restrict the actual diagonal map to the generated width groups -/

/-- This generator check is proved from synchronized ordered placements and
synchronized physical permutations, rather than supplied as an assumption. -/
theorem widthGroup_le_comap_tensorSquareUnitHom (G : GateLibrary) (n : ℕ) :
    widthGroup G n ≤ (widthGroup (tensorSquareLibrary G) (n + n)).comap
      (tensorSquareUnitHom n) := by
  apply (Subgroup.closure_le _).mpr
  intro u hu
  rcases hu with ⟨a, rfl⟩ | ⟨σ, rfl⟩
  · change tensorSquareUnitHom n (nativeGateUnit a) ∈
      widthGroup (tensorSquareLibrary G) (n + n)
    rw [tensorSquareUnitHom_nativeGateUnit]
    exact nativeGateUnit_mem_widthGroup _
  · change tensorSquareUnitHom n (physicalPermutationHom n σ) ∈
      widthGroup (tensorSquareLibrary G) (n + n)
    rw [tensorSquareUnitHom_physicalPermutationHom]
    exact physicalPermutation_mem_widthGroup _ _

def tensorSquareWidthHom (G : GateLibrary) (n : ℕ) :
    widthGroup G n →* widthGroup (tensorSquareLibrary G) (n + n) where
  toFun u := ⟨tensorSquareUnitHom n u.1,
    widthGroup_le_comap_tensorSquareUnitHom G n u.2⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (tensorSquareUnitHom n)
  map_mul' u v := by
    apply Subtype.ext
    exact map_mul (tensorSquareUnitHom n) u.1 v.1

theorem tensorSquareProjectiveHom_mem_widthGroup {G : GateLibrary} {n : ℕ}
    {q : ProjectiveAmbientGroup n} (hq : q ∈ projectiveWidthGroup G n) :
    tensorSquareProjectiveHom n q ∈
      projectiveWidthGroup (tensorSquareLibrary G) (n + n) := by
  rcases hq with ⟨u, hu, rfl⟩
  rw [tensorSquareProjectiveHom_projectivize]
  exact projectivize_mem_widthGroup (widthGroup_le_comap_tensorSquareUnitHom G n hu)

/-- The manuscript's width-n to width-(2n) projective embedding, for the
square case, as an explicit group homomorphism with proved injectivity. -/
def tensorSquareProjectiveWidthHom (G : GateLibrary) (n : ℕ) :
    projectiveWidthGroup G n →*
      projectiveWidthGroup (tensorSquareLibrary G) (n + n) where
  toFun q := ⟨tensorSquareProjectiveHom n q.1,
    tensorSquareProjectiveHom_mem_widthGroup q.2⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (tensorSquareProjectiveHom n)
  map_mul' q r := by
    apply Subtype.ext
    exact map_mul (tensorSquareProjectiveHom n) q.1 r.1

theorem tensorSquareProjectiveWidthHom_injective (G : GateLibrary) (n : ℕ) :
    Function.Injective (tensorSquareProjectiveWidthHom G n) := by
  intro q r hqr
  apply Subtype.ext
  apply tensorSquareProjectiveHom_injective n
  exact congrArg Subtype.val hqr

theorem projectiveWidthGroup_finite_of_tensorSquareLibrary
    (G : GateLibrary) (n : ℕ)
    (h : Finite (projectiveWidthGroup (tensorSquareLibrary G) (n + n))) :
    Finite (projectiveWidthGroup G n) := by
  letI : Finite (projectiveWidthGroup (tensorSquareLibrary G) (n + n)) := h
  exact Finite.of_injective (tensorSquareProjectiveWidthHom G n)
    (tensorSquareProjectiveWidthHom_injective G n)

/-- Both directions are now consequences of literal placement identities.
This theorem includes n=0, empty libraries, and scalar native gates; it has
no fixed-width finite-lift or positive-arity hypothesis. -/
theorem allWidthsProjectivelyFinite_tensorSquareLibrary_iff (G : GateLibrary) :
    AllWidthsProjectivelyFinite (tensorSquareLibrary G) ↔
      AllWidthsProjectivelyFinite G := by
  constructor
  · intro h n
    exact projectiveWidthGroup_finite_of_tensorSquareLibrary G n (h (n + n))
  · exact allWidthsProjectivelyFinite_tensorSquareLibrary

end

end AdditiveDichotomyRebuild.TensorProjectiveReflection
