import AdditiveDichotomyRebuild.ProjectiveTower

/-!
# Finite extensions by wire permutations and their removal from circuits

Wire permutations normalize the native subgroup. The enlarged group
is the product of these two subgroups, so adjoining wire permutations
preserves finiteness in the quotient by ambient scalar matrices used in
`ProjectiveTower`.

A forward circuit with wire permutations can be written as a forward
native circuit followed by a single output permutation. Relabeling the
placements preserves the ordered list of native gate labels.
-/

namespace AdditiveDichotomyRebuild.ProjectiveFiniteExtension

open GateSemantics ProjectiveTower

noncomputable section

/-! ## A finite subgroup extension, with explicit product witnesses -/

section NormalizedProduct

variable {A : Type*} [Group A]

/-- `K` acts on `H` by the actual ambient conjugation, rather than by an
unidentified abstract action. Applying the condition to inverses gives equality
of each conjugate subgroup with `H`. -/
def Normalizes (H K : Subgroup A) : Prop :=
  ∀ ⦃k : A⦄, k ∈ K → ∀ ⦃h : A⦄, h ∈ H → k * h * k⁻¹ ∈ H

/-- Under normalization, the set of literal products `h * k` is a subgroup. -/
def normalizedProductSubgroup (H K : Subgroup A) (hnorm : Normalizes H K) :
    Subgroup A where
  carrier := {x | ∃ h ∈ H, ∃ k ∈ K, h * k = x}
  one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
  mul_mem' := by
    rintro x y ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
    refine ⟨h₁ * (k₁ * h₂ * k₁⁻¹), H.mul_mem hh₁ (hnorm hk₁ hh₂),
      k₁ * k₂, K.mul_mem hk₁ hk₂, ?_⟩
    group
  inv_mem' := by
    rintro x ⟨h, hh, k, hk, rfl⟩
    refine ⟨k⁻¹ * h⁻¹ * k, ?_, k⁻¹, K.inv_mem hk, ?_⟩
    · simpa only [inv_inv] using hnorm (K.inv_mem hk) (H.inv_mem hh)
    · group

theorem left_le_normalizedProductSubgroup (H K : Subgroup A)
    (hnorm : Normalizes H K) : H ≤ normalizedProductSubgroup H K hnorm := by
  intro h hh
  exact ⟨h, hh, 1, K.one_mem, mul_one h⟩

theorem right_le_normalizedProductSubgroup (H K : Subgroup A)
    (hnorm : Normalizes H K) : K ≤ normalizedProductSubgroup H K hnorm := by
  intro k hk
  exact ⟨1, H.one_mem, k, hk, one_mul k⟩

/-- This equality identifies the generated extension with the literal product
set, so its finiteness does not rely on an assumed finite-index theorem. -/
theorem normalizedProductSubgroup_eq_sup (H K : Subgroup A)
    (hnorm : Normalizes H K) : normalizedProductSubgroup H K hnorm = H ⊔ K := by
  apply le_antisymm
  · rintro x ⟨h, hh, k, hk, rfl⟩
    exact (H ⊔ K).mul_mem
      ((show H ≤ H ⊔ K from le_sup_left) hh)
      ((show K ≤ H ⊔ K from le_sup_right) hk)
  · exact sup_le (left_le_normalizedProductSubgroup H K hnorm)
      (right_le_normalizedProductSubgroup H K hnorm)

/-- The map from `H × K` onto the extension is explicit and need not be
injective. No uniqueness of the factorization is asserted. -/
theorem normalizedProductSubgroup_finite (H K : Subgroup A)
    (hnorm : Normalizes H K) [Finite H] [Finite K] :
    Finite (normalizedProductSubgroup H K hnorm) := by
  let f : H × K → normalizedProductSubgroup H K hnorm := fun p =>
    ⟨p.1.1 * p.2.1, ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
  apply Finite.of_surjective f
  intro x
  rcases x.property with ⟨h, hh, k, hk, hprod⟩
  refine ⟨(⟨h, hh⟩, ⟨k, hk⟩), ?_⟩
  apply Subtype.ext
  exact hprod

theorem subgroup_finite_of_le {H K : Subgroup A} (hle : H ≤ K)
    (hK : Finite K) : Finite H := by
  letI : Finite K := hK
  apply Finite.of_injective (fun h : H => (⟨h.1, hle h.2⟩ : K))
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun x : K => (x : A)) hab

theorem finite_sup_iff_left (H K : Subgroup A)
    (hnorm : Normalizes H K) [Finite K] : Finite ↥(H ⊔ K) ↔ Finite H := by
  constructor
  · exact subgroup_finite_of_le (show H ≤ H ⊔ K from le_sup_left)
  · intro hH
    letI : Finite H := hH
    rw [← normalizedProductSubgroup_eq_sup H K hnorm]
    exact normalizedProductSubgroup_finite H K hnorm

end NormalizedProduct

/-! ## The actual ordinary and projective permutation subgroups -/

def physicalPermutationSubgroup (n : ℕ) : Subgroup (AmbientGroup n) :=
  (physicalPermutationHom n).range

theorem physicalPermutation_normalizes_native (G : GateLibrary) (n : ℕ) :
    Normalizes (nativeWidthGroup G n) (physicalPermutationSubgroup n) := by
  rintro k ⟨σ, rfl⟩ u hu
  exact conjugate_nativeWidthGroup_mem σ hu

theorem widthGroup_eq_sup (G : GateLibrary) (n : ℕ) :
    widthGroup G n = nativeWidthGroup G n ⊔ physicalPermutationSubgroup n := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro u hu
    rcases hu with hu | hu
    · exact (show nativeWidthGroup G n ≤
        nativeWidthGroup G n ⊔ physicalPermutationSubgroup n from le_sup_left)
        (Subgroup.subset_closure hu)
    · exact (show physicalPermutationSubgroup n ≤
        nativeWidthGroup G n ⊔ physicalPermutationSubgroup n from le_sup_right) hu
  · apply sup_le (nativeWidthGroup_le_widthGroup G n)
    rintro u ⟨σ, rfl⟩
    exact physicalPermutation_mem_widthGroup G σ

/-- Every ordinary augmented group element is a native group element times
one physical permutation. Native group membership still permits inverses. -/
theorem mem_widthGroup_iff_native_mul_permutation (G : GateLibrary) (n : ℕ)
    (u : AmbientGroup n) :
    u ∈ widthGroup G n ↔
      ∃ v ∈ nativeWidthGroup G n, ∃ σ : Equiv.Perm (Fin n),
        v * physicalPermutationHom n σ = u := by
  rw [widthGroup_eq_sup,
    ← normalizedProductSubgroup_eq_sup _ _ (physicalPermutation_normalizes_native G n)]
  constructor
  · rintro ⟨v, hv, k, ⟨σ, rfl⟩, hprod⟩
    exact ⟨v, hv, σ, hprod⟩
  · rintro ⟨v, hv, σ, hprod⟩
    exact ⟨v, hv, physicalPermutationHom n σ, ⟨σ, rfl⟩, hprod⟩

def projectivePermutationHom (n : ℕ) :
    Equiv.Perm (Fin n) →* ProjectiveAmbientGroup n :=
  (projectivize n).comp (physicalPermutationHom n)

def projectivePermutationSubgroup (n : ℕ) : Subgroup (ProjectiveAmbientGroup n) :=
  (projectivePermutationHom n).range

/-- Only the finite physical-wire permutation image is used; the ambient
projective group is neither finite nor assumed to have a finite scalar lift. -/
theorem projectivePermutationSubgroup_finite (n : ℕ) :
    Finite (projectivePermutationSubgroup n) := by
  let f : Equiv.Perm (Fin n) → projectivePermutationSubgroup n := fun σ =>
    ⟨projectivePermutationHom n σ, ⟨σ, rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨u, σ, rfl⟩
  exact ⟨σ, rfl⟩

theorem projectivePermutation_normalizes_native (G : GateLibrary) (n : ℕ) :
    Normalizes (nativeProjectiveWidthGroup G n) (projectivePermutationSubgroup n) := by
  rintro k ⟨σ, rfl⟩ q ⟨u, hu, rfl⟩
  refine ⟨physicalPermutationHom n σ * u * (physicalPermutationHom n σ)⁻¹,
    conjugate_nativeWidthGroup_mem σ hu, ?_⟩
  simp only [projectivePermutationHom, MonoidHom.comp_apply, map_mul, map_inv]

theorem nativeProjectiveWidthGroup_le_projectiveWidthGroup (G : GateLibrary) (n : ℕ) :
    nativeProjectiveWidthGroup G n ≤ projectiveWidthGroup G n := by
  rintro q ⟨u, hu, rfl⟩
  exact ⟨u, nativeWidthGroup_le_widthGroup G n hu, rfl⟩

theorem projectiveWidthGroup_eq_sup (G : GateLibrary) (n : ℕ) :
    projectiveWidthGroup G n =
      nativeProjectiveWidthGroup G n ⊔ projectivePermutationSubgroup n := by
  apply le_antisymm
  · have hle : widthGroup G n ≤
        (nativeProjectiveWidthGroup G n ⊔ projectivePermutationSubgroup n).comap
          (projectivize n) := by
      apply (Subgroup.closure_le _).mpr
      rintro u (⟨a, rfl⟩ | ⟨σ, rfl⟩)
      · change projectivize n (nativeGateUnit a) ∈
          nativeProjectiveWidthGroup G n ⊔ projectivePermutationSubgroup n
        apply (show nativeProjectiveWidthGroup G n ≤
          nativeProjectiveWidthGroup G n ⊔ projectivePermutationSubgroup n from le_sup_left)
        exact ⟨nativeGateUnit a, nativeGateUnit_mem_nativeWidthGroup a, rfl⟩
      · change projectivize n (physicalPermutationHom n σ) ∈
          nativeProjectiveWidthGroup G n ⊔ projectivePermutationSubgroup n
        apply (show projectivePermutationSubgroup n ≤
          nativeProjectiveWidthGroup G n ⊔ projectivePermutationSubgroup n from le_sup_right)
        exact ⟨σ, rfl⟩
    rintro q ⟨u, hu, rfl⟩
    exact hle hu
  · apply sup_le (nativeProjectiveWidthGroup_le_projectiveWidthGroup G n)
    rintro q ⟨σ, rfl⟩
    exact ⟨physicalPermutationHom n σ, physicalPermutation_mem_widthGroup G σ, rfl⟩

/-- The actual projective extension is the image of the product of its native
projective subgroup and the finite physical-permutation subgroup. -/
theorem mem_projectiveWidthGroup_iff_native_mul_permutation
    (G : GateLibrary) (n : ℕ) (q : ProjectiveAmbientGroup n) :
    q ∈ projectiveWidthGroup G n ↔
      ∃ h ∈ nativeProjectiveWidthGroup G n, ∃ σ : Equiv.Perm (Fin n),
        h * projectivePermutationHom n σ = q := by
  rw [projectiveWidthGroup_eq_sup,
    ← normalizedProductSubgroup_eq_sup _ _ (projectivePermutation_normalizes_native G n)]
  constructor
  · rintro ⟨h, hh, k, ⟨σ, rfl⟩, hprod⟩
    exact ⟨h, hh, σ, hprod⟩
  · rintro ⟨h, hh, σ, hprod⟩
    exact ⟨h, hh, projectivePermutationHom n σ, ⟨σ, rfl⟩, hprod⟩

/-- Adjoining physical wire permutations preserves finiteness of the actual
projective image at each fixed width, including width zero. -/
theorem projectiveWidthGroup_finite_iff_native (G : GateLibrary) (n : ℕ) :
    Finite (projectiveWidthGroup G n) ↔ Finite (nativeProjectiveWidthGroup G n) := by
  letI : Finite (projectivePermutationSubgroup n) := projectivePermutationSubgroup_finite n
  rw [projectiveWidthGroup_eq_sup]
  exact finite_sup_iff_left _ _ (projectivePermutation_normalizes_native G n)

theorem nativeProjectiveWidthGroup_finite_iff_augmented (G : GateLibrary) (n : ℕ) :
    Finite (nativeProjectiveWidthGroup G n) ↔ Finite (projectiveWidthGroup G n) :=
  (projectiveWidthGroup_finite_iff_native G n).symm

def HasInfiniteNativeProjectiveWidth (G : GateLibrary) : Prop :=
  ∃ n : ℕ, ¬ Finite (nativeProjectiveWidthGroup G n)

theorem hasInfiniteProjectiveWidth_iff_native (G : GateLibrary) :
    HasInfiniteProjectiveWidth G ↔ HasInfiniteNativeProjectiveWidth G := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun h => hn ((projectiveWidthGroup_finite_iff_native G n).mpr h)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, fun h => hn ((projectiveWidthGroup_finite_iff_native G n).mp h)⟩

theorem allWidthsProjectivelyFinite_iff_native (G : GateLibrary) :
    AllWidthsProjectivelyFinite G ↔ ∀ n : ℕ, Finite (nativeProjectiveWidthGroup G n) := by
  constructor
  · intro h n
    exact (projectiveWidthGroup_finite_iff_native G n).mp (h n)
  · intro h n
    exact (projectiveWidthGroup_finite_iff_native G n).mpr (h n)

/-! ## Exact removal from positive, chronological circuit words -/

def relabelCircuit {G : GateLibrary} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (c : Circuit G n) : Circuit G n :=
  c.map (relabelApplication σ)

theorem circuitUnit_relabel {G : GateLibrary} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (c : Circuit G n) :
    circuitUnit (relabelCircuit σ c) =
      physicalPermutationHom n σ * circuitUnit c * (physicalPermutationHom n σ)⁻¹ := by
  induction c with
  | nil => simp [relabelCircuit]
  | cons a c ih =>
      simp only [relabelCircuit, List.map_cons, circuitUnit_cons]
      change circuitUnit (relabelCircuit σ c) * nativeGateUnit (relabelApplication σ a) =
        physicalPermutationHom n σ * (circuitUnit c * nativeGateUnit a) *
          (physicalPermutationHom n σ)⁻¹
      rw [ih, ← nativeGateUnit_conjugate σ a]
      group

/-- A positive augmented word: native gates and physical permutations only.
There is deliberately no constructor for inverses of native gates. -/
inductive AugmentedApplication (G : GateLibrary) (n : ℕ) where
  | native : GateApplication G n → AugmentedApplication G n
  | wire : Equiv.Perm (Fin n) → AugmentedApplication G n

abbrev AugmentedCircuit (G : GateLibrary) (n : ℕ) := List (AugmentedApplication G n)

def AugmentedApplication.unit {G : GateLibrary} {n : ℕ} :
    AugmentedApplication G n → AmbientGroup n
  | .native a => nativeGateUnit a
  | .wire σ => physicalPermutationHom n σ

/-- As with `evaluate`, the list head acts first. -/
def augmentedCircuitUnit {G : GateLibrary} {n : ℕ} :
    AugmentedCircuit G n → AmbientGroup n
  | [] => 1
  | a :: c => augmentedCircuitUnit c * a.unit

def augmentedEvaluate {G : GateLibrary} {n : ℕ}
    (c : AugmentedCircuit G n) : QubitMatrix n :=
  (augmentedCircuitUnit c : QubitMatrix n)

/-- Pull each physical permutation to the final output. When the earliest
operation is `τ`, all following native placements are relabeled by `τ⁻¹`.
The pair contains the remaining positive native word and the final permutation.
This terminating list transformation is not a formal bit-cost compiler bound. -/
def erasePermutations {G : GateLibrary} {n : ℕ} :
    AugmentedCircuit G n → Circuit G n × Equiv.Perm (Fin n)
  | [] => ([], 1)
  | .native a :: c =>
      let r := erasePermutations c
      (a :: r.1, r.2)
  | .wire τ :: c =>
      let r := erasePermutations c
      (relabelCircuit τ⁻¹ r.1, r.2 * τ)

/-- Literal matrix-unit equality, before projectivization: no scalar error,
approximation, new gate, native inverse, or postselection is introduced. -/
theorem erasePermutations_correct {G : GateLibrary} {n : ℕ}
    (c : AugmentedCircuit G n) :
    augmentedCircuitUnit c = physicalPermutationHom n (erasePermutations c).2 *
      circuitUnit (erasePermutations c).1 := by
  induction c with
  | nil => simp [augmentedCircuitUnit, erasePermutations]
  | cons a c ih =>
      cases a with
      | native a =>
          simp only [augmentedCircuitUnit, AugmentedApplication.unit, erasePermutations,
            circuitUnit_cons]
          rw [ih, mul_assoc]
      | wire τ =>
          change augmentedCircuitUnit c * physicalPermutationHom n τ =
            physicalPermutationHom n ((erasePermutations c).2 * τ) *
              circuitUnit (relabelCircuit τ⁻¹ (erasePermutations c).1)
          rw [ih, circuitUnit_relabel, map_mul, map_inv]
          group

theorem erasePermutations_matrix {G : GateLibrary} {n : ℕ}
    (c : AugmentedCircuit G n) :
    augmentedEvaluate c = physicalPermutation (erasePermutations c).2 *
      evaluate (erasePermutations c).1 := by
  exact congrArg (fun u : AmbientGroup n => (u : QubitMatrix n))
    (erasePermutations_correct c)

/-- The complete input is unchanged; only the complete output is reindexed.
This is equality of the unnormalized complex amplitudes themselves. -/
theorem erasePermutations_amplitude {G : GateLibrary} {n : ℕ}
    (c : AugmentedCircuit G n) (x y : Bits n) :
    augmentedEvaluate c y x = amplitude (erasePermutations c).1 x
      ((wireAction (erasePermutations c).2).symm y) := by
  rw [erasePermutations_matrix, physicalPermutation_left_apply]
  rfl

theorem erasePermutations_modulus {G : GateLibrary} {n : ℕ}
    (c : AugmentedCircuit G n) (x y : Bits n) :
    ‖augmentedEvaluate c y x‖ = modulus (erasePermutations c).1 x
      ((wireAction (erasePermutations c).2).symm y) := by
  rw [erasePermutations_amplitude]
  rfl

theorem erasePermutations_probability {G : GateLibrary} {n : ℕ}
    (c : AugmentedCircuit G n) (x y : Bits n) :
    ‖augmentedEvaluate c y x‖ ^ 2 = probability (erasePermutations c).1 x
      ((wireAction (erasePermutations c).2).symm y) := by
  rw [erasePermutations_modulus]
  rfl

def nativeGateCount {G : GateLibrary} {n : ℕ} : AugmentedCircuit G n → ℕ
  | [] => 0
  | .native _ :: c => nativeGateCount c + 1
  | .wire _ :: c => nativeGateCount c

/-- The rewrite does not increase, duplicate, or delete native gate occurrences. -/
theorem erasePermutations_length {G : GateLibrary} {n : ℕ}
    (c : AugmentedCircuit G n) : (erasePermutations c).1.length = nativeGateCount c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
      cases a <;> simp [erasePermutations, nativeGateCount, relabelCircuit, ih]

def nativeGateLabels {G : GateLibrary} {n : ℕ} :
    AugmentedCircuit G n → List (Fin G.size)
  | [] => []
  | .native a :: c => a.gate :: nativeGateLabels c
  | .wire _ :: c => nativeGateLabels c

theorem relabelCircuit_gateLabels {G : GateLibrary} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (c : Circuit G n) :
    (relabelCircuit σ c).map (fun a => a.gate) = c.map (fun a => a.gate) := by
  simp only [relabelCircuit, List.map_map]
  rfl

/-- In addition to preserving the number of gates, the rewrite preserves
their native library labels and chronological order exactly. Only placements
are changed. -/
theorem erasePermutations_gateLabels {G : GateLibrary} {n : ℕ}
    (c : AugmentedCircuit G n) :
    (erasePermutations c).1.map (fun a => a.gate) = nativeGateLabels c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
      cases a with
      | native a => simp [erasePermutations, nativeGateLabels, ih]
      | wire τ =>
          change (relabelCircuit τ⁻¹ (erasePermutations c).1).map (fun a => a.gate) =
            nativeGateLabels c
          rw [relabelCircuit_gateLabels, ih]

end

end AdditiveDichotomyRebuild.ProjectiveFiniteExtension
