import AdditiveDichotomyRebuild.PauliTensorCore
import AdditiveDichotomyRebuild.GenericPlacementFrame
import AdditiveDichotomyRebuild.NativeExtraspecialOperatorBasis

/-! # Actual local matrix spaces and intersections of coordinate block algebras

The physical local space is constructed from literal tensor Pauli matrices
with identity factors outside the specified wire set. It is proved equal
to the image of the original ordered-placement map. Its intersections are
computed exactly, and coordinate subspaces in any actual operator basis
remain coordinate after intersection.
-/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLocalAlgebras
open GateSemantics PauliSamplingCoordinates MonomialCircuitEstimator
open TensorFrameReflection TensorMonomialReflection
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section CoordinateSpaces
variable {ι V : Type*} [AddCommGroup V] [Module ℂ V]

def coordinateSpace (b : Module.Basis ι ℂ V) (s : Set ι) : Submodule ℂ V :=
  Submodule.span ℂ (b '' s)

def IsCoordinate (b : Module.Basis ι ℂ V) (W : Submodule ℂ V) : Prop :=
  ∃ s : Set ι, W = coordinateSpace b s

theorem coordinateSpace_iInter (b : Module.Basis ι ℂ V) {α : Sort*} (s : α → Set ι) :
    coordinateSpace b (⋂ a, s a) = ⨅ a, coordinateSpace b (s a) := by
  ext x
  simp only [coordinateSpace, b.mem_span_image, Submodule.mem_iInf]
  exact Set.subset_iInter_iff

theorem isCoordinate_iInf (b : Module.Basis ι ℂ V) {α : Sort*}
    (W : α → Submodule ℂ V) (hW : ∀ a, IsCoordinate b (W a)) :
    IsCoordinate b (⨅ a, W a) := by
  classical
  choose s hs using hW
  refine ⟨⋂ a, s a, ?_⟩
  simp only [hs, coordinateSpace_iInter]

end CoordinateSpaces

/-- The complete physical Pauli basis, with no basis premise. -/
theorem physicalPauli_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (pauli (n := n)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc p
  have he := congrArg (fun A : QubitMatrix n => Matrix.trace (pauli p * A)) hc
  simp only [Matrix.mul_sum, Matrix.trace_sum, mul_smul_comm,
    Matrix.trace_smul, pauli_trace_orthogonal, mul_zero, Matrix.trace_zero] at he
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at he
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (by norm_num))

theorem physicalPauli_span (n : ℕ) :
    Submodule.span ℂ (Set.range (pauli (n := n))) = ⊤ := by
  apply top_unique
  intro A _
  rw [pauli_complete A]
  apply Submodule.sum_mem
  intro p _
  rw [basisMatrix_eq_scale_pauli]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨p, rfl⟩

def physicalBasis (n : ℕ) : Module.Basis (Label n) ℂ (QubitMatrix n) :=
  Module.Basis.mk (physicalPauli_linearIndependent n) (physicalPauli_span n).ge

@[simp] theorem physicalBasis_apply {n : ℕ} (p : Label n) : physicalBasis n p = pauli p :=
  Module.Basis.mk_apply _ _ p

def supportedLabels {n : ℕ} (S : Set (Fin n)) : Set (Label n) :=
  {p | ∀ i, i ∉ S → p i = 0}

/-- The full complex matrix space on S, tensored with the spectator identity. -/
def localSpace {n : ℕ} (S : Set (Fin n)) : Submodule ℂ (QubitMatrix n) :=
  coordinateSpace (physicalBasis n) (supportedLabels S)

theorem pauli_mem_localSpace {n : ℕ} {S : Set (Fin n)} (p : Label n)
    (hp : p ∈ supportedLabels S) : pauli p ∈ localSpace S :=
  Submodule.subset_span ⟨p, hp, physicalBasis_apply p⟩

theorem localSpace_mono {n : ℕ} {S T : Set (Fin n)} (hST : S ⊆ T) :
    localSpace S ≤ localSpace T := by
  apply Submodule.span_mono
  apply Set.image_mono
  intro p hp i hi
  exact hp i (fun h => hi (hST h))

theorem supportedLabels_iInter {n : ℕ} {α : Sort*} (S : α → Set (Fin n)) :
    supportedLabels (⋂ a, S a) = ⋂ a, supportedLabels (S a) := by
  classical
  ext p
  simp only [supportedLabels, Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · intro h a i hi
    exact h i (fun hall => hi (hall a))
  · intro h i hi
    obtain ⟨a, ha⟩ := not_forall.mp hi
    exact h a i ha

/-- Exact intersections hold in the literal full physical matrix space. -/
theorem localSpace_iInter {n : ℕ} {α : Sort*} (S : α → Set (Fin n)) :
    localSpace (⋂ a, S a) = ⨅ a, localSpace (S a) := by
  simp only [localSpace, supportedLabels_iInter, coordinateSpace_iInter]

def extendLabel {k n : ℕ} (p : Placement k n) (q : Label k) : Label n :=
  Function.extend p q (fun _ => 0)

@[simp] theorem extendLabel_on {k n : ℕ} (p : Placement k n) (q : Label k) (i : Fin k) :
    extendLabel p q (p i) = q i := p.injective.extend_apply q (fun _ => 0) i

theorem extendLabel_off {k n : ℕ} (p : Placement k n) (q : Label k)
    (i : Fin n) (hi : i ∉ Set.range p) : extendLabel p q i = 0 :=
  Function.extend_apply' q (fun _ => 0) i hi

theorem extendLabel_supported {k n : ℕ} (p : Placement k n) (q : Label k) :
    extendLabel p q ∈ supportedLabels (Set.range p) := extendLabel_off p q

theorem extendLabel_restrict {k n : ℕ} (p : Placement k n) (q : Label n)
    (hq : q ∈ supportedLabels (Set.range p)) : extendLabel p (q ∘ p) = q := by
  funext i
  by_cases hi : i ∈ Set.range p
  · obtain ⟨j, rfl⟩ := hi
    exact extendLabel_on p (q ∘ p) j
  · rw [extendLabel_off p _ i hi, hq i hi]

/-- Extending a local Pauli by identity factors is exactly native placement. -/
theorem place_pauli {k n : ℕ} (p : Placement k n) (q : Label k) :
    place p (pauli q) = pauli (extendLabel p q) := by
  classical
  ext y x
  have he : pauli (extendLabel p q) y x =
      pauli q (restrict p y) (restrict p x) *
        ∏ w : OffWire p, (1 : UnaryMatrix) (y w.val) (x w.val) := by
    calc
      _ = ∏ s : Fin k ⊕ OffWire p,
          unaryPauli (extendLabel p q (placementWireEquiv p s))
            (y (placementWireEquiv p s)) (x (placementWireEquiv p s)) :=
        (prod_equiv (placementWireEquiv p)
          (fun i => unaryPauli (extendLabel p q i) (y i) (x i))).symm
      _ = _ := by
        rw [Fintype.prod_sum_type]
        change (∏ i, unaryPauli (extendLabel p q (p i)) (y (p i)) (x (p i))) *
          (∏ w : OffWire p, unaryPauli (extendLabel p q w.val) (y w.val) (x w.val)) = _
        congr 1
        · simp only [extendLabel_on]
          rfl
        · apply Finset.prod_congr rfl
          intro w _
          rw [extendLabel_off p q w.val w.property]
          rfl
  rw [he]
  by_cases hoff : AgreeOff p y x
  · have hoff' : (∏ w : OffWire p, (1 : UnaryMatrix) (y w.val) (x w.val)) = 1 := by
      apply Finset.prod_eq_one
      intro w _
      simp [Matrix.one_apply, hoff w.val w.property]
    simp [place, hoff, hoff']
  · have hoff' : (∏ w : OffWire p, (1 : UnaryMatrix) (y w.val) (x w.val)) = 0 := by
      obtain ⟨i, hi, hneq⟩ : ∃ i, i ∉ Set.range p ∧ y i ≠ x i := by
        simp only [AgreeOff] at hoff
        push Not at hoff
        exact hoff
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : OffWire p))
        (by simpa using Matrix.one_apply_ne hneq)
    simp [place, hoff, hoff']

def placementLinear {k n : ℕ} (p : Placement k n) :
    QubitMatrix k →ₗ[ℂ] QubitMatrix n where
  toFun := place p
  map_add' := place_add p
  map_smul' c A := by
    ext y x
    by_cases h : AgreeOff p y x <;> simp [place, h]

/-- The Pauli-support definition is exactly the range of the original
ordered-placement semantics, for every ordering and every arity. -/
theorem localSpace_range_placement {k n : ℕ} (p : Placement k n) :
    localSpace (Set.range p) = LinearMap.range (placementLinear p) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro A ⟨q, hq, rfl⟩
    refine ⟨pauli (q ∘ p), ?_⟩
    change place p (pauli (q ∘ p)) = physicalBasis n q
    rw [place_pauli, extendLabel_restrict p q hq, physicalBasis_apply]
  · rintro A ⟨U, rfl⟩
    have hU := (physicalPauli_span k).ge (show U ∈ (⊤ : Submodule ℂ (QubitMatrix k)) from trivial)
    induction hU using Submodule.span_induction with
    | mem U hU =>
        obtain ⟨q, rfl⟩ := hU
        change place p (pauli q) ∈ _
        rw [place_pauli]
        exact pauli_mem_localSpace _ (extendLabel_supported p q)
    | zero => simp
    | add U V hU hV ihU ihV =>
        exact (placementLinear p).map_add U V ▸ (localSpace (Set.range p)).add_mem ihU ihV
    | smul c U hU ihU =>
        exact (placementLinear p).map_smul c U ▸ (localSpace (Set.range p)).smul_mem c ihU

theorem placementLinear_injective {k n : ℕ} (p : Placement k n) :
    Function.Injective (placementLinear p) := by
  intro U V h
  ext y x
  let z : Bits n := fun _ => 0
  have hoff : AgreeOff p (fillPlacement p z y) (fillPlacement p z x) :=
    (fillPlacement_agreeOff p z y).trans (fillPlacement_agreeOff p z x).symm
  have he := congrFun (congrFun h (fillPlacement p z y)) (fillPlacement p z x)
  change place p U _ _ = place p V _ _ at he
  simpa only [place, ite_eq_left hoff, restrict_fillPlacement] using he

/-- An enumeration of a physical support gives a genuine ordered placement. -/
def supportPlacement {n : ℕ} (S : Finset (Fin n)) : Placement S.card n :=
  (S.equivFin.symm.toEmbedding).trans ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem supportPlacement_range {n : ℕ} (S : Finset (Fin n)) :
    Set.range (supportPlacement S) = (S : Set (Fin n)) := by
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    exact (S.equivFin.symm j).property
  · intro hi
    refine ⟨S.equivFin ⟨i, hi⟩, ?_⟩
    change (S.equivFin.symm (S.equivFin ⟨i, hi⟩)).val = i
    simp

theorem localSpace_one_mem {n : ℕ} (S : Finset (Fin n)) :
    (1 : QubitMatrix n) ∈ localSpace (S : Set (Fin n)) := by
  rw [← supportPlacement_range S, localSpace_range_placement]
  exact ⟨1, place_one _⟩

theorem localSpace_mul_mem {n : ℕ} (S : Finset (Fin n)) {A B : QubitMatrix n}
    (hA : A ∈ localSpace (S : Set (Fin n))) (hB : B ∈ localSpace (S : Set (Fin n))) :
    A * B ∈ localSpace (S : Set (Fin n)) := by
  rw [← supportPlacement_range S, localSpace_range_placement] at hA hB ⊢
  obtain ⟨U, rfl⟩ := hA
  obtain ⟨V, rfl⟩ := hB
  exact ⟨U * V, place_mul _ U V⟩

theorem localSpace_conjTranspose_mem {n : ℕ} (S : Finset (Fin n)) {A : QubitMatrix n}
    (hA : A ∈ localSpace (S : Set (Fin n))) :
    A.conjTranspose ∈ localSpace (S : Set (Fin n)) := by
  rw [← supportPlacement_range S, localSpace_range_placement] at hA ⊢
  obtain ⟨U, rfl⟩ := hA
  exact ⟨U.conjTranspose, (place_conjTranspose _ U).symm⟩

def localAlgebra {n : ℕ} (S : Finset (Fin n)) : Subalgebra ℂ (QubitMatrix n) where
  carrier := localSpace (S : Set (Fin n))
  zero_mem' := (localSpace (S : Set (Fin n))).zero_mem
  add_mem' := (localSpace (S : Set (Fin n))).add_mem
  one_mem' := localSpace_one_mem S
  mul_mem' := localSpace_mul_mem S
  algebraMap_mem' c := by
    change algebraMap ℂ (QubitMatrix n) c ∈ localSpace (S : Set (Fin n))
    rw [Algebra.algebraMap_eq_smul_one]
    exact (localSpace (S : Set (Fin n))).smul_mem c (localSpace_one_mem S)

@[simp] theorem localAlgebra_toSubmodule {n : ℕ} (S : Finset (Fin n)) :
    (localAlgebra S).toSubmodule = localSpace (S : Set (Fin n)) := rfl

/-- The exact physical dimension is derived from injective placement. -/
theorem localSpace_finrank {n : ℕ} (S : Finset (Fin n)) :
    Module.finrank ℂ (localSpace (S : Set (Fin n))) = 4 ^ S.card := by
  rw [← supportPlacement_range S, localSpace_range_placement,
    LinearMap.finrank_range_of_inj (placementLinear_injective _)]
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one]
  have hc : Fintype.card (Bits S.card) = 2 ^ S.card := by simp [Bits, Bit]
  rw [hc]
  simp only [← mul_pow]
  norm_num

end
end AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLocalAlgebras
