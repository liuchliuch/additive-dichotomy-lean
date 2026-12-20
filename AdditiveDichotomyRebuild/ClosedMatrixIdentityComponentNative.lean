import AdditiveDichotomyRebuild.ClosedMatrixIdentityComponent
import AdditiveDichotomyRebuild.NativeCompactWordNetGroup

/-!
# The identity component of the native signed-word closure

The identity component is open and the closure has finitely many
components. Evaluations of signed native words lying in the identity
component form a dense subset of that component.
-/
namespace AdditiveDichotomyRebuild.ClosedMatrixIdentityComponent

open GateSemantics ProjectiveTower PositiveWordSubstitution NativeCompactWordNet
open NativeLocalMatrixLog Set
open scoped Matrix Matrix.Norms.L2Operator Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The closure of the pure native subgroup, in the actual matrix algebra. -/
def nativeMatrixMonoid (G : GateLibrary) (n : ℕ) : Submonoid (QubitMatrix n) :=
  ((nativeWidthGroup G n).toSubmonoid.map (Units.coeHom (QubitMatrix n))).topologicalClosure

theorem nativeMatrixMonoid_carrier (G : GateLibrary) (n : ℕ) :
    (nativeMatrixMonoid G n : Set (QubitMatrix n)) = nativeClosure G n := by
  rw [nativeClosure_eq_nativeWidthGroup_matrix_closure]
  change closure _ = closure _
  congr 1
  ext U
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨⟨u,hu⟩,he⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u,u.property,rfl⟩

theorem nativeMatrixMonoid_closed (G : GateLibrary) (n : ℕ) :
    IsClosed (nativeMatrixMonoid G n : Set (QubitMatrix n)) :=
  Submonoid.isClosed_topologicalClosure _

theorem nativeMatrixMonoid_unitary (G : GateLibrary) (n : ℕ) :
    (nativeMatrixMonoid G n : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n) := by
  intro U hU
  rw [nativeMatrixMonoid_carrier] at hU
  exact Unitary.mem_iff.mpr (nativeClosure_unitary hU)

theorem nativeMatrixMonoid_star (G : GateLibrary) (n : ℕ) :
    ∀ U ∈ nativeMatrixMonoid G n, Uᴴ ∈ nativeMatrixMonoid G n := by
  have hsub : (nativeMatrixMonoid G n : Set (QubitMatrix n)) ⊆
      (fun U : QubitMatrix n => Uᴴ) ⁻¹'
        (nativeMatrixMonoid G n : Set (QubitMatrix n)) := by
    apply closure_minimal
    · rintro U ⟨u,hu,rfl⟩
      apply ((nativeWidthGroup G n).toSubmonoid.map
        (Units.coeHom (QubitMatrix n))).le_topologicalClosure
      refine ⟨u⁻¹, (nativeWidthGroup G n).inv_mem hu, ?_⟩
      exact matrixUnit_inv_eq_conjTranspose u
        (widthGroup_isUnitary (nativeWidthGroup_le_widthGroup G n hu))
    · exact (nativeMatrixMonoid_closed G n).preimage continuous_star
  exact fun _ hU => hsub hU

/-- Evaluation into the actual closed native group, retaining the complete
matrix phase and original signed native syntax. -/
def evaluateSignedInClosure {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    nativeMatrixMonoid G n :=
  ⟨evaluateSigned w, by
    change evaluateSigned w ∈ (nativeMatrixMonoid G n : Set (QubitMatrix n))
    rw [nativeMatrixMonoid_carrier]
    exact evaluateSigned_mem_nativeClosure w⟩

@[simp] theorem evaluateSignedInClosure_val {G : GateLibrary} {n : ℕ} (w : SignedWord G n) :
    (evaluateSignedInClosure w : QubitMatrix n) = evaluateSigned w := rfl

theorem evaluateSignedInClosure_dense (G : GateLibrary) (n : ℕ) :
    DenseRange (evaluateSignedInClosure (G := G) (n := n)) := by
  apply Subtype.dense_iff.mpr
  rw [← range_comp]
  change (nativeMatrixMonoid G n : Set (QubitMatrix n)) ⊆
    closure (Set.range (evaluateSigned (G := G) (n := n)))
  rw [nativeMatrixMonoid_carrier]
  exact subset_rfl

theorem native_identityComponent_open (G : GateLibrary) (n : ℕ) :
    IsOpen (connectedComponent (1 : nativeMatrixMonoid G n)) :=
  isOpen_identityComponent (nativeMatrixMonoid G n) (nativeMatrixMonoid_closed G n)
    (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n)

theorem native_finite_connectedComponents (G : GateLibrary) (n : ℕ) :
    Finite (ConnectedComponents (nativeMatrixMonoid G n)) :=
  finite_connectedComponents (nativeMatrixMonoid G n) (nativeMatrixMonoid_closed G n)
    (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n)

/-- The original signed words that lie in the identity component are dense
in that component. Every premise is discharged from the native closure. -/
theorem native_signed_words_dense_identityComponent (G : GateLibrary) (n : ℕ) :
    closure (Set.range (evaluateSignedInClosure (G := G) (n := n)) ∩
      connectedComponent (1 : nativeMatrixMonoid G n)) =
        connectedComponent (1 : nativeMatrixMonoid G n) :=
  closure_dense_inter_identityComponent (nativeMatrixMonoid G n)
    (nativeMatrixMonoid_closed G n) (nativeMatrixMonoid_unitary G n)
    (nativeMatrixMonoid_star G n) _ (evaluateSignedInClosure_dense G n)

/-- Quantitative-density form: each identity-component matrix is
approximated by an actual signed word in that same component, in the
physical Hilbert operator norm. -/
theorem exists_signed_word_identityComponent_near (G : GateLibrary) (n : ℕ)
    (U : nativeMatrixMonoid G n)
    (hU : U ∈ connectedComponent (1 : nativeMatrixMonoid G n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w : SignedWord G n,
      evaluateSignedInClosure w ∈ connectedComponent (1 : nativeMatrixMonoid G n) ∧
      operatorNorm ((U : QubitMatrix n) - evaluateSigned w) < ε := by
  rw [← native_signed_words_dense_identityComponent] at hU
  obtain ⟨V,⟨⟨w,rfl⟩,hw⟩,he⟩ := Metric.mem_closure_iff.mp hU ε hε
  refine ⟨w,hw,?_⟩
  simpa only [Subtype.dist_eq, operatorNorm_eq, dist_eq_norm,
    evaluateSignedInClosure_val] using he

end
end AdditiveDichotomyRebuild.ClosedMatrixIdentityComponent
