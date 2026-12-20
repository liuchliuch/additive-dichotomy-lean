import AdditiveDichotomyRebuild.ProjectiveNearIdentity
import AdditiveDichotomyRebuild.NativeLocalMatrixLogCoordinates

/-!
# Finite nets made of actual signed native words

Compactness and density select a finite list of original signed native
words. The selected matrices are evaluated words, not merely points of the
closure. A uniform finite length bound is derived from this finite set.
No physical permutation letters, net oracle, or length bound are inputs.
-/
namespace AdditiveDichotomyRebuild.NativeCompactWordNet

open GateSemantics ProjectiveTower PositiveWordSubstitution ProjectiveNearIdentity
open NativeLocalMatrixLog Set
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A compact subset of the closure of an evaluated family has a finite
strict-radius net chosen from the family itself. Arbitrary natural costs on
the chosen objects acquire a uniform finite bound automatically. -/
theorem compact_dense_finite_net {E W : Type*} [PseudoMetricSpace E]
    (f : W → E) (cost : W → ℕ) {K : Set E} (hK : IsCompact K)
    (hDense : K ⊆ closure (Set.range f)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset W) (N : ℕ), (∀ w ∈ s, cost w ≤ N) ∧
      ∀ x ∈ K, ∃ w ∈ s, dist x (f w) < ε := by
  classical
  have hcover : K ⊆ ⋃ w : W, Metric.ball (f w) ε := by
    intro x hx
    obtain ⟨w, hw⟩ := Metric.mem_closure_range_iff.mp (hDense hx) ε hε
    exact Set.mem_iUnion.mpr ⟨w, hw⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun w => Metric.ball (f w) ε)
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨s, s.sup cost, fun w hw => Finset.le_sup hw, ?_⟩
  intro x hx
  obtain ⟨w, hw, he⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact ⟨w, hw, he⟩

/-- Closure of evaluated original signed gate applications at the fixed
physical width. The syntax has no separate wire-permutation generator. -/
def nativeClosure (G : GateLibrary) (n : ℕ) : Set (QubitMatrix n) :=
  closure (Set.range (evaluateSigned (G := G) (n := n)))

theorem evaluateSigned_mem_nativeClosure {G : GateLibrary} {n : ℕ}
    (w : SignedWord G n) : evaluateSigned w ∈ nativeClosure G n :=
  subset_closure ⟨w,rfl⟩

theorem nativeClosure_isClosed (G : GateLibrary) (n : ℕ) :
    IsClosed (nativeClosure G n) := isClosed_closure

theorem nativeClosure_unitary {G : GateLibrary} {n : ℕ} {U : QubitMatrix n}
    (hU : U ∈ nativeClosure G n) : IsUnitary U := by
  apply closure_minimal (s := Set.range (evaluateSigned (G := G) (n := n)))
    (t := {U : QubitMatrix n | IsUnitary U}) ?_ (isClosed_unitary_matrices n) hU
  rintro _ ⟨w, rfl⟩
  exact evaluateSigned_isUnitary w

/-- Compactness comes from actual unitary equations in the finite matrix
space; the metric used below is the genuine Euclidean operator norm. -/
theorem nativeClosure_isCompact (G : GateLibrary) (n : ℕ) :
    IsCompact (nativeClosure G n) :=
  (isCompact_unitary_matrices n).of_isClosed_subset (nativeClosure_isClosed G n)
    (fun _ hU => nativeClosure_unitary hU)

theorem nativeClosure_nonempty (G : GateLibrary) (n : ℕ) :
    (nativeClosure G n).Nonempty :=
  ⟨1, evaluateSigned_mem_nativeClosure ([] : SignedWord G n)⟩

/-- Every requested strict operator-norm tolerance has a finite net of
actual original signed native words, all of uniformly bounded length. -/
theorem exists_signed_word_net (G : GateLibrary) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset (SignedWord G n)) (N : ℕ),
      (∀ w ∈ s, w.length ≤ N) ∧
      ∀ U ∈ nativeClosure G n, ∃ w ∈ s,
        operatorNorm (U - evaluateSigned w) < ε := by
  obtain ⟨s, N, hN, hs⟩ := compact_dense_finite_net
    (evaluateSigned (G := G) (n := n)) List.length (nativeClosure_isCompact G n)
    (by intro U hU; exact hU) ε hε
  refine ⟨s,N,hN,?_⟩
  intro U hU
  obtain ⟨w,hw,he⟩ := hs U hU
  exact ⟨w,hw,by simpa only [operatorNorm_eq, dist_eq_norm] using he⟩

/-- A fixed mathematical finite word net, selected only after the library,
physical width and positive target tolerance have been fixed. -/
def wordNet (G : GateLibrary) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Finset (SignedWord G n) := (exists_signed_word_net G n ε hε).choose

/-- The bound is the maximum of the lengths of the actual selected words. -/
def wordNetLength (G : GateLibrary) (n : ℕ) (ε : ℝ) (hε : 0 < ε) : ℕ :=
  (wordNet G n ε hε).sup List.length

theorem wordNet_length_le (G : GateLibrary) (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    {w : SignedWord G n} (hw : w ∈ wordNet G n ε hε) :
    w.length ≤ wordNetLength G n ε hε := Finset.le_sup hw

theorem wordNet_covers (G : GateLibrary) (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    {U : QubitMatrix n} (hU : U ∈ nativeClosure G n) :
    ∃ w ∈ wordNet G n ε hε,
      operatorNorm (U - evaluateSigned w) < ε :=
  ((exists_signed_word_net G n ε hε).choose_spec.choose_spec.2 U hU)

theorem wordNet_nonempty (G : GateLibrary) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (wordNet G n ε hε).Nonempty := by
  obtain ⟨U,hU⟩ := nativeClosure_nonempty G n
  obtain ⟨w,hw,_⟩ := wordNet_covers G n ε hε hU
  exact ⟨w,hw⟩

/-- The net supplies an actual bounded-length word for each point of the
native closure. This is mathematical existence, with no runtime claim. -/
theorem exists_bounded_signed_word (G : GateLibrary) (n : ℕ)
    (ε : ℝ) (hε : 0 < ε) {U : QubitMatrix n} (hU : U ∈ nativeClosure G n) :
    ∃ w : SignedWord G n, w.length ≤ wordNetLength G n ε hε ∧
      operatorNorm (U - evaluateSigned w) < ε := by
  obtain ⟨w,hw,he⟩ := wordNet_covers G n ε hε hU
  exact ⟨w,wordNet_length_le G n ε hε hw,he⟩

end
end AdditiveDichotomyRebuild.NativeCompactWordNet
