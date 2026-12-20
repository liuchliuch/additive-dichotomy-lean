import AdditiveDichotomyRebuild.NativeCompactWordNet

/-! Finite native-word nets inside an actual closed unitary subgroup.
Only words whose evaluated matrices belong to the subgroup are selected.
This also applies to a proper subgroup of the original native closure.
-/
namespace AdditiveDichotomyRebuild.NativeRestrictedWordNet

open GateSemantics PositiveWordSubstitution NativeLocalMatrixLog
  NativeCompactWordNet ProjectiveNearIdentity
open scoped Matrix.Norms.L2Operator
noncomputable section

def RestrictedWord (G : GateLibrary) (n : ℕ) (K : Set (QubitMatrix n)) :=
  {w : SignedWord G n // evaluateSigned w ∈ K}

def restrictedValues (G : GateLibrary) (n : ℕ) (K : Set (QubitMatrix n)) :
    Set (QubitMatrix n) :=
  Set.range (fun w : RestrictedWord G n K => evaluateSigned w.val)

/-- Compactness and density select actual subgroup-valued words, with
one uniform bound on all selected lengths. The finite net is a conclusion. -/
theorem compact_restricted_word_net (G : GateLibrary) (n : ℕ)
    (K : Set (QubitMatrix n)) (hK : IsCompact K)
    (hdense : K ⊆ closure (restrictedValues G n K))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset (SignedWord G n)) (N : ℕ),
      (∀ w ∈ s, evaluateSigned w ∈ K ∧ w.length ≤ N) ∧
      ∀ U ∈ K, ∃ w ∈ s, ‖U - evaluateSigned w‖ < ε := by
  classical
  obtain ⟨s, N, hN, hcover⟩ := compact_dense_finite_net
    (fun w : RestrictedWord G n K => evaluateSigned w.val)
    (fun w => w.val.length) hK hdense ε hε
  refine ⟨s.image Subtype.val, N, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨v.property, hN v hv⟩
  · intro U hU
    obtain ⟨w, hw, he⟩ := hcover U hU
    exact ⟨w.val, Finset.mem_image.mpr ⟨w,hw,rfl⟩, by simpa only [dist_eq_norm] using he⟩

theorem closed_unitary_isCompact {n : ℕ} (H : Submonoid (QubitMatrix n))
    (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n)) :
    IsCompact (H : Set (QubitMatrix n)) := by
  apply (isCompact_unitary_matrices n).of_isClosed_subset hclosed
  intro U hU
  exact (Unitary.mem_iff.mp (hunitary hU))

/-- A fixed tolerance gives a single native-word length bound valid for
every element of the actual subgroup, and every chosen word stays in it. -/
theorem exists_uniform_restricted_word (G : GateLibrary) (n : ℕ)
    (H : Submonoid (QubitMatrix n))
    (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
    (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ U ∈ H, ∃ w : SignedWord G n,
      evaluateSigned w ∈ H ∧ ‖evaluateSigned w - U‖ < ε ∧ w.length ≤ N := by
  obtain ⟨s,N,hs,hcover⟩ := compact_restricted_word_net G n H
    (closed_unitary_isCompact H hclosed hunitary) hdense ε hε
  refine ⟨N, ?_⟩
  intro U hU
  obtain ⟨w,hw,he⟩ := hcover U hU
  exact ⟨w,(hs w hw).1,by simpa only [norm_sub_rev] using he,(hs w hw).2⟩

end
end AdditiveDichotomyRebuild.NativeRestrictedWordNet
