import AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosureLie
import AdditiveDichotomyRebuild.NativeRestrictedWordNet

/-! Dense original native signed words inside the actual closed commutator
subgroup. Finite products use actual chronological concatenation; each
commutator uses the exact formal inverse of its own two native words. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosure

open GateSemantics PositiveWordSubstitution SignedWordCommutatorStability
open ClosedMatrixIdentityComponent NativeRestrictedWordNet NativeLocalMatrixLog
open UnitaryCommutatorStability Set
open scoped Matrix Matrix.Norms.L2Operator Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The matrices of actual words whose complete evaluation lies in K. -/
def restrictedWordMonoid (G : GateLibrary) (n : ℕ) (K : Submonoid (QubitMatrix n)) :
    Submonoid (QubitMatrix n) where
  carrier := restrictedValues G n K
  one_mem' := ⟨⟨[],K.one_mem⟩,rfl⟩
  mul_mem' := by
    rintro U V ⟨u,rfl⟩ ⟨v,rfl⟩
    refine ⟨⟨v.val ++ u.val, ?_⟩, ?_⟩
    · rw [evaluateSigned_append]
      exact K.mul_mem u.property v.property
    · exact evaluateSigned_append _ _

/-- The density proved in the actual identity component, expressed directly
in ambient matrix coordinates and the restricted-values interface. -/
theorem native_identityMatrices_restrictedValues_dense (G : GateLibrary) (n : ℕ) :
    (identityMatrices (nativeMatrixMonoid G n) : Set (QubitMatrix n)) ⊆
      closure (restrictedValues G n (identityMatrices (nativeMatrixMonoid G n))) := by
  rintro U ⟨u,hu,rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨w,hw,he⟩ := exists_signed_word_identityComponent_near G n u hu ε hε
  refine ⟨evaluateSigned w, ?_, ?_⟩
  · exact ⟨⟨w,⟨evaluateSignedInClosure w,hw,rfl⟩⟩,rfl⟩
  · simpa only [dist_eq_norm, operatorNorm_eq] using he

/-- A continuous commutator of two identity-component matrices is a limit
of actual commutator words, each lying in the actual commutator subgroup. -/
theorem commutatorGenerators_restrictedValues_dense (G : GateLibrary) (n : ℕ)
    (H : Submonoid (QubitMatrix n))
    (hdense : (identityMatrices H : Set (QubitMatrix n)) ⊆
      closure (restrictedValues G n (identityMatrices H))) :
    commutatorGenerators H ⊆ closure (restrictedValues G n (commutatorClosure H)) := by
  rintro W ⟨U,hU,V,hV,rfl⟩
  let f : QubitMatrix n × QubitMatrix n → QubitMatrix n :=
    fun p => p.1 * p.2 * p.1ᴴ * p.2ᴴ
  have hf : Continuous f :=
    ((continuous_fst.mul continuous_snd).mul
      (continuous_star.comp continuous_fst)).mul (continuous_star.comp continuous_snd)
  have hpair : (U,V) ∈ closure (restrictedValues G n (identityMatrices H) ×ˢ
      restrictedValues G n (identityMatrices H)) := by
    rw [closure_prod_eq]
    exact ⟨hdense hU,hdense hV⟩
  apply map_mem_closure hf hpair
  rintro ⟨P,Q⟩ ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
  have hcomm : evaluateSigned (commutatorWord u.val v.val) =
      f (evaluateSigned u.val,evaluateSigned v.val) := commutatorWord_evaluate _ _
  refine ⟨⟨commutatorWord u.val v.val, ?_⟩, hcomm⟩
  rw [hcomm]
  exact commutator_mem H u.property v.property

/-- Density extends to arbitrary finite products and the final topological
closure because exact evaluated signed words form a submonoid. -/
theorem commutatorClosure_restrictedValues_dense (G : GateLibrary) (n : ℕ)
    (H : Submonoid (QubitMatrix n))
    (hdense : (identityMatrices H : Set (QubitMatrix n)) ⊆
      closure (restrictedValues G n (identityMatrices H))) :
    (commutatorClosure H : Set (QubitMatrix n)) ⊆
      closure (restrictedValues G n (commutatorClosure H)) := by
  have hle : Submonoid.closure (commutatorGenerators H) ≤
      (restrictedWordMonoid G n (commutatorClosure H)).topologicalClosure := by
    apply Submonoid.closure_le.mpr
    exact commutatorGenerators_restrictedValues_dense G n H hdense
  exact closure_minimal hle isClosed_closure

/-- Native specialization: the actual closed commutator subgroup has dense
original signed native words that remain inside it. Density, components,
and commutator evaluations are all proved internally. -/
theorem native_commutatorClosure_restrictedValues_dense (G : GateLibrary) (n : ℕ) :
    (commutatorClosure (nativeMatrixMonoid G n) : Set (QubitMatrix n)) ⊆
      closure (restrictedValues G n (commutatorClosure (nativeMatrixMonoid G n))) :=
  commutatorClosure_restrictedValues_dense G n (nativeMatrixMonoid G n)
    (native_identityMatrices_restrictedValues_dense G n)

theorem native_commutatorClosure_eq_restrictedValues_closure (G : GateLibrary) (n : ℕ) :
    (commutatorClosure (nativeMatrixMonoid G n) : Set (QubitMatrix n)) =
      closure (restrictedValues G n (commutatorClosure (nativeMatrixMonoid G n))) := by
  apply subset_antisymm (native_commutatorClosure_restrictedValues_dense G n)
  apply closure_minimal _ (commutatorClosure_closed _)
  rintro U ⟨w,rfl⟩
  exact w.property

end
end AdditiveDichotomyRebuild.ClosedMatrixCommutatorClosure
