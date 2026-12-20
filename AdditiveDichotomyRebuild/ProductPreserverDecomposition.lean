import AdditiveDichotomyRebuild.ProductPreserverDecompositionAssembly
import AdditiveDichotomyRebuild.ProductPreserverGeometryVacuum

/-! The source product-preserver lemma for the original normalized pure
product-state semantics. Actual unary unitaries and the physical site
permutation are derived from the given unitary matrix, including width zero. -/
namespace AdditiveDichotomyRebuild.ProductPreserverDecomposition

open GateSemantics PortTensorFactorization LocalAdjointProductRigidity ProjectiveTower
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A physical unitary preserving every original pure product state is a
tensor of actual unary unitaries followed by an actual site permutation,
with its complete global phase retained explicitly. -/
theorem product_preserver_decomposition {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) (hP : PreservesPureProducts U) :
    ∃ (σ : Equiv.Perm (Fin n)) (V : Fin n → UnaryFrame) (c : ℂ),
      ‖c‖=1 ∧ U = c • (tensorFactors (fun j => (V j).matrix) * physicalPermutation σ) := by
  obtain ⟨c,V,R,hc,hR,hRP,hRv,hUR⟩ := exists_vacuum_normalization hU hP
  obtain ⟨σ,W,hRW⟩ := decomposition_of_vacuum_columns hR hRP hRv
    (ProductPreserverGeometry.unitary_product_single_column hR hRP hRv)
  refine ⟨σ,fun j => CommonUnaryFrame.composeFrame (V j) (W j),c,hc,?_⟩
  rw [hUR,hRW,smul_mul_assoc,← mul_assoc,← tensorFactors_mul]
  rfl

theorem preservesPureProducts_of_decomposition {n : ℕ} {U : QubitMatrix n}
    (h : ∃ (σ : Equiv.Perm (Fin n)) (V : Fin n → UnaryFrame) (c : ℂ),
      ‖c‖=1 ∧ U = c • (tensorFactors (fun j => (V j).matrix) * physicalPermutation σ)) :
    PreservesPureProducts U := by
  obtain ⟨σ,V,c,hc,rfl⟩ := h
  rw [← smul_mul_assoc]
  exact (phase_tensor_preserves c hc V).mul (physicalPermutation_preservesPureProducts σ)

/-- Exact equivalence for the manuscript's original unitary predicate;
no tensor factorization, output-site map, or coordinate certificate is an input. -/
theorem preservesPureProducts_iff_decomposition {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) :
    PreservesPureProducts U ↔
      ∃ (σ : Equiv.Perm (Fin n)) (V : Fin n → UnaryFrame) (c : ℂ),
        ‖c‖=1 ∧ U = c • (tensorFactors (fun j => (V j).matrix) * physicalPermutation σ) :=
  ⟨product_preserver_decomposition hU,preservesPureProducts_of_decomposition⟩

theorem product_condition_iff_decomposition (G : GateLibrary) :
    SatisfiesProductCondition G ↔
      ∀ g, ∃ (σ : Equiv.Perm (Fin (G.arity g))) (V : Fin (G.arity g) → UnaryFrame) (c : ℂ),
        ‖c‖=1 ∧ G.matrix g =
          c • (tensorFactors (fun j => (V j).matrix) * physicalPermutation σ) :=
  forall_congr' fun g => preservesPureProducts_iff_decomposition (G.unitary g)

end
end AdditiveDichotomyRebuild.ProductPreserverDecomposition
