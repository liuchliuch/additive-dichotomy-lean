import AdditiveDichotomyRebuild.ProductPreserverAlgebraicFactorsSlices
import AdditiveDichotomyRebuild.ProductPreserverDecomposition

/-! Algebraic unary factors for the original product-preserving gate
predicate. The unitary decomposition is derived, then actual endpoint slices
recover algebraic factors and an algebraic global phase. -/
namespace AdditiveDichotomyRebuild.ProductPreserverAlgebraicFactors
noncomputable section
open GateSemantics PortTensorFactorization ProjectiveTower
open ProductPreserverDecomposition
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- An actual algebraic unitary product preserver has a decomposition with
algebraic unary unitaries and an algebraic unit phase. No algebraicity of the
initial abstract decomposition or chosen frames is assumed. -/
theorem product_preserver_algebraic_decomposition {n : ℕ} {U : QubitMatrix n}
    (hU : IsUnitary U) (hP : PreservesPureProducts U)
    (ha : ∀ y x, IsAlgebraic ℚ (U y x)) :
    ∃ (σ : Equiv.Perm (Fin n)) (V : Fin n → UnaryFrame) (c : ℂ),
      ‖c‖ = 1 ∧ IsAlgebraic ℚ c ∧
      (∀ i b e, IsAlgebraic ℚ ((V i).matrix b e)) ∧
      U = c • (tensorFactors (fun i => (V i).matrix) * physicalPermutation σ) := by
  obtain ⟨σ,V,c,hc,hdec⟩ := product_preserver_decomposition hU hP
  let A : QubitMatrix n := U * (physicalPermutation σ).conjTranspose
  have hAa : ∀ y x, IsAlgebraic ℚ (A y x) := by
    intro y x
    change IsAlgebraic ℚ ((U * (permutationMatrix (wireAction σ)).conjTranspose) y x)
    rw [permutationMatrix_conjTranspose,permutationMatrix_right_apply]
    exact ha y _
  have hA : A = c • tensorFactors (fun i => (V i).matrix) := by
    dsimp [A]
    rw [hdec,smul_mul_assoc,mul_assoc,(physicalPermutation_isUnitary σ).2,mul_one]
  obtain ⟨W,d,hd,hda,hWa,he⟩ :=
    algebraic_factors_of_tensor_decomposition A hAa V c hc hA
  refine ⟨σ,W,d,hd,hda,hWa,?_⟩
  have hrecover : U = A * physicalPermutation σ := by
    dsimp [A]
    rw [mul_assoc,(physicalPermutation_isUnitary σ).1,mul_one]
  rw [hrecover,he,smul_mul_assoc]

/-- The original native-library condition supplies all algebraic product
factorizations as fixed per-gate data, including zero-arity native gates. -/
theorem native_algebraic_product_decomposition (G : GateLibrary)
    (hG : SatisfiesProductCondition G) (g : Fin G.size) :
    ∃ (σ : Equiv.Perm (Fin (G.arity g)))
      (V : Fin (G.arity g) → UnaryFrame) (c : ℂ),
      ‖c‖ = 1 ∧ IsAlgebraic ℚ c ∧
      (∀ i b e, IsAlgebraic ℚ ((V i).matrix b e)) ∧
      G.matrix g = c •
        (tensorFactors (fun i => (V i).matrix) * physicalPermutation σ) :=
  product_preserver_algebraic_decomposition (G.unitary g) (hG g) (G.algebraic g)

/-- An equivalence with the original semantic condition, not a separate
certificate predicate: the decomposition is the theorem's conclusion. -/
theorem product_condition_iff_algebraic_decomposition (G : GateLibrary) :
    SatisfiesProductCondition G ↔
      ∀ g, ∃ (σ : Equiv.Perm (Fin (G.arity g)))
        (V : Fin (G.arity g) → UnaryFrame) (c : ℂ),
        ‖c‖ = 1 ∧ IsAlgebraic ℚ c ∧
        (∀ i b e, IsAlgebraic ℚ ((V i).matrix b e)) ∧
        G.matrix g = c •
          (tensorFactors (fun i => (V i).matrix) * physicalPermutation σ) := by
  constructor
  · exact native_algebraic_product_decomposition G
  · intro h g
    obtain ⟨σ,V,c,hc,_,_,he⟩ := h g
    exact preservesPureProducts_of_decomposition ⟨σ,V,c,hc,he⟩

end
end AdditiveDichotomyRebuild.ProductPreserverAlgebraicFactors
