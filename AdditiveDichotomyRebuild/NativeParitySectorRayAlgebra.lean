import AdditiveDichotomyRebuild.NativeParityNativeZConjugates
import AdditiveDichotomyRebuild.NativeLocalFrameDescentPauli

/-! Products, phases and the original gate conjugations act on the
literal physical matrices representing a chosen sector's Pauli rays. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis
open GlobalCommonDiagonal

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
variable {n : ℕ} {e : Bit} [Nonempty (parityLabels n e)]

/-- A parity-preserving physical matrix whose actual restriction is an
invertible representative of a ray of the specified sector Pauli group. -/
def IsSectorPauliMatrix (s : System P (parityLabels n e)) (A : QubitMatrix n) : Prop :=
  PreservesPhysicalParity A ∧
    ∃ U : MatUnit (parityLabels n e),
      (U : Mat (parityLabels n e)) = tensorZParityRestriction e A ∧ project U ∈ representedPauli s

variable {s : System P (parityLabels n e)} {A B : QubitMatrix n}

theorem IsSectorPauliMatrix.one : IsSectorPauliMatrix s (1 : QubitMatrix n) := by
  classical
  refine ⟨?_,1,?_,(representedPauli s).one_mem⟩
  · intro y x h
    simp [show y ≠ x from fun he => h (by rw [he])]
  · ext y x
    simp [tensorZParityRestriction, Matrix.one_apply, Subtype.val_inj]

theorem IsSectorPauliMatrix.mul (hA : IsSectorPauliMatrix s A) (hB : IsSectorPauliMatrix s B) :
    IsSectorPauliMatrix s (A * B) := by
  obtain ⟨hp,U,hu,hU⟩ := hA
  obtain ⟨hq,V,hv,hV⟩ := hB
  refine ⟨hp.mul hq,U*V,?_,?_⟩
  · rw [Units.val_mul,hu,hv,parityRestriction_mul hp]
  · rw [map_mul]
    exact (representedPauli s).mul_mem hU hV

theorem IsSectorPauliMatrix.smul (hA : IsSectorPauliMatrix s A) (c : ℂˣ) :
    IsSectorPauliMatrix s ((c : ℂ) • A) := by
  obtain ⟨hp,U,hu,hU⟩ := hA
  refine ⟨?_,scalarHom c * U,?_,?_⟩
  · intro y x h
    rw [Matrix.smul_apply,hp y x h,smul_zero]
  · rw [Units.val_mul,scalarHom_val,smul_mul_assoc,one_mul,hu]
    rfl
  · simpa only [map_mul,project_scalar,one_mul] using hU

theorem isSectorPauliMatrix_zPauli (i : Fin n) (h : project (sectorZUnit e i) ∈ representedPauli s) :
    IsSectorPauliMatrix s (zPauli i) :=
  ⟨unaryZ_preserves_parity i,sectorZUnit e i,sectorZUnit_val e i,h⟩

variable (G : GateLibrary)
variable (hParity : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n))
variable (hA : representedPauli s ≤ parityProjectiveWidthGroup G n e hParity)
variable (hC : ((representedPauli s).subgroupOf (parityProjectiveWidthGroup G n e hParity)).Characteristic)

include hA hC in
/-- Conjugation uses the true sector restriction of the original
width-group element, and hence its actual characteristic subgroup. -/
theorem IsSectorPauliMatrix.width_conj (h : IsSectorPauliMatrix s A) (g : widthGroup G n) :
    IsSectorPauliMatrix s (g.val.val * A * (g⁻¹).val.val) := by
  obtain ⟨hp,U,hu,hU⟩ := h
  let v := parityWidthRepresentation G n e hParity g
  refine ⟨((hParity g).mul hp).mul (hParity g⁻¹),v*U*v⁻¹,?_,?_⟩
  · change tensorZParityRestriction e g.val.val * (U : Mat (parityLabels n e)) *
      tensorZParityRestriction e (g⁻¹).val.val = _
    rw [hu,parityRestriction_mul ((hParity g).mul hp),parityRestriction_mul (hParity g)]
  · have hv : project v ∈ parityProjectiveWidthGroup G n e hParity := ⟨g,rfl⟩
    have hn := normalizer_le_of_characteristic hA hC
      ((parityProjectiveWidthGroup G n e hParity).le_normalizer hv)
    rw [map_mul,map_mul,map_inv]
    exact (Subgroup.mem_normalizer_iff.mp hn _).mp hU

include hA hC in
theorem IsSectorPauliMatrix.placed_gate_conj (h : IsSectorPauliMatrix s A)
    (a : GateApplication G n) : IsSectorPauliMatrix s (a.matrix * A * a.matrix.conjTranspose) :=
  h.width_conj G hParity hA hC ⟨nativeGateUnit a,nativeGateUnit_mem_widthGroup a⟩

include hA hC in
theorem IsSectorPauliMatrix.wire_conj (h : IsSectorPauliMatrix s A) (σ : Equiv.Perm (Fin n)) :
    IsSectorPauliMatrix s (physicalPermutation σ * A * physicalPermutation σ⁻¹) := by
  let g : widthGroup G n := ⟨physicalPermutationHom n σ,physicalPermutation_mem_widthGroup G σ⟩
  have he : (g⁻¹).val.val = physicalPermutation σ⁻¹ :=
    congrArg Units.val (map_inv (physicalPermutationHom n) σ).symm
  have hg : g.val.val = physicalPermutation σ := rfl
  simpa only [he,hg] using h.width_conj G hParity hA hC g

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
