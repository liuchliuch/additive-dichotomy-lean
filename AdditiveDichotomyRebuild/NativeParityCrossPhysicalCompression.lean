import AdditiveDichotomyRebuild.NativeParityCrossCommutant
import AdditiveDichotomyRebuild.NativeParityGlobalSymmetry
import AdditiveDichotomyRebuild.DesignCommutantGenerators
import AdditiveDichotomyRebuild.MultiplicitySliceCompression

/-! Extension by zero on the literal cross sector of the two physical
parity eigenspaces, followed by the mixed-representation trace bridge. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NumberConservingTower NativeParityTranspositionTrace
open NativeExtraspecialOperatorBasis NativeParityOrthogonalGraph DesignCommutantGenerators
open Representation
open scoped BigOperators Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Extension

variable {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]

/-- Coordinate inclusion of the rows selected by an embedding. -/
def inclusionMatrix (p : κ ↪ β) : Matrix β κ ℂ :=
  fun y i => if y = p i then 1 else 0

omit [Fintype κ] [DecidableEq κ] in
private theorem left_inclusion_apply (p : κ ↪ β) (A : Mat β) (y : β) (i : κ) :
    (A * inclusionMatrix p) y i = A y (p i) := by
  simp [inclusionMatrix, Matrix.mul_apply, mul_ite]

omit [Fintype κ] [DecidableEq κ] in
private theorem right_inclusion_transpose_apply (p : κ ↪ β) (A : Mat β) (i : κ) (y : β) :
    ((inclusionMatrix p).transpose * A) i y = A (p i) y := by
  simp [inclusionMatrix, Matrix.mul_apply, Matrix.transpose_apply, ite_mul]

theorem left_intertwines_inclusion (p : κ ↪ β) (A : Mat β)
    (h : ∀ y : β, y ∉ Set.range p → ∀ i : κ, A y (p i) = 0) :
    A * inclusionMatrix p = inclusionMatrix p * A.submatrix p p := by
  ext y i
  rw [left_inclusion_apply]
  by_cases hy : y ∈ Set.range p
  · obtain ⟨j,rfl⟩ := hy
    simp [Matrix.mul_apply, inclusionMatrix, p.injective.eq_iff, ite_mul, Matrix.submatrix_apply]
  · have hnone (j : κ) : y ≠ p j := fun eq => hy ⟨j,eq.symm⟩
    simp [Matrix.mul_apply, inclusionMatrix, hnone, h y hy i]

private theorem right_intertwines_inclusion (p : κ ↪ β) (A : Mat β)
    (h : ∀ y : β, y ∉ Set.range p → ∀ i : κ, A (p i) y = 0) :
    (inclusionMatrix p).transpose * A = A.submatrix p p * (inclusionMatrix p).transpose := by
  ext i y
  rw [right_inclusion_transpose_apply]
  by_cases hy : y ∈ Set.range p
  · obtain ⟨j,rfl⟩ := hy
    simp [Matrix.mul_apply, inclusionMatrix, Matrix.transpose_apply, p.injective.eq_iff,
      mul_ite, Matrix.submatrix_apply]
  · have hnone (j : κ) : y ≠ p j := fun eq => hy ⟨j,eq.symm⟩
    simp [Matrix.mul_apply, inclusionMatrix, Matrix.transpose_apply, hnone, h y hy i]

private def extendCrossMatrix (p : κ ↪ β) (T : Mat κ) : Mat β :=
  inclusionMatrix p * T * (inclusionMatrix p).transpose

omit [Fintype β] in
private theorem submatrix_extendCrossMatrix (p : κ ↪ β) (T : Mat κ) :
    (extendCrossMatrix p T).submatrix p p = T := by
  ext i j
  change (inclusionMatrix p * T * (inclusionMatrix p).transpose) (p i) (p j) = T i j
  calc
    _ = (inclusionMatrix p * T) (p i) j := by
      simp [Matrix.mul_apply, inclusionMatrix, Matrix.transpose_apply, p.injective.eq_iff, mul_ite]
    _ = T i j := by
      simp [Matrix.mul_apply, inclusionMatrix, p.injective.eq_iff, ite_mul]

private theorem extendCrossMatrix_commutes (p : κ ↪ β) (T : Mat κ) (A : Mat β)
    (h₀ : ∀ y : β, y ∉ Set.range p → ∀ i : κ, A y (p i) = 0)
    (h₁ : ∀ y : β, y ∉ Set.range p → ∀ i : κ, A (p i) y = 0)
    (hT : Commute T (A.submatrix p p)) : Commute (extendCrossMatrix p T) A := by
  let J := inclusionMatrix p
  let B := A.submatrix p p
  have hr : J.transpose * A = B * J.transpose := right_intertwines_inclusion p A h₁
  have hl : A * J = J * B := left_intertwines_inclusion p A h₀
  have ht : T * B = B * T := hT.eq
  change (J * T * J.transpose) * A = A * (J * T * J.transpose)
  calc
    _ = (J * T) * (J.transpose * A) := Matrix.mul_assoc _ _ _
    _ = (J * T) * (B * J.transpose) := by rw [hr]
    _ = J * (T * B) * J.transpose := by simp only [Matrix.mul_assoc]
    _ = J * (B * T) * J.transpose := by rw [ht]
    _ = (J * B) * T * J.transpose := by simp only [Matrix.mul_assoc]
    _ = (A * J) * T * J.transpose := by rw [hl]
    _ = _ := by simp only [Matrix.mul_assoc]


theorem inclusionMatrix_compress (p : κ ↪ β) (A : Mat β) :
    MultiplicitySliceCompression.compress (inclusionMatrix p) A = A.submatrix p p := by
  have hJ : (inclusionMatrix p).conjTranspose = (inclusionMatrix p).transpose := by
    ext i y
    by_cases h : y = p i <;> simp [inclusionMatrix,Matrix.conjTranspose_apply,h]
  rw [MultiplicitySliceCompression.compress_apply,hJ,Matrix.mul_assoc]
  ext i j
  simp [Matrix.mul_apply,inclusionMatrix,Matrix.transpose_apply,ite_mul,Matrix.submatrix_apply]

theorem inclusionMatrix_isometry (p : κ ↪ β) :
    (inclusionMatrix p).conjTranspose * inclusionMatrix p = 1 := by
  have he := inclusionMatrix_compress p (1 : Mat β)
  simpa [MultiplicitySliceCompression.compress_apply,Matrix.one_apply,Matrix.submatrix_apply,
    p.injective.eq_iff] using he

/-- Scalar compression of the full commutant gives a scalar commutant on
any coordinate block with no matrix entries connecting it to its complement. -/
theorem scalar_commutant_of_block_compression {α : Type*} (p : κ ↪ β) (A : α → Mat β)
    (h₀ : ∀ g y, y ∉ Set.range p → ∀ i, A g y (p i) = 0)
    (h₁ : ∀ g y, y ∉ Set.range p → ∀ i, A g (p i) y = 0)
    (hcomp : ∀ T : Mat β, (∀ g, Commute T (A g)) →
      ∃ c : ℂ, T.submatrix p p = c • 1)
    (T : Mat κ) (hT : ∀ g, Commute T ((A g).submatrix p p)) :
    ∃ c : ℂ, T = c • 1 := by
  let E := extendCrossMatrix p T
  have hE (g : α) : Commute E (A g) :=
    extendCrossMatrix_commutes p T (A g) (h₀ g) (h₁ g) (hT g)
  obtain ⟨c,hc⟩ := hcomp E hE
  exact ⟨c,(submatrix_extendCrossMatrix p T).symm.trans hc⟩

end Extension

/-- Coordinates of the original even-odd block of the physical
tensor square. -/
def crossParityEmbedding {n : ℕ} {ι : Type*}
    (e₀ : ι ≃ parityLabels n 0) (e₁ : ι ≃ parityLabels n 1) :
    (ι × ι) ↪ (Bits n × Bits n) where
  toFun x := ((e₀ x.1).val,(e₁ x.2).val)
  inj' := by
    intro x y h
    apply Prod.ext
    · exact e₀.injective (Subtype.ext (congrArg Prod.fst h))
    · exact e₁.injective (Subtype.ext (congrArg Prod.snd h))

private theorem mem_range_crossParityEmbedding {n : ℕ} {ι : Type*}
    (e₀ : ι ≃ parityLabels n 0) (e₁ : ι ≃ parityLabels n 1) (y : Bits n × Bits n) :
    y ∈ Set.range (crossParityEmbedding e₀ e₁) ↔
      weight y.1 % 2 = (0 : Bit).val ∧ weight y.2 % 2 = (1 : Bit).val := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(e₀ x.1).property,(e₁ x.2).property⟩
  · rintro ⟨h₀,h₁⟩
    refine ⟨(e₀.symm ⟨y.1,h₀⟩,e₁.symm ⟨y.2,h₁⟩),Prod.ext ?_ ?_⟩
    · exact congrArg Subtype.val (e₀.apply_symm_apply ⟨y.1,h₀⟩)
    · exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y.2,h₁⟩)

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (G : GateLibrary) (e₀ : ι ≃ parityLabels n 0) (e₁ : ι ≃ parityLabels n 1)
variable (hParity : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n))

include hParity in
/-- Restriction matrices may be supplied in any common coordinates.
If compression of the full tensor commutant is scalar on the cross
block, then the original action on maps between the two sectors is
irreducible. -/
theorem offDiagonal_irreducible_of_original_cross_compression_scalar [Fintype (widthGroup G n)]
    (u v : widthGroup G n →* MatUnit ι)
    (hu : ∀ g, (u g : Mat ι) =
      (g.val.val : QubitMatrix n).submatrix (Subtype.val ∘ e₀) (Subtype.val ∘ e₀))
    (hv : ∀ g, (v g : Mat ι) =
      (g.val.val : QubitMatrix n).submatrix (Subtype.val ∘ e₁) (Subtype.val ∘ e₁))
    (hcross : ∀ T : Mat (Bits n × Bits n),
      (∀ g : widthGroup G n, Commute T
        ((g.val.val : QubitMatrix n) ⊗ₖ (g.val.val : QubitMatrix n))) →
      ∃ c : ℂ, T.submatrix (crossParityEmbedding e₀ e₁) (crossParityEmbedding e₀ e₁) = c • 1) :
    IsIrreducible (offDiagonal u v) := by
  apply offDiagonal_irreducible_of_scalar_cross_tensor_commutant
  intro T hT
  let p := crossParityEmbedding e₀ e₁
  let X := extendCrossMatrix p T
  have hX (g : widthGroup G n) : Commute X
      ((g.val.val : QubitMatrix n) ⊗ₖ (g.val.val : QubitMatrix n)) := by
    let A := (g.val.val : QubitMatrix n)
    have hA : PreservesPhysicalParity A := hParity g
    have hBlock : (A ⊗ₖ A).submatrix p p = (u g : Mat ι) ⊗ₖ (v g : Mat ι) := by
      rw [hu, hv]
      rfl
    apply extendCrossMatrix_commutes
    · intro y hy i
      have hn := (mem_range_crossParityEmbedding e₀ e₁ y).not.mp hy
      push Not at hn
      change A y.1 (e₀ i.1).val * A y.2 (e₁ i.2).val = 0
      by_cases hy₀ : weight y.1 % 2 = (0 : Bit).val
      · have hy₁ := hn hy₀
        have hz := hA y.2 (e₁ i.2).val (fun he => hy₁ (he.trans (e₁ i.2).property))
        rw [hz,mul_zero]
      · have hz := hA y.1 (e₀ i.1).val (fun he => hy₀ (he.trans (e₀ i.1).property))
        rw [hz,zero_mul]
    · intro y hy i
      have hn := (mem_range_crossParityEmbedding e₀ e₁ y).not.mp hy
      push Not at hn
      change A (e₀ i.1).val y.1 * A (e₁ i.2).val y.2 = 0
      by_cases hy₀ : weight y.1 % 2 = (0 : Bit).val
      · have hy₁ := hn hy₀
        have hz := hA (e₁ i.2).val y.2 (fun he => hy₁ (he.symm.trans (e₁ i.2).property))
        rw [hz,mul_zero]
      · have hz := hA (e₀ i.1).val y.1 (fun he => hy₀ (he.symm.trans (e₀ i.1).property))
        rw [hz,zero_mul]
    · rw [hBlock]
      exact hT g
  obtain ⟨c,hc⟩ := hcross X hX
  exact ⟨c, (submatrix_extendCrossMatrix p T).symm.trans hc⟩

include hParity in
/-- It is enough to verify scalar compression on each spanning generator
of the full commutant. -/
theorem offDiagonal_irreducible_of_original_cross_generators [Fintype (widthGroup G n)]
    (u v : widthGroup G n →* MatUnit ι)
    (hu : ∀ g, (u g : Mat ι) =
      (g.val.val : QubitMatrix n).submatrix (Subtype.val ∘ e₀) (Subtype.val ∘ e₀))
    (hv : ∀ g, (v g : Mat ι) =
      (g.val.val : QubitMatrix n).submatrix (Subtype.val ∘ e₁) (Subtype.val ∘ e₁))
    (S : Set (Mat (Bits n × Bits n)))
    (hS : pairCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) ≤ Submodule.span ℂ S)
    (hcompress : ∀ T ∈ S, ∃ c : ℂ,
      T.submatrix (crossParityEmbedding e₀ e₁) (crossParityEmbedding e₀ e₁) = c • 1) :
    IsIrreducible (offDiagonal u v) := by
  apply offDiagonal_irreducible_of_original_cross_compression_scalar G e₀ e₁ hParity u v hu hv
  intro T hT
  let p := crossParityEmbedding e₀ e₁
  let C : Mat (Bits n × Bits n) →ₗ[ℂ] Mat (ι × ι) :=
    { toFun := fun A => Matrix.submatrix A p p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : Submodule.span ℂ S ≤ (ℂ ∙ (1 : Mat (ι × ι))).comap C := by
    apply Submodule.span_le.mpr
    intro A hA
    obtain ⟨c,hc⟩ := hcompress A hA
    exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
  have hmem : T ∈ pairCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) :=
    (mem_pairCommutant_iff _ _).mpr (fun g => (hT g).eq)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hle (hS hmem))
  exact ⟨c,hc.symm⟩


section SourceGenerators

open OneSitePauliAlgebra (pauliZ)
open MultiplicitySliceCompression (sourceGenerator outer)

omit [Fintype ι] [Nonempty ι] in
private theorem totalZ_compression_scalar {e : Bit} (f : ι ≃ parityLabels n e) :
    (tensorPower pauliZ n).submatrix (Subtype.val ∘ f) (Subtype.val ∘ f) =
      ((-1 : ℂ) ^ e.val) • (1 : Mat ι) := by
  classical
  ext i j
  change tensorPower pauliZ n (f i).val (f j).val = ((-1 : ℂ) ^ e.val) • (1 : Mat ι) i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.one_apply_eq, smul_eq_mul, mul_one] using
      (tensorZ_diag_eq_iff_parity (f i).val e).mpr (f i).property
  · have hne : (f i).val ≠ (f j).val := fun h => hij (f.injective (Subtype.ext h))
    simp [tensorZ_apply, hne, hij]

omit [Fintype ι] [Nonempty ι] in
theorem identity_compression {e : Bit} (f : ι ≃ parityLabels n e) :
    (1 : QubitMatrix n).submatrix (Subtype.val ∘ f) (Subtype.val ∘ f) = (1 : Mat ι) := by
  classical
  ext i j
  simp [Matrix.one_apply, Matrix.submatrix_apply, Function.comp_apply, Subtype.val_inj, f.injective.eq_iff]

omit [Fintype ι] [Nonempty ι] in
theorem scalar_axis_compression {e : Bit} (f : ι ≃ parityLabels n e)
    {T : QubitMatrix n} (hT : ∃ a b : ℂ, T = a • 1 + b • tensorPower pauliZ n) :
    ∃ c : ℂ, T.submatrix (Subtype.val ∘ f) (Subtype.val ∘ f) = c • (1 : Mat ι) := by
  obtain ⟨a,b,rfl⟩ := hT
  refine ⟨a + b * (-1)^e.val, ?_⟩
  change a • (1 : QubitMatrix n).submatrix (Subtype.val ∘ f) (Subtype.val ∘ f) +
      b • (tensorPower pauliZ n).submatrix (Subtype.val ∘ f) (Subtype.val ∘ f) = _
  rw [identity_compression, totalZ_compression_scalar, smul_smul, add_smul]

private theorem scalar_axis_preserves_parity {T : QubitMatrix n}
    (hT : ∃ a b : ℂ, T = a • 1 + b • tensorPower pauliZ n) : PreservesPhysicalParity T := by
  obtain ⟨a,b,rfl⟩ := hT
  apply (preservesPhysicalParity_iff_totalZ _).2
  change (a • 1 + b • tensorPower pauliZ n) * tensorPower pauliZ n =
    tensorPower pauliZ n * (a • 1 + b • tensorPower pauliZ n)
  simp [add_mul, mul_add]

include hParity in
/-- In the one-axis source span, the ordinary products of axis
tensors restrict as scalars, the flipped products leave the cross block,
and the Bell outer products are zero there. -/
theorem offDiagonal_irreducible_of_one_axis_source_span [Fintype (widthGroup G n)]
    {α β : Type*} (u v : widthGroup G n →* MatUnit ι)
    (hu : ∀ g, (u g : Mat ι) =
      (g.val.val : QubitMatrix n).submatrix (Subtype.val ∘ e₀) (Subtype.val ∘ e₀))
    (hv : ∀ g, (v g : Mat ι) =
      (g.val.val : QubitMatrix n).submatrix (Subtype.val ∘ e₁) (Subtype.val ∘ e₁))
    (A : α → QubitMatrix n) (B : β → PairVector (Bits n))
    (hA : ∀ a, ∃ c d : ℂ, A a = c • 1 + d • tensorPower pauliZ n)
    (hB : ∀ b (y x : Bits n), weight y % 2 ≠ weight x % 2 → B b (y,x) = 0)
    (hS : pairCommutant (fun g : widthGroup G n => (g.val.val : QubitMatrix n)) ≤
      Submodule.span ℂ (Set.range (sourceGenerator A B))) :
    IsIrreducible (offDiagonal u v) := by
  apply offDiagonal_irreducible_of_original_cross_generators G e₀ e₁ hParity u v hu hv _ hS
  rintro _ ⟨((⟨a,b⟩ | ⟨a,b⟩) | ⟨c,d⟩),rfl⟩
  · obtain ⟨c₀,h₀⟩ := scalar_axis_compression e₀ (hA a)
    obtain ⟨c₁,h₁⟩ := scalar_axis_compression e₁ (hA b)
    refine ⟨c₀*c₁, ?_⟩
    change ((A a).submatrix (Subtype.val ∘ e₀) (Subtype.val ∘ e₀)) ⊗ₖ
      ((A b).submatrix (Subtype.val ∘ e₁) (Subtype.val ∘ e₁)) = _
    rw [h₀,h₁,Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.one_kronecker_one,smul_smul]
  · refine ⟨0, ?_⟩
    simp only [zero_smul]
    ext i j
    change (((A a : Mat (Bits n)) ⊗ₖ (A b : Mat (Bits n))) *
      (flipMatrix : Mat (Bits n × Bits n))) (crossParityEmbedding e₀ e₁ i)
      (crossParityEmbedding e₀ e₁ j) = 0
    rw [mul_flip_apply]
    change (A a) (e₀ i.1).val (e₁ j.2).val * (A b) (e₁ i.2).val (e₀ j.1).val = 0
    have hneq : weight (e₀ i.1).val % 2 ≠ weight (e₁ j.2).val % 2 := by
      rw [(e₀ i.1).property,(e₁ j.2).property]
      decide
    rw [scalar_axis_preserves_parity (hA a) _ _ hneq,zero_mul]
  · refine ⟨0, ?_⟩
    simp only [zero_smul]
    ext i j
    change B c ((e₀ i.1).val,(e₁ i.2).val) * star (B d ((e₀ j.1).val,(e₁ j.2).val)) = 0
    have hneq : weight (e₀ i.1).val % 2 ≠ weight (e₁ i.2).val % 2 := by
      rw [(e₀ i.1).property,(e₁ i.2).property]
      decide
    rw [hB c _ _ hneq,zero_mul]

end SourceGenerators

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
