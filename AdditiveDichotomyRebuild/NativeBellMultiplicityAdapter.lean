import AdditiveDichotomyRebuild.NativeBellCharacterBridge

/-!
# Native Bell characters on actual invariant bulk and multiplicity slices

The physical embedding and the bulk span remain explicit. In particular a
bulk-supported physical span is never substituted for the full physical
commutant. The common Bell character is proved from native projector
solutions by NativeBellCharacterBridge, then transported to the bulk.
-/
namespace AdditiveDichotomyRebuild.NativeBellMultiplicityAdapter

open GateSemantics ProjectiveTower TensorSquareReduction
open NativeBellCharacterBridge MultiplicitySliceCompression DesignCommutantGenerators
open scoped Matrix Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {v m : Type*} [Fintype v] [DecidableEq v] [Fintype m] [DecidableEq m]

/-- Bell vectors restricted by the actual doubled orthogonal inclusion. -/
def bulkBellVector {G : GateLibrary} {n : ℕ} (K : Matrix (Bits n) v ℂ)
    (B : NativeBellForm G) : PairVector v :=
  (pairInclusion K).conjTranspose.mulVec (bellVector B n)

/-- The one common physical character survives every invariant orthogonal
bulk restriction, even if individual restricted Bell vectors vanish. -/
theorem exists_common_bulkCharacter (G : GateLibrary) (hexact : HasExactUnaryCharacters G)
    (n : ℕ) (ρ : widthGroup G n →* Matrix.unitaryGroup v ℂ)
    (K : Matrix (Bits n) v ℂ)
    (hK : ∀ u, (widthUnitaryRepresentation G n u).val * K = K * (ρ u).val) :
    ∃ ξ : widthGroup G n →* ℂˣ, ∀ (B : NativeBellForm G) (u : widthGroup G n),
      (tensorSquareMatrix (ρ u).val).mulVec (bulkBellVector K B) =
        (ξ u : ℂ) • bulkBellVector K B := by
  obtain ⟨ξ, hξ⟩ := exists_common_widthCharacter hexact n
  refine ⟨ξ, fun B u => ?_⟩
  change (tensorSquareMatrix (ρ u).val).mulVec
      ((pairInclusion K).conjTranspose.mulVec (bellVector B n)) = _
  rw [Matrix.mulVec_mulVec,
    ← pair_adjoint_intertwines (widthUnitaryRepresentation G n) ρ K hK u,
    ← Matrix.mulVec_mulVec]
  change (pairInclusion K).conjTranspose.mulVec
    ((tensorSquareMatrix (u.val : QubitMatrix n)).mulVec (bellVector B n)) = _
  rw [hξ B u, Matrix.mulVec_smul]
  rfl

/-- Exact unary characters give a common character for the restricted Bell
vectors. The scalar compression of the single-copy family and the
spanning bound on the bulk two-copy commutant are hypotheses. -/
theorem native_pairCommutant_eq_unitary_or_form {α : Type*}
    (G : GateLibrary) (hexact : HasExactUnaryCharacters G) (n : ℕ)
    (ρ : widthGroup G n →* Matrix.unitaryGroup v ℂ)
    (σ : widthGroup G n →* Matrix.unitaryGroup m ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation σ)]
    (K : Matrix (Bits n) v ℂ)
    (hK : ∀ u, (widthUnitaryRepresentation G n u).val * K = K * (ρ u).val)
    (J : Matrix v m ℂ) (hiso : J.conjTranspose * J = 1)
    (hJ : ∀ u, (ρ u).val * J = J * (σ u).val)
    (A : α → Matrix v v ℂ)
    (hscalar : ∀ a, ∃ c : ℂ, compress J (A a) = c • (1 : Matrix m m ℂ))
    (hspan : pairCommutant (fun u => (ρ u).val) ≤
      Submodule.span ℂ (Set.range (sourceGenerator A (bulkBellVector (G := G) K)))) :
    ∃ ξ : widthGroup G n →* ℂˣ,
      pairCommutant (fun u => (σ u).val) = unitarySpan ∨
        ∃ B : NativeBellForm G, compressedBell J (bulkBellVector K B) ≠ 0 ∧
          compressedBell J (bulkBellVector K B) ∈ MultiplicityBellForms.tensorSpace σ ξ ∧
          IsUnit (compressedBell J (bulkBellVector K B)) ∧
          ((compressedBell J (bulkBellVector K B)).transpose = compressedBell J (bulkBellVector K B) ∨
            (compressedBell J (bulkBellVector K B)).transpose = -compressedBell J (bulkBellVector K B)) ∧
          (Matrix.toLin' (contraction (vec (compressedBell J (bulkBellVector K B))))).range =
            Submodule.span ℂ {vec (compressedBell J (bulkBellVector K B))} ∧
          pairCommutant (fun u => (σ u).val) =
            formSpan (vec (compressedBell J (bulkBellVector K B))) := by
  obtain ⟨ξ, hbell⟩ := exists_common_bulkCharacter G hexact n ρ K hK
  exact ⟨ξ, pairCommutant_eq_unitary_or_form ρ σ ξ J hiso hJ A
    (bulkBellVector K) hscalar hspan hbell⟩

/-- The source family itself commutes with actual tensor-square compression;
there is no basis-generation assumption hidden in this identity. -/
theorem compress_sourceGenerator {r : Type*} [Fintype r] [DecidableEq r]
    {α β : Type*} (K : Matrix r v ℂ) (A : α → Matrix r r ℂ)
    (b : β → PairVector r) (k : ((α × α) ⊕ (α × α)) ⊕ (β × β)) :
    compress (pairInclusion K) (sourceGenerator A b k) =
      sourceGenerator (fun a => compress K (A a))
        (fun i => (pairInclusion K).conjTranspose.mulVec (b i)) k := by
  rcases k with ((⟨a, c⟩ | ⟨a, c⟩) | ⟨i, j⟩)
  · exact compress_kronecker K (A a) (A c)
  · change compress (pairInclusion K) ((A a ⊗ₖ A c) * flipMatrix) = _
    rw [compress_mul_flip, compress_kronecker]
    rfl
  · exact compress_outer (pairInclusion K) (b i) (b j)

section SupportedSpan
variable {H r : Type*} [Group H] [Fintype r] [DecidableEq r]

/-- Compressing a physically supported sandwich removes both projection
factors, by the actual isometry equations. -/
theorem compress_projection_sandwich (K : Matrix r v ℂ)
    (hK : K.conjTranspose * K = 1) (X : Matrix r r ℂ) :
    compress K ((K * K.conjTranspose) * X * (K * K.conjTranspose)) = compress K X := by
  change K.conjTranspose * ((K * K.conjTranspose) * X * (K * K.conjTranspose)) * K =
    K.conjTranspose * X * K
  calc
    _ = (K.conjTranspose * K) * (K.conjTranspose * X * K) * (K.conjTranspose * K) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hK, Matrix.one_mul, Matrix.mul_one]

/-- A supported physical second-bulk span yields the full commutant span
on its invariant bulk coordinates. Extension by zero and BOTH support
identities are derived from K†K=I rather than postulated. -/
theorem pairCommutant_le_of_supported_span {α : Type*}
    (ρ : H →* Matrix.unitaryGroup r ℂ) (σ : H →* Matrix.unitaryGroup v ℂ)
    (K : Matrix r v ℂ) (hiso : K.conjTranspose * K = 1)
    (hK : ∀ g, (ρ g).val * K = K * (σ g).val)
    (F : α → PairMatrix r)
    (hspan : ∀ X : PairMatrix r,
      (∀ g, tensorSquareMatrix (ρ g).val * X = X * tensorSquareMatrix (ρ g).val) →
      pairInclusion (K * K.conjTranspose) * X = X →
      X * pairInclusion (K * K.conjTranspose) = X →
      X ∈ Submodule.span ℂ (Set.range fun a =>
        pairInclusion (K * K.conjTranspose) * F a * pairInclusion (K * K.conjTranspose))) :
    pairCommutant (fun g => (σ g).val) ≤
      Submodule.span ℂ (Set.range fun a => compress (pairInclusion K) (F a)) := by
  intro T hT
  let L := pairInclusion K
  have hL : L.conjTranspose * L = 1 := pairInclusion_isometry K hiso
  have hP : pairInclusion (K * K.conjTranspose) = L * L.conjTranspose := by
    rw [pairInclusion_mul, ← pairInclusion_adjoint]
  have hext := extend_mem_pairCommutant ρ σ K hK hT
  have hl : pairInclusion (K * K.conjTranspose) * extend L T = extend L T := by
    rw [hP]
    change (L * L.conjTranspose) * (L * T * L.conjTranspose) = L * T * L.conjTranspose
    calc
      _ = L * (L.conjTranspose * L) * T * L.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, Matrix.mul_one]
  have hr : extend L T * pairInclusion (K * K.conjTranspose) = extend L T := by
    rw [hP]
    change (L * T * L.conjTranspose) * (L * L.conjTranspose) = L * T * L.conjTranspose
    calc
      _ = L * T * (L.conjTranspose * L) * L.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, Matrix.mul_one]
  have hs := hspan (extend L T) (fun g => (hext g).symm) hl hr
  have hcompress : compress L (extend L T) ∈
      Submodule.span ℂ (Set.range fun a => compress L (F a)) := by
    generalize hY : extend L T = Y at hs ⊢
    clear hY
    induction hs using Submodule.span_induction with
    | mem X hX =>
        obtain ⟨a, rfl⟩ := hX
        rw [hP, compress_projection_sandwich L hL]
        exact Submodule.subset_span ⟨a, rfl⟩
    | zero => simpa only [map_zero] using Submodule.zero_mem _
    | add X Y hX hY ihX ihY => simpa only [map_add] using Submodule.add_mem _ ihX ihY
    | smul c X hX ih => simpa only [map_smul] using Submodule.smul_mem _ c ih
  simpa only [compress_extend L hL] using hcompress

end SupportedSpan

/-- Direct actual-width specialization of the supported-span transport.
The physical premise has BOTH bulk support equations. Its conclusion is
exactly the source-family span on the bulk coordinates used above. -/
theorem native_bulk_source_span {α : Type*} (G : GateLibrary) (n : ℕ)
    (ρ : widthGroup G n →* Matrix.unitaryGroup v ℂ)
    (K : Matrix (Bits n) v ℂ) (hiso : K.conjTranspose * K = 1)
    (hK : ∀ u, (widthUnitaryRepresentation G n u).val * K = K * (ρ u).val)
    (A : α → QubitMatrix n)
    (hspan : ∀ X : PairMatrix (Bits n),
      (∀ u : widthGroup G n,
        tensorSquareMatrix (u.val : QubitMatrix n) * X =
          X * tensorSquareMatrix (u.val : QubitMatrix n)) →
      pairInclusion (K * K.conjTranspose) * X = X →
      X * pairInclusion (K * K.conjTranspose) = X →
      X ∈ Submodule.span ℂ (Set.range fun k =>
        pairInclusion (K * K.conjTranspose) *
          sourceGenerator A (fun B : NativeBellForm G => bellVector B n) k *
            pairInclusion (K * K.conjTranspose))) :
    pairCommutant (fun u => (ρ u).val) ≤
      Submodule.span ℂ (Set.range (sourceGenerator (fun a => compress K (A a))
        (bulkBellVector (G := G) K))) := by
  have h := pairCommutant_le_of_supported_span (widthUnitaryRepresentation G n) ρ K hiso hK
    (sourceGenerator A (fun B : NativeBellForm G => bellVector B n)) hspan
  change pairCommutant (fun u => (ρ u).val) ≤
    Submodule.span ℂ (Set.range fun k =>
      sourceGenerator (fun a => compress K (A a))
        (fun B : NativeBellForm G => (pairInclusion K).conjTranspose.mulVec (bellVector B n)) k)
  simpa only [compress_sourceGenerator] using h

end
end AdditiveDichotomyRebuild.NativeBellMultiplicityAdapter
