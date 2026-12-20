import AdditiveDichotomyRebuild.NativeExtraspecialPauliFrame

/-! The same bilinear pairing gives one label-aligned projective frame. -/
namespace AdditiveDichotomyRebuild.NativeParityOrthogonalGraph

open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeExtraspecialPauliFrame
open NativePauliGeneratorFrame NativeSymplecticPauliNormalization
open NativeCanonicalPauliFrame GateSemantics PauliNormalForm
open FiniteBinarySymplecticBasis Module

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P] {n : ℕ}

private def basisLabel : Fin n ⊕ Fin n → BinaryLabel n
  | .inl i => (⟨basisBits i⟩,1)
  | .inr i => (1,⟨basisBits i⟩)

private theorem projective_frame_on_basis (s : System P (Bits n))
    [Fact (∀ p : P, p * p = 1)] (b : Basis (Fin n ⊕ Fin n) F₂ (Additive P))
    (hee : ∀ i j, (s.pairing (b (Sum.inl i)).toMul (b (Sum.inl j)).toMul : ℂ) = 1)
    (hff : ∀ i j, (s.pairing (b (Sum.inr i)).toMul (b (Sum.inr j)).toMul : ℂ) = 1)
    (hfe : ∀ i j, (s.pairing (b (Sum.inr i)).toMul (b (Sum.inl j)).toMul : ℂ) =
      if i = j then -1 else 1) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∀ j,
      labelProjective s (b j).toMul =
        projectiveConjugation W (project (standardRepresentative (basisLabel j))) := by
  obtain ⟨R,hRsq,hRproj,hRcross⟩ := exists_involution_representatives s (Fact.out : ∀ p : P, p*p=1)
  let X : Fin n → Matrix.unitaryGroup (Bits n) ℂ := fun i => R (b (Sum.inl i)).toMul
  let Z : Fin n → Matrix.unitaryGroup (Bits n) ℂ := fun i => R (b (Sum.inr i)).toMul
  have hXX (i j) : (X i).val * (X j).val = (X j).val * (X i).val := by
    simpa only [hee, one_smul] using hRcross (b (Sum.inl i)).toMul (b (Sum.inl j)).toMul
  have hZZ (i j) : (Z i).val * (Z j).val = (Z j).val * (Z i).val := by
    simpa only [hff, one_smul] using hRcross (b (Sum.inr i)).toMul (b (Sum.inr j)).toMul
  have hXZ (i j) : (X i).val * (Z j).val =
      (if i = j then (-1 : ℂ) else 1) • ((Z j).val * (X i).val) := by
    simpa only [hfe, eq_comm] using hRcross (b (Sum.inl i)).toMul (b (Sum.inr j)).toMul
  obtain ⟨W,hW⟩ := generators_standard_frame X Z (fun _ => hRsq _) (fun _ => hRsq _) hXX hZZ hXZ
  refine ⟨W,fun j => ?_⟩
  rcases j with i | i
  · have h : (X i).val = W.val * (standardRepresentative (basisLabel (Sum.inl i)) : QubitMatrix n) *
        W.val.conjTranspose := by
      simpa only [basisLabel,standardRepresentative_val,mask_one_bits,normalMatrix_xPauli] using (hW i).1
    exact (hRproj _).symm.trans (project_unitary_conjugation W (X i) _ h)
  · have h : (Z i).val = W.val * (standardRepresentative (basisLabel (Sum.inr i)) : QubitMatrix n) *
        W.val.conjTranspose := by
      simpa only [basisLabel,standardRepresentative_val,mask_one_bits,normalMatrix_zPauli] using (hW i).2
    exact (hRproj _).symm.trans (project_unitary_conjugation W (Z i) _ h)

theorem exists_projective_alignment (s t : System P (Bits n))
    (h2 : ∀ p : P, p*p=1) (hpair : s.pairing = t.pairing) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, ∀ p : P,
      project (t.representative p) = projectiveConjugation W (project (s.representative p)) := by
  let : Fact (∀ p : P, p * p = 1) := ⟨h2⟩
  obtain ⟨b,hee,hff,_,hfe⟩ := physical_symplectic_basis s
  obtain ⟨U,hU⟩ := projective_frame_on_basis s b hee hff hfe
  obtain ⟨V,hV⟩ := projective_frame_on_basis t b
    (by rw [← hpair]; exact hee) (by rw [← hpair]; exact hff) (by rw [← hpair]; exact hfe)
  let W := V * U⁻¹
  let A := labelProjective t
  let B := (projectiveConjugation W).comp (labelProjective s)
  have htop : A.eqLocus B = ⊤ := by
    apply subgroup_eq_top_of_basis b
    intro j
    change labelProjective t (b j).toMul =
      projectiveConjugation W (labelProjective s (b j).toMul)
    rw [hU,hV]
    simp only [W,projectiveConjugation_apply,map_mul,map_inv]
    group
  refine ⟨W,fun p => ?_⟩
  have hp : p ∈ A.eqLocus B := htop ▸ Subgroup.mem_top p
  exact hp

end
end AdditiveDichotomyRebuild.NativeParityOrthogonalGraph
