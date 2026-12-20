import AdditiveDichotomyRebuild.NativeParitySectorRayAlgebra
import AdditiveDichotomyRebuild.NativeFrameTowerTransport
import AdditiveDichotomyRebuild.StandardQuantumToffoli
import AdditiveDichotomyRebuild.PauliSamplingCoordinates

/-! A single translated Pauli tensor and a spectator recover every
equatorial pair from the original physical wire permutations. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower PauliSamplingCoordinates
open NativeParityTranspositionTrace NativeExtraspecialOperatorBasis
open CommonUnaryFrame GlobalCommonDiagonal NativeFrameTowerTransport
open ProductProjectorTomography LocalAdjointProductRigidity
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- The physical equatorial axis sent to X by the given unary frame. -/
def frameEquatorialX (V : UnaryFrame) : UnaryMatrix :=
  V.matrix * pauliX * V.matrix.conjTranspose

@[simp] theorem unaryConj_frameEquatorialX (V : UnaryFrame) :
    unaryConj V (frameEquatorialX V) = pauliX := by
  calc
    _ = (V.matrix.conjTranspose * V.matrix) * pauliX *
        (V.matrix.conjTranspose * V.matrix) := by
      simp only [unaryConj,frameEquatorialX,mul_assoc]
    _ = _ := by simp [V.unitary.1]

theorem inFrame_siteEquatorialX (V : UnaryFrame) {n : ℕ} (i : Fin n) :
    inFrame V (siteOperator i (frameEquatorialX V)) = xPauli i := by
  rw [inFrame_siteOperator,unaryConj_frameEquatorialX,
    NativeFiniteTowerCliffordAssemblyNormalizer.siteOperator_pauliX]

private theorem inFrame_zPauli_of_aligned (V : UnaryFrame) (hV : unaryConj V pauliZ = pauliZ)
    {n : ℕ} (i : Fin n) : inFrame V (zPauli i) = zPauli i := by
  rw [← siteOperator_pauliZ, inFrame_siteOperator,hV,siteOperator_pauliZ]

private theorem physicalPermutation_tensor_conj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Fin n → UnaryMatrix) :
    physicalPermutation σ * tensor A * physicalPermutation σ⁻¹ =
      tensor (fun i => A (σ.symm i)) := by
  classical
  ext y x
  change (permutationMatrix (wireAction σ) * tensor A *
      permutationMatrix (wireAction σ⁻¹)) y x = _
  rw [show wireAction σ⁻¹ = (wireAction σ)⁻¹ from map_inv (wireActionHom n) σ,
    permutationMatrix_conjugate_apply]
  simp only [tensor,wireAction_symm_apply]
  exact Fintype.prod_equiv σ _ _ (fun i => by rw [Equiv.symm_apply_apply])

private theorem physicalPermutation_mul_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    physicalPermutation σ * physicalPermutation σ⁻¹ = 1 := by
  rw [← physicalPermutationHom_val,← physicalPermutationHom_val,← Units.val_mul,
    ← map_mul,mul_inv_cancel,map_one]
  rfl

private theorem product_siteOperators {n : ℕ} (i j : Fin n) (hij : i ≠ j) (A B : UnaryMatrix) :
    siteOperator i A * siteOperator j B =
      tensor (fun k => if k = i then A else if k = j then B else 1) := by
  classical
  change tensor (siteFactors i A) * tensor (siteFactors j B) = _
  rw [← tensor_mul]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k
    simp [siteFactors,hij]
  by_cases hj : k = j
  · subst k
    simp [siteFactors,hi]
  simp [siteFactors,hi,hj]

private theorem pauli_mul_swapped {n : ℕ} (q : Label n) {i j : Fin n}
    (hij : i ≠ j) (hj : q j = 0) :
    pauli q * pauli (fun k => q (Equiv.swap i j k)) =
      siteOperator i (unaryPauli (q i)) * siteOperator j (unaryPauli (q i)) := by
  classical
  rw [product_siteOperators i j hij]
  change tensor (fun k => unaryPauli (q k)) * tensor (fun k => unaryPauli (q (Equiv.swap i j k))) = _
  rw [← tensor_mul]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k
    simp [Equiv.swap_apply_left,hj,unaryPauli]
  by_cases hk : k = j
  · subst k
    simp [Equiv.swap_apply_right,hj,hi,unaryPauli]
  simp [hi,hk,Equiv.swap_apply_of_ne_of_ne hi hk]

private theorem equatorialY_pair_mul_Z_pair {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (siteOperator i pauliY * siteOperator j pauliY) * (zPauli i * zPauli j) =
      (-1 : ℂ) • (xPauli i * xPauli j) := by
  classical
  rw [← siteOperator_pauliZ i,← siteOperator_pauliZ j,
    ← NativeFiniteTowerCliffordAssemblyNormalizer.siteOperator_pauliX i,
    ← NativeFiniteTowerCliffordAssemblyNormalizer.siteOperator_pauliX j]
  have he : pauliY * pauliZ = Complex.I • pauliX := by
    ext x y
    fin_cases x <;> fin_cases y <;> norm_num [pauliY,pauliZ,pauliX,Matrix.mul_apply,Fin.sum_univ_succ]
  calc
    _ = (siteOperator i pauliY * siteOperator i pauliZ) *
        (siteOperator j pauliY * siteOperator j pauliZ) := by
      simp only [mul_assoc,← mul_assoc (siteOperator j pauliY) (siteOperator i pauliZ),
        siteOperator_commute hij.symm pauliY pauliZ]
    _ = _ := by
      rw [← siteOperator_mul,← siteOperator_mul,he,siteOperator_complex_smul,siteOperator_complex_smul,
        Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,Complex.I_sq]

private theorem conjugate_siteOperator {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin n) (A : UnaryMatrix) :
    physicalPermutation σ * siteOperator i A * physicalPermutation σ⁻¹ =
      siteOperator (σ i) A := by
  classical
  change physicalPermutation σ * tensor (siteFactors i A) * physicalPermutation σ⁻¹ =
    tensor (siteFactors (σ i) A)
  rw [physicalPermutation_tensor_conj]
  congr 1
  funext k
  simp [siteFactors,Equiv.symm_apply_eq]

private theorem conjugate_sitePair {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : Fin n) (A : UnaryMatrix) :
    physicalPermutation σ * (siteOperator i A * siteOperator j A) * physicalPermutation σ⁻¹ =
      siteOperator (σ i) A * siteOperator (σ j) A := by
  rw [← conjugate_siteOperator σ i A,← conjugate_siteOperator σ j A]
  have h := physicalPermutation_mul_inv σ⁻¹
  rw [inv_inv] at h
  simp only [mul_assoc,← mul_assoc (physicalPermutation σ⁻¹),h,one_mul]

section
variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
variable {n : ℕ} {e : Bit} [Nonempty (parityLabels n e)]
variable {s : System P (parityLabels n e)} (V : UnaryFrame)

private def InSectorFrame (A : QubitMatrix n) : Prop :=
  ∃ B : QubitMatrix n, IsSectorPauliMatrix s B ∧ inFrame V B = A

private theorem InSectorFrame.mul {A B : QubitMatrix n}
    (ha : InSectorFrame (s := s) V A) (hb : InSectorFrame (s := s) V B) :
    InSectorFrame (s := s) V (A * B) := by
  obtain ⟨M,hM,rfl⟩ := ha
  obtain ⟨N,hN,rfl⟩ := hb
  exact ⟨M*N,hM.mul hN,GlobalCommonDiagonal.inFrame_mul _ _ _⟩

private theorem InSectorFrame.smul {A : QubitMatrix n}
    (ha : InSectorFrame (s := s) V A) (c : ℂˣ) :
    InSectorFrame (s := s) V ((c : ℂ) • A) := by
  obtain ⟨M,hM,rfl⟩ := ha
  exact ⟨(c:ℂ) • M,hM.smul c,CommonUnaryFrame.inFrame_smul _ _ _⟩

private theorem InSectorFrame.wire_conj {A : QubitMatrix n}
    (ha : InSectorFrame (s := s) V A) (G : GateLibrary)
    (hParity : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n))
    (hA : representedPauli s ≤ parityProjectiveWidthGroup G n e hParity)
    (hC : ((representedPauli s).subgroupOf (parityProjectiveWidthGroup G n e hParity)).Characteristic)
    (σ : Equiv.Perm (Fin n)) :
    InSectorFrame (s := s) V (physicalPermutation σ * A * physicalPermutation σ⁻¹) := by
  obtain ⟨M,hM,rfl⟩ := ha
  refine ⟨_,hM.wire_conj G hParity hA hC σ,?_⟩
  simp only [GlobalCommonDiagonal.inFrame_mul,inFrame_physicalPermutation]

/-- Multiplying a represented tensor by its conjugate under a swap of
one equatorial factor with an identity factor leaves a two-wire
equatorial product. Original permutations supply every pair of wires. -/
theorem equatorial_pairs_of_framed_translated_ray
    (G : GateLibrary) (hV : unaryConj V pauliZ = pauliZ)
    (hParity : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val.val : QubitMatrix n))
    (hA : representedPauli s ≤ parityProjectiveWidthGroup G n e hParity)
    (hC : ((representedPauli s).subgroupOf (parityProjectiveWidthGroup G n e hParity)).Characteristic)
    (hz : ∀ i, project (sectorZUnit e i) ∈ representedPauli s)
    {A : QubitMatrix n} (hAop : IsSectorPauliMatrix s A)
    (q : PauliSamplingCoordinates.Label n) {c : ℂ} (hc : c * c = 1)
    (hframe : inFrame V A = c • pauli q)
    (i₀ j₀ : Fin n) (hi : q i₀ = 1 ∨ q i₀ = 2) (hj : q j₀ = 0)
    (i j : Fin n) (hij : i ≠ j) :
    IsSectorPauliMatrix s (siteOperator i (frameEquatorialX V) * siteOperator j (frameEquatorialX V)) := by
  classical
  have h₀ : i₀ ≠ j₀ := by
    intro he
    subst j₀
    rw [hj] at hi
    rcases hi with h | h <;> contradiction
  let σ := Equiv.swap i₀ j₀
  have hx : InSectorFrame (s := s) V (c • pauli q) := ⟨A,hAop,hframe⟩
  have hswap := InSectorFrame.wire_conj V hx G hParity hA hC σ
  have hσ : physicalPermutation σ * (c • pauli q) * physicalPermutation σ⁻¹ =
      c • pauli (fun k => q (Equiv.swap i₀ j₀ k)) := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
    simpa only [pauli,σ,Equiv.symm_swap] using congrArg (c • ·)
      (physicalPermutation_tensor_conj σ (fun k => unaryPauli (q k)))
  rw [hσ] at hswap
  have hpair := InSectorFrame.mul V hx hswap
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hc,one_smul,pauli_mul_swapped q h₀ hj] at hpair
  have hX : InSectorFrame (s := s) V (xPauli i₀ * xPauli j₀) := by
    rcases hi with h | h
    · have he : unaryPauli (1 : Fin 4) = pauliX := rfl
      simpa only [h,he,NativeFiniteTowerCliffordAssemblyNormalizer.siteOperator_pauliX] using hpair
    · have hZ (k : Fin n) : InSectorFrame (s := s) V (zPauli k) :=
        ⟨zPauli k,isSectorPauliMatrix_zPauli k (hz k),inFrame_zPauli_of_aligned V hV k⟩
      have hY : InSectorFrame (s := s) V (siteOperator i₀ pauliY * siteOperator j₀ pauliY) := by
        have he : unaryPauli (2 : Fin 4) = pauliY := rfl
        simpa only [h,he] using hpair
      have h := InSectorFrame.mul V hY (InSectorFrame.mul V (hZ i₀) (hZ j₀))
      rw [equatorialY_pair_mul_Z_pair i₀ j₀ h₀] at h
      have ht := InSectorFrame.smul V h (Units.mk0 (-1 : ℂ) (by norm_num))
      simpa [smul_smul] using ht
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair
    (StandardQuantumToffoli.pairPlacement i₀ j₀ h₀) (StandardQuantumToffoli.pairPlacement i j hij)
    (StandardQuantumToffoli.pairPlacement i₀ j₀ h₀).injective
    (StandardQuantumToffoli.pairPlacement i j hij).injective
  have hi' : τ i₀ = i := by simpa using hτ 0
  have hj' : τ j₀ = j := by simpa using hτ 1
  have hf := InSectorFrame.wire_conj V hX G hParity hA hC τ
  rw [← NativeFiniteTowerCliffordAssemblyNormalizer.siteOperator_pauliX i₀,
    ← NativeFiniteTowerCliffordAssemblyNormalizer.siteOperator_pauliX j₀,
    conjugate_sitePair,hi',hj',NativeFiniteTowerCliffordAssemblyNormalizer.siteOperator_pauliX,
    NativeFiniteTowerCliffordAssemblyNormalizer.siteOperator_pauliX] at hf
  obtain ⟨B,hB,hBe⟩ := hf
  have hB' : B = siteOperator i (frameEquatorialX V) * siteOperator j (frameEquatorialX V) := by
    apply inFrame_injective V n
    rwa [GlobalCommonDiagonal.inFrame_mul,inFrame_siteEquatorialX,inFrame_siteEquatorialX]
  rwa [← hB']

end
end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
