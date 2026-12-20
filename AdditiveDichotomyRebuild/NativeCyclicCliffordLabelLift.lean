import AdditiveDichotomyRebuild.NativeCyclicWeilTwists
import AdditiveDichotomyRebuild.NativeExtraspecialPauliFrame
import AdditiveDichotomyRebuild.NativeCanonicalWeilCentralizer

/-! A physical Clifford realizing any pairing-preserving automorphism of
the literal binary Pauli labels. The proof uses the existing unitary
generator-frame construction rather than a gate synthesis postulate. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics PauliNormalForm NativeCanonicalPauliFrame
open NativePauliGeneratorFrameMasks NativePauliGeneratorFrame
open NativeSymplecticPauliNormalization NativeExtraspecialOperatorBasis
open NativeExtraspecialPauliFrameProjective NativeExtraspecialPauliFrame
open NativePauliNormalizerTrace NativeNormalClassTwoCliffordFrameNormalizer

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private def xLabel {n : ℕ} : BinaryMask n →* BinaryLabel n :=
  MonoidHom.inl (BinaryMask n) (BinaryMask n)

private def zLabel {n : ℕ} : BinaryMask n →* BinaryLabel n :=
  MonoidHom.inr (BinaryMask n) (BinaryMask n)

private theorem labelHom_ext {n : ℕ} {M : Type*} [Group M] {f g : BinaryLabel n →* M}
    (hX : ∀ i, f (xLabel (generatorMask i)) = g (xLabel (generatorMask i)))
    (hZ : ∀ i, f (zLabel (generatorMask i)) = g (zLabel (generatorMask i))) : f = g := by
  have hX' : f.comp xLabel = g.comp xLabel := maskHom_ext (f := f.comp xLabel) (g := g.comp xLabel) hX
  have hZ' : f.comp zLabel = g.comp zLabel := maskHom_ext (f := f.comp zLabel) (g := g.comp zLabel) hZ
  ext p
  have hp : p = xLabel p.1 * zLabel p.2 := by
    rcases p with ⟨a,b⟩
    change (a,b) = (a,1)*(1,b)
    simp
  have hx := congrArg (fun h : BinaryMask n →* M => h p.1) hX'
  have hz := congrArg (fun h : BinaryMask n →* M => h p.2) hZ'
  change f (xLabel p.1) = g (xLabel p.1) at hx
  change f (zLabel p.2) = g (zLabel p.2) at hz
  calc
    f p = f (xLabel p.1 * zLabel p.2) := congrArg f hp
    _ = g (xLabel p.1 * zLabel p.2) := by rw [map_mul,map_mul,hx,hz]
    _ = g p := (congrArg g hp).symm

private theorem label_square_eq_one {n : ℕ} (p : BinaryLabel n) : p*p = 1 := by
  apply Prod.ext
  · apply BinaryMask.ext
    change xorBits p.1.bits p.1.bits = zeroBits n
    simp
  · apply BinaryMask.ext
    change xorBits p.2.bits p.2.bits = zeroBits n
    simp

theorem clifford_of_realizes_standard {n : ℕ} (W : Matrix.unitaryGroup (Bits n) ℂ)
    (σ : MulAut (BinaryLabel n)) (hσ : RealizesAction (standardSystem n) (Unitary.toUnits W) σ) :
    IsCliffordUnitary W.val := by
  apply clifford_of_projective_normalizer W
  apply Subgroup.mem_normalizer_iff.mpr
  intro Q
  let L := labelProjective (standardSystem n)
  let F := MulAut.conj (project (Unitary.toUnits W))
  change Q ∈ (projectivePauli (standardSystem n) : Set _) ↔
    F Q ∈ (projectivePauli (standardSystem n) : Set _)
  rw [projectivePauli_eq_range]
  change (∃ p, L p = Q) ↔ ∃ p, L p = F Q
  have hF := (NativeCanonicalWeilCentralizer.realizesAction_iff (standardSystem n) _ _).mp hσ
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨σ p,(hF p).symm⟩
  · rintro ⟨p,hp⟩
    let a := σ.symm p
    have ha : F (L a) = L p := (hF a).trans (congrArg L (σ.apply_symm_apply p))
    exact ⟨a,F.injective (ha.trans hp)⟩

theorem exists_clifford_realizes_pairing_automorphism {n : ℕ} (σ : MulAut (BinaryLabel n))
    (hσ : ∀ a b, pairingValue (σ a) (σ b) = pairingValue a b) :
    ∃ W : Matrix.unitaryGroup (Bits n) ℂ, IsCliffordUnitary W.val ∧
      RealizesAction (standardSystem n) (Unitary.toUnits W) σ := by
  classical
  let s := standardSystem n
  obtain ⟨R,hRsq,hRproj,hRcross⟩ := exists_involution_representatives s label_square_eq_one
  let x (i : Fin n) := xLabel (generatorMask i)
  let z (i : Fin n) := zLabel (generatorMask i)
  let X (i : Fin n) := R (σ (x i))
  let Z (i : Fin n) := R (σ (z i))
  have hc (a b : BinaryLabel n) :
      (R (σ a)).val * (R (σ b)).val =
        (pairingValue b a : ℂ) • ((R (σ b)).val * (R (σ a)).val) := by
    have h := hRcross (σ a) (σ b)
    change
      (R (σ a)).val * (R (σ b)).val =
        (pairingValue (σ b) (σ a) : ℂ) • ((R (σ b)).val * (R (σ a)).val) at h
    rwa [hσ] at h
  have hXX (i j : Fin n) : (X i).val * (X j).val = (X j).val * (X i).val := by
    simpa [X,x,xLabel,pairingValue] using hc (x i) (x j)
  have hZZ (i j : Fin n) : (Z i).val * (Z j).val = (Z j).val * (Z i).val := by
    simpa [Z,z,zLabel,pairingValue] using hc (z i) (z j)
  have hXZ (i j : Fin n) :
      (X i).val * (Z j).val = (if i = j then (-1:ℂ) else 1) • ((Z j).val * (X i).val) := by
    have h : (pairingValue (z j) (x i) : ℂ) = if i = j then -1 else 1 := by
      simp only [z,x,zLabel,xLabel,MonoidHom.inl_apply,MonoidHom.inr_apply,pairingValue,
        mask_one_bits,Units.val_mul,characterUnit_val,character_zero_right,mul_one,generatorMask]
      rw [character_basis_left]
      by_cases hij : i = j
      · subst j
        simp [basisBits]
      · simp [hij,Ne.symm hij,basisBits,zeroBits]
    simpa only [X,Z,h] using hc (x i) (z j)
  obtain ⟨W,hW⟩ := generators_standard_frame X Z (fun i => hRsq _) (fun i => hRsq _) hXX hZZ hXZ
  let f := (projectiveConjugation W).comp (labelProjective s)
  let g := (labelProjective s).comp σ.toMonoidHom
  have he : f = g := by
    apply labelHom_ext
    · intro i
      have hv : (X i).val = W.val * (standardRepresentative (x i) : QubitMatrix n) *
          W.val.conjTranspose := by
        simpa only [x,xLabel,MonoidHom.inl_apply,generatorMask,standardRepresentative_val,
          mask_one_bits,normalMatrix_xPauli] using (hW i).1
      exact (project_unitary_conjugation W (X i) (standardRepresentative (x i)) hv).symm.trans
        (hRproj (σ (x i)))
    · intro i
      have hv : (Z i).val = W.val * (standardRepresentative (z i) : QubitMatrix n) *
          W.val.conjTranspose := by
        simpa only [z,zLabel,MonoidHom.inr_apply,generatorMask,standardRepresentative_val,
          mask_one_bits,normalMatrix_zPauli] using (hW i).2
      exact (project_unitary_conjugation W (Z i) (standardRepresentative (z i)) hv).symm.trans
        (hRproj (σ (z i)))
  have hR : RealizesAction s (Unitary.toUnits W) σ := by
    apply (NativeCanonicalWeilCentralizer.realizesAction_iff s _ _).mpr
    intro p
    exact congrArg (fun h : BinaryLabel n →* ProjectiveMatrixGroup (Bits n) => h p) he
  exact ⟨W,clifford_of_realizes_standard W σ hR,hR⟩

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
