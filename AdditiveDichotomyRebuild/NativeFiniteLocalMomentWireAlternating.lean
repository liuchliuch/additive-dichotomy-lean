import AdditiveDichotomyRebuild.NativeParityOrthogonalGraphCoupling
import AdditiveDichotomyRebuild.NativeDihedralOddFormMoment
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! The projective image retains a fixed large alternating wire subgroup
when passing to the actual unitary image or normalizing an invariant form. -/
namespace AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing

open NativeParityOrthogonalGraph NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives FormConventionBridge
open NativeDihedralSocleExtraction SourceFormNormalization
open NativeResidualMultiTensorCoordinatesLiftProduct FiniteMomentCommutant

noncomputable section
set_option backward.isDefEq.respectTransparency false

def wireAlternatingCutoff : ℕ := 2^19

def BigWireAlternating (Q : Type*) [Group Q] : Prop :=
  ∃ a : alternatingGroup (Fin wireAlternatingCutoff) →* Q, Function.Injective a

theorem BigWireAlternating.of_injective {Q J : Type*} [Group Q] [Group J]
    (h : BigWireAlternating Q) (f : Q →* J) (hf : Function.Injective f) :
    BigWireAlternating J := by
  obtain ⟨a,ha⟩ := h
  exact ⟨f.comp a,hf.comp ha⟩

theorem bigWireAlternating_of_injective_wire {Q : Type*} [Group Q] {n : ℕ}
    (hn : wireAlternatingCutoff ≤ n)
    (f : alternatingGroup (Fin n) →* Q) (hf : Function.Injective f) : BigWireAlternating Q := by
  let e : Fin wireAlternatingCutoff ↪ Fin n := Fin.castLEEmb hn
  let a := (Equiv.Perm.viaEmbeddingHom e).comp (alternatingGroup (Fin wireAlternatingCutoff)).subtype
  have hEven (g : alternatingGroup (Fin wireAlternatingCutoff)) : a g ∈ alternatingGroup (Fin n) := by
    apply Equiv.Perm.mem_alternatingGroup.mpr
    change Equiv.Perm.sign (Equiv.Perm.viaEmbedding g.val e) = 1
    rw [Equiv.Perm.viaEmbedding,Equiv.Perm.sign_extendDomain]
    exact Equiv.Perm.mem_alternatingGroup.mp g.property
  exact ⟨f.comp (a.codRestrict _ hEven),hf.comp
    (fun i j h => (alternatingGroup (Fin wireAlternatingCutoff)).subtype_injective
      (Equiv.Perm.viaEmbeddingHom_injective e (congrArg Subtype.val h)))⟩

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

theorem unitaryMoment_bigAlternating_range
    (A : G →* Matrix.unitaryGroup ι ℂ)
    (hA : BigWireAlternating (sectorImage (matrixUnitHom A))) :
    BigWireAlternating (sectorImage (matrixUnitHom A.range.subtype)) := by
  have h : sectorImage (matrixUnitHom A.range.subtype) = sectorImage (matrixUnitHom A) := by
    ext x
    constructor
    · rintro ⟨⟨y,g,rfl⟩,rfl⟩
      exact ⟨g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨A.rangeRestrict g,rfl⟩
  exact h.symm ▸ hA

/-- Removing a form multiplier leaves the literal projective subgroup
and its alternating action unchanged. -/
theorem normalizedForm_bigAlternating [Fintype G] [Nonempty ι]
    (s : SourceData G ι) (hA : BigWireAlternating (sectorImage s.representation)) :
    BigWireAlternating (sectorImage (matrixUnitHom (normalizedFormUnitary s))) := by
  have hnorm (u : Image s) :
      matrixUnitHom (normalizedFormUnitary s) u = imageRepresentation s u := Units.ext rfl
  have hProj (x : Extension s) :
      project (imageRepresentation s (imageProjection s x)) =
        project (s.representation (projection s x)) := by
    rw [imageRepresentation_imageProjection]
    apply (project_eq_iff _ _).mpr
    exact ⟨FiniteFormExtension.inverseRootCharacter (multiplier s) x,rfl⟩
  have h : sectorImage (matrixUnitHom (normalizedFormUnitary s)) = sectorImage s.representation := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨x,rfl⟩ := imageProjection_surjective s u
      exact ⟨projection s x,by simpa only [MonoidHom.comp_apply,hnorm] using (hProj x).symm⟩
    · rintro ⟨g,rfl⟩
      obtain ⟨x,rfl⟩ := projection_surjective s g
      exact ⟨imageProjection s x,by simpa only [MonoidHom.comp_apply,hnorm] using hProj x⟩
  exact h.symm ▸ hA

open NativeResidualAlmostSimple Matrix Representation in
theorem bigWireAlternating_projective_quotient [Fintype G] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hA : BigWireAlternating (sectorImage (matrixUnitHom ρ))) :
    BigWireAlternating (G ⧸ Subgroup.center G) := by
  let u := matrixUnitHom ρ
  let p := project.comp u
  letI : IsIrreducible (matrixRepresentation u) :=
    SmallMomentIrreducibility.isIrreducible_of_fourthMoment_lt_four u (fun g => (ρ g).property.1) hm
  have hu : Function.Injective u := fun x y h => hρ (Subtype.ext (congrArg Units.val h))
  have he : p.ker = Subgroup.center G := by
    ext g
    constructor
    · intro hg
      obtain ⟨z,hz⟩ := (project_eq_iff (u g) 1).mp
        ((MonoidHom.mem_ker.mp hg).trans project.map_one.symm)
      apply Subgroup.mem_center_iff.mpr
      intro x
      apply hu
      rw [map_mul,map_mul,hz,mul_one]
      exact (scalarMatrixUnit_commute z (u x)).symm
    · intro hg
      obtain ⟨c,hc⟩ := irreducible_center_scalar (matrixRepresentation u) ⟨g,hg⟩
      have hMat : (u g).val = c • (1 : Matrix ι ι ℂ) := by
        apply Matrix.toLin'.injective
        change matrixRepresentation u g = Matrix.toLin' (c • (1 : Matrix ι ι ℂ))
        rw [hc,map_smul,Matrix.toLin'_one,Module.End.one_eq_id]
      have hc₀ : c ≠ 0 := fun h => (u g).ne_zero (by rw [hMat,h,zero_smul])
      apply MonoidHom.mem_ker.mpr
      change project (u g) = 1
      rw [show u g = scalarHom (Units.mk0 c hc₀) from Units.ext hMat]
      exact project_scalar _
  let q : G ⧸ Subgroup.center G ≃* p.range :=
    (QuotientGroup.quotientMulEquivOfEq he.symm).trans (QuotientGroup.quotientKerEquivRange p)
  exact hA.of_injective q.symm.toMonoidHom q.symm.injective

end
end AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing
