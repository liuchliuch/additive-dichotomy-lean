import AdditiveDichotomyRebuild.NativeParitySubdirectCanonical
import AdditiveDichotomyRebuild.NativeParitySubdirectSeparation

/-! The actual Pauli quotient inherits the simple core and solvable
outer quotient of its concrete group of label operators. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [Group A] [Group B]

theorem HasSimpleCore.of_equiv (e : A ≃* B) (h : HasSimpleCore A) : HasSimpleCore B := by
  obtain ⟨S,hS,hSimple,hNotComm,hSol⟩ := h
  let T := S.map e.toMonoidHom
  have hT : T.Normal := Subgroup.Normal.map hS _ e.surjective
  let : S.Normal := hS
  let : T.Normal := hT
  let : IsSimpleGroup S := hSimple
  let : Group.IsSolvable (A ⧸ S) := hSol
  let E : S ≃* T := e.subgroupMap S
  refine ⟨T,hT,E.symm.isSimpleGroup,?_,?_⟩
  · intro hcomm
    apply hNotComm
    apply isMulCommutative_iff.mpr
    intro x y
    apply E.injective
    rw [map_mul,map_mul,(isMulCommutative_iff.mp hcomm)]
  · let q := QuotientGroup.congr S T e rfl
    exact Group.isSolvable_of_surjective q.surjective

variable {d : ℕ} {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]

theorem hasSimpleCore_actual_pauli_quotient
    (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set (ProjectiveMatrixGroup ι)))
    (h : ∀ p, labelProjective s p ∈ sectorImage u)
    (hc : HasSimpleCore (canonicalLabelQuotient s u hn)) :
    letI := canonicalPauliNormal s u hn h
    HasSimpleCore (sectorImage u ⧸ pauliImage s u h) := by
  let _ := canonicalPauliNormal s u hn h
  rcases canonicalPauliQuotient s u hn h with ⟨e,_⟩
  exact hc.of_equiv e.symm

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
