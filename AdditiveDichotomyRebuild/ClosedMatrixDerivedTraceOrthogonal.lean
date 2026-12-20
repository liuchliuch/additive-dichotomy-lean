import AdditiveDichotomyRebuild.SkewHermitianLieDecomposition

/-! The derived ideal is exactly the real Hilbert--Schmidt annihilator of the
center inside an actual skew-Hermitian matrix Lie algebra. -/
namespace AdditiveDichotomyRebuild.ClosedMatrixDerivedTrace

noncomputable section
open PositiveInvariantLieDecomposition SkewHermitianLieDecomposition
attribute [local instance] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- Membership in the actual derived ideal follows from vanishing of the
literal trace pairing with every actual central direction. -/
theorem mem_derived_of_center_orthogonal (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X) (X : L)
    (horth : ∀ Z : LieAlgebra.center ℝ L, hsForm Z.val.val X.val = 0) :
    X ∈ derived L := by
  have hc := SkewHermitianLieDecomposition.derived_isCompl_center L hL
  have hx : X ∈ (derived L).toSubmodule ⊔ (LieAlgebra.center ℝ L).toSubmodule := by
    rw [hc.sup_eq_top]
    trivial
  obtain ⟨d, hd, z, hz, he⟩ := Submodule.mem_sup.mp hx
  have hzd : restrictedHS L z d = 0 := by
    have hz' : z ∈ (restrictedHS L).orthogonal (derived L).toSubmodule := by
      rwa [SkewHermitianLieDecomposition.derived_orthogonal_eq_center L hL]
    have hdz := LinearMap.BilinForm.mem_orthogonal_iff.mp hz' d hd
    rw [(restrictedHS_symmetric L).eq]
    exact hdz
  have hzx : restrictedHS L z X = 0 := horth ⟨z, hz⟩
  rw [← he, map_add, hzd, zero_add] at hzx
  have hz0 : z = 0 := restrictedHS_definite L z hzx
  have hdx : d = X := by simpa only [hz0, add_zero] using he
  exact hdx ▸ hd

end
end AdditiveDichotomyRebuild.ClosedMatrixDerivedTrace
