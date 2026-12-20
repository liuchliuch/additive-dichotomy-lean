import AdditiveDichotomyRebuild.NativePauliEvenToUnaryWidth
import AdditiveDichotomyRebuild.NativeTetrahedralPlacement
import AdditiveDichotomyRebuild.NativeFrameTowerTransport
import AdditiveDichotomyRebuild.ReplicaTensorEquations

/-! The original total Z symmetry is precisely the parity hypothesis
used to restrict the actual native width-group representation. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace NumberConservingTower
open OneSitePauliAlgebra (pauliZ)
open scoped Matrix
noncomputable section

theorem preservesPhysicalParity_iff_totalZ {n : ℕ} (A : QubitMatrix n) :
    PreservesPhysicalParity A ↔ Commute A (tensorPower pauliZ n) := by
  classical
  let b : Bits n → ℂ := fun x => (-1)^(weight x)
  have hb : tensorPower pauliZ n = Matrix.diagonal b := by
    ext y x
    rw [tensorZ_apply,Matrix.diagonal_apply]
    split_ifs with h
    · subst y
      rfl
    · rfl
  have hb_eq (y x : Bits n) : b y = b x ↔ weight y % 2 = weight x % 2 := by
    let e : Bit := ⟨weight x % 2,Nat.mod_lt _ (by decide)⟩
    have hx := (tensorZ_diag_eq_iff_parity x e).mpr rfl
    have hy := tensorZ_diag_eq_iff_parity y e
    rw [hb,Matrix.diagonal_apply_eq] at hx hy
    rwa [← hx] at hy
  rw [hb]
  constructor
  · intro h
    apply Matrix.ext
    intro y x
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hxy : weight y % 2 = weight x % 2
    · rw [(hb_eq y x).mpr hxy,mul_comm]
    · rw [h y x hxy,zero_mul,mul_zero]
  · intro h y x hyx
    have he := congrArg (fun M : QubitMatrix n => M y x) h.eq
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at he
    by_contra hf
    have hf' : A y x * b y = A y x * b x := (mul_comm _ _).trans he.symm
    exact hyx ((hb_eq y x).mp (mul_left_cancel₀ hf hf'))

/-- A literal local total Z symmetry gives the parity-preserving actual
group action at every width, for all placements and permutations. -/
theorem widthGroup_preservesPhysicalParity_of_totalZ (G : GateLibrary)
    (hG : ∀ g : Fin G.size, Commute (G.matrix g) (tensorPower pauliZ (G.arity g)))
    (n : ℕ) (u : widthGroup G n) : PreservesPhysicalParity (u.val.val : QubitMatrix n) := by
  let H := ReplicaTensorEquations.matrixCommutingSubgroup (tensorPower pauliZ n)
  have hsub : widthGroup G n ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨a,rfl⟩ | ⟨σ,rfl⟩)
    · exact (NativeTetrahedral.tensorPower_commute_place a.placement pauliZ (hG a.gate).symm).symm.eq
    · exact (NativeFrameTowerTransport.tensorPower_commutes_physicalPermutation pauliZ σ).symm
  exact (preservesPhysicalParity_iff_totalZ _).mpr (hsub u.property)

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
