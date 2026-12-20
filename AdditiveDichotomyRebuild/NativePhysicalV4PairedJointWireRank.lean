import AdditiveDichotomyRebuild.NativePhysicalV4PairedWireRank

/-! The actual joint-sector transposition acts with displacement rank two
on the labels of its normal Pauli system. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeBinaryGLCocycle NativeParityOrthogonalGraph

noncomputable section
set_option maxHeartbeats 500000

/-- The joint action at width `(d+1)+(d+1)` has rank-two displacement
on its `4d` binary labels by taking the label parameter here to be `2d`. -/
theorem joint_wire_swap_label_rank {n d : ℕ} {a b : Bit}
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Module.Basis ι ℂ (jointSector n a b))
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G) (s : System (Label d) ι)
    (i j c : Fin n) (hij : i ≠ j) (hic : i ≠ c) (hjc : j ≠ c)
    (heven : Even n) (hwidth : n = d+2) (hd : 1 ≤ d) :
    let u := jointWidthRepresentation G hG B
    let w : widthGroup G n :=
      ⟨physicalPermutationHom n (Equiv.swap i j),physicalPermutation_mem_widthGroup G _⟩
    ∀ (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)),
      FiniteFormExtension.IsUnitaryMatrix (u w : Mat ι) →
      Module.finrank (ZMod 2) ((canonicalLabelAction s u hn w).toLinearMap -
        LinearMap.id).range = 2 := by
  intro u w hn hwU
  have ht : Matrix.trace (u w : Mat ι) = (2 : ℂ)^(n-3) :=
    joint_wire_swap_trace heven a b B G hG i j c hij hic hjc (by omega)
  have htrace : ‖Matrix.trace (u w : Mat ι)‖^2 = (2 : ℝ)^(2*d-2) := by
    rw [ht,norm_pow,Complex.norm_two,← pow_mul]
    congr 1
    omega
  exact canonicalLabelAction_displacement_rank_of_trace s u hn w hwU (r := 2) (by omega) htrace

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
