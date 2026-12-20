import AdditiveDichotomyRebuild.NativeCyclicWeilBlockAlgebra
import AdditiveDichotomyRebuild.NativeCanonicalWeilTypesPerfect

/-! Schur's lemma for the actual canonical Weil core: matching the
physical action with a charge-preserving Clifford leaves a polynomial
in the actual collective cubic Clifford. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics ProjectiveTower FiniteMomentCommutant
open NativeCanonicalWeilCenter NativeCanonicalWeilTypes NativeCanonicalWeilOrbits
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.LieType.BorelTits NativeLocalFrameDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem core_centralizer_commutes_with_collective_centralizer {G : Type*} [Group G]
    {n : ℕ} (ρ : G →* AmbientGroup n) (D : UnaryMatrix)
    (hn : 3 ≤ n) (heven : Even n) (hDunit : GateSemantics.IsUnitary D)
    (hD₃ : D^3 = 1) (hDtr : Matrix.trace D = -1) (r : ℂ) (hr : IsPrimitiveRoot r 3)
    (hcomm : ∀ g, Commute (tensorPower D n) (matrixValue ρ g))
    (hdim : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 3)
    {T W : QubitMatrix n} (hT : ∀ g, Commute T (matrixValue ρ g))
    (hW : Commute W (tensorPower D n)) : Commute T W := by
  let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := Bits n)
  have hTmem : e T ∈ commutant (matrixRepresentation ρ) :=
    (mem_commutant_iff _ _).mpr (fun g => ((hT g).map e).eq)
  rw [commutant_eq_collectivePowers ρ D hn heven hDunit hD₃ hDtr r hr hcomm hdim] at hTmem
  have he := (commute_of_mem_cubicPowerSpan hTmem (hW.map e)).symm
  apply e.injective
  rw [map_mul,map_mul]
  exact he.eq

theorem cliffordTwist_of_core_conjugacy {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* AmbientGroup n) (D : UnaryMatrix) (hn : 3 ≤ n) (heven : Even n)
    (hDunit : GateSemantics.IsUnitary D) (hD₃ : D^3 = 1) (hDtr : Matrix.trace D = -1)
    (r : ℂ) (hr : IsPrimitiveRoot r 3)
    (hcomm : ∀ g, Commute (tensorPower D n) (matrixValue ρ g))
    (hdim : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 3)
    {U W : QubitMatrix n} (hU : GateSemantics.IsUnitary U) (hW : IsCliffordUnitary W)
    (hWcharge : Commute W (tensorPower D n))
    (hmatch : ∀ g, U * matrixValue ρ g * U.conjTranspose =
      W * matrixValue ρ g * W.conjTranspose) :
    PermInvariantCliffordTwist U := by
  let T := W.conjTranspose * U
  have hT (g : G) : Commute T (matrixValue ρ g) := by
    let A := matrixValue ρ g
    change T * A = A * T
    calc
      _ = W.conjTranspose * U * A * (U.conjTranspose*U) := by rw [hU.1,mul_one]
      _ = W.conjTranspose * (U*A*U.conjTranspose) * U := by simp only [mul_assoc]
      _ = W.conjTranspose * (W*A*W.conjTranspose) * U := by rw [hmatch g]
      _ = (W.conjTranspose*W) * A * T := by simp only [T,mul_assoc]
      _ = _ := by rw [hW.choose.1,one_mul]
  have hc {P : QubitMatrix n} (hP : Commute P (tensorPower D n)) : Commute T P :=
    core_centralizer_commutes_with_collective_centralizer ρ D hn heven hDunit
      hD₃ hDtr r hr hcomm hdim hT hP
  refine ⟨T,W,?_,hW,fun σ => hc (by
    exact (NativeFrameTowerTransport.tensorPower_commutes_physicalPermutation D σ).symm)⟩
  rw [(hc hWcharge).eq]
  change U = W * (W.conjTranspose * U)
  rw [← mul_assoc,hW.choose.2,one_mul]

/-- For the finite special unitary core, projective agreement of the
induced automorphisms gives ordinary agreement by perfectness. -/
theorem cliffordTwist_of_projective_SU_core_conjugacy
    {K : Type} [Field K] [Finite K] [CharP K 2] {n : ℕ}
    (hK : Nat.card K = 4) (hn : 4 ≤ n) (heven : Even n)
    (ρ : StandardSU K n →* AmbientGroup n) (D : UnaryMatrix)
    (hDunit : GateSemantics.IsUnitary D) (hD₃ : D^3 = 1) (hDtr : Matrix.trace D = -1)
    (r : ℂ) (hr : IsPrimitiveRoot r 3)
    (hcomm : ∀ g, Commute (tensorPower D n) (matrixValue ρ g))
    (hdim : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 3)
    {U W : QubitMatrix n} (hU : GateSemantics.IsUnitary U) (hW : IsCliffordUnitary W)
    (hWcharge : Commute W (tensorPower D n))
    (hmatch : ∀ g, project (conjugationHom (toMatrixUnit U hU) (ρ g)) =
      project (conjugationHom (toMatrixUnit W hW.choose) (ρ g))) :
    PermInvariantCliffordTwist U := by
  let ρU := (conjugationHom (toMatrixUnit U hU)).comp ρ
  let ρW := (conjugationHom (toMatrixUnit W hW.choose)).comp ρ
  have he : ρU = ρW := lift_eq_of_projective_eq hK hn ρU ρW hmatch
  apply cliffordTwist_of_core_conjugacy ρ D (by omega) heven hDunit hD₃ hDtr r hr
    hcomm hdim hU hW hWcharge
  intro g
  exact congrArg (fun f : StandardSU K n →* AmbientGroup n => (f g).val) he

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
