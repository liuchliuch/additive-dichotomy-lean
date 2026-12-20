import AdditiveDichotomyRebuild.NativeCyclicBlockCenterTorus
import AdditiveDichotomyRebuild.NativeCanonicalWeilCentralizer

/-! The scalar central element of the pinned finite SU model is matched
with the literal unary collective Clifford by its actual Pauli action. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics ProjectiveTower NativeCanonicalWeilOrbits NativeCanonicalWeilTypes
open NativeCanonicalWeilTrace NativeCanonicalWeilCentralizer NativePauliNormalizerTrace
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open PauliSamplingCoordinates CommonUnaryFrame
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary Matrix
open scoped Matrix BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [CharP K 2] in
private theorem field_unit_cube (hK : Nat.card K = 4) (ω : Kˣ) : (ω : K)^3 = 1 := by
  let _ := Fintype.ofFinite K
  have h := FiniteField.pow_card_sub_one_eq_one (ω : K) (Units.ne_zero ω)
  have hcard : Fintype.card K = 4 := Nat.card_eq_fintype_card.symm.trans hK
  simpa [hcard] using h

omit [Finite K] [CharP K 2] in
private theorem scalar_GL_val (n : ℕ) (ω : Kˣ) :
    (GeneralLinearGroup.scalar (Fin n) ω : Matrix (Fin n) (Fin n) K) =
      (ω : K) • 1 := by
  ext i j
  rw [GeneralLinearGroup.coe_scalar]
  by_cases he : i = j <;> simp [Matrix.scalar,Matrix.diagonal,he]

/-- The actual scalar matrix in AxiomMath's special unitary group. -/
def cubicScalarSU (hK : Nat.card K = 4) {n : ℕ} (hn : 3 ∣ n) (ω : Kˣ) :
    StandardSU K n :=
  ⟨GeneralLinearGroup.scalar (Fin n) ω, by
    apply mem_SU.mpr
    rw [scalar_GL_val]
    have hω := field_unit_cube hK ω
    constructor
    · rw [Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]
      obtain ⟨m,rfl⟩ := hn
      rw [pow_mul,hω,one_pow]
    · have hs : conjTr (unitaryInvolution K 2 1) ((ω : K) • (1 : Matrix (Fin n) (Fin n) K)) =
          (ω : K)^2 • 1 := by
        ext i j
        by_cases he : i = j
        · simpa [conjTr, he] using unitaryInvolution_apply K 2 1 (ω : K)
        · simp [conjTr, he, Ne.symm he]
      rw [hs,Matrix.smul_mul,one_mul,Matrix.mul_smul,mul_one,smul_smul,← pow_succ',hω,one_smul]⟩

theorem cubicScalarSU_cube (hK : Nat.card K = 4) {n : ℕ} (hn : 3 ∣ n) (ω : Kˣ) :
    cubicScalarSU hK hn ω ^ 3 = 1 := by
  apply Subtype.ext
  change (GeneralLinearGroup.scalar (Fin n) ω)^3 = 1
  have hω : ω^3 = 1 := Units.ext (field_unit_cube hK ω)
  rw [← map_pow,hω,map_one]

theorem cubicScalarSU_central (hK : Nat.card K = 4) {n : ℕ} (hn : 3 ∣ n) (ω : Kˣ) :
    cubicScalarSU hK hn ω ∈ Subgroup.center (StandardSU K n) := by
  apply Subgroup.mem_center_iff.mpr
  intro A
  apply Subtype.ext
  apply Units.ext
  change (A.val : Matrix (Fin n) (Fin n) K) *
      (GeneralLinearGroup.scalar (Fin n) ω : Matrix (Fin n) (Fin n) K) =
    (GeneralLinearGroup.scalar (Fin n) ω : Matrix (Fin n) (Fin n) K) *
      (A.val : Matrix (Fin n) (Fin n) K)
  rw [scalar_GL_val,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]

theorem cubicScalarSU_linearAction (hK : Nat.card K = 4) {n : ℕ} (hn : 3 ∣ n) (ω : Kˣ) :
    naturalSUAction (unitaryInvolution K 2 1) (cubicScalarSU hK hn ω) =
      scalarLinearAction ω := by
  apply LinearEquiv.ext
  intro x
  change
    (GeneralLinearGroup.scalar (Fin n) ω : Matrix (Fin n) (Fin n) K) *ᵥ x =
      (ω : K) • x
  rw [scalar_GL_val,Matrix.smul_mulVec,Matrix.one_mulVec]

theorem canonical_projective_cubic_center {n : ℕ} (hK : Nat.card K = 4)
    (hn : 3 ∣ n) (ω : Kˣ) (hω : ω ≠ 1) [Fintype K] [DecidableEq K]
    (ρ : StandardSU K n →* AmbientGroup n) (D : UnaryMatrix)
    (hU : GateSemantics.IsUnitary D) (s : System (Labels K n) (Bits n))
    (hρ : ∀ g, RealizesAction s (ρ g)
      (linearLabelAction (naturalSUAction (unitaryInvolution K 2 1) g)))
    (hD : RealizesAction s (collectiveUnit D n hU) (linearLabelAction (scalarLinearAction ω)))
    (hcomm : ∀ g, Commute (project (ρ g)) (project (collectiveUnit D n hU))) :
    project (ρ (cubicScalarSU hK hn ω)) = project (collectiveUnit D n hU) := by
  have ha := hρ (cubicScalarSU hK hn ω)
  rw [cubicScalarSU_linearAction] at ha
  exact commuting_lift_unique s _ _ _ _ _ ha hD hD (hcomm _) (Commute.refl _)
    (scalarLabel_fixedFree ω hω)

theorem canonical_cubicTorus_sumZero_mem_doubled_derivedSeries
    (hK : Nat.card K = 4) [Fintype K] [DecidableEq K]
    (G : GateLibrary) {k : ℕ} (hk : 4 ≤ k) (hn : 3 ∣ k)
    (ρ : StandardSU K k →* AmbientGroup k) (hρ : ∀ g, ρ g ∈ widthGroup G k)
    (ω : Kˣ) (hω : ω ≠ 1) (s : System (Labels K k) (Bits k))
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (hD₃ : D^3 = 1) (hDdet : D.det = 1)
    (hact : ∀ g, RealizesAction s (ρ g)
      (linearLabelAction (naturalSUAction (unitaryInvolution K 2 1) g)))
    (hD : RealizesAction s (collectiveUnit D k hU) (linearLabelAction (scalarLinearAction ω)))
    (hcomm : ∀ g, Commute (project (ρ g)) (project (collectiveUnit D k hU)))
    (m : ℕ) (t : Exponents (k+k)) (ht : t ∈ sumZero (k+k)) :
    cubicTorus D hU hD₃ (Multiplicative.ofAdd t) ∈
      (derivedSeries (widthGroup G (k+k)) m).map (widthGroup G (k+k)).subtype :=
  cubicTorus_sumZero_mem_doubled_derivedSeries hK G hk hn ρ hρ
    (cubicScalarSU hK hn ω) (cubicScalarSU_cube hK hn ω) D hU hD₃ hDdet
    (canonical_projective_cubic_center hK hn ω hω ρ D hU s hact hD hcomm) m t ht

theorem cubicTorusMatrix_injective_inPhysicalFrame {n : ℕ} (V : UnaryFrame)
    (D : UnaryMatrix) (a ω : ℂ) (ha : a ≠ 0) (hω : IsPrimitiveRoot ω 3)
    (hD : unaryConj V D = unaryCharge a ω) :
    Function.Injective (cubicTorusMatrix (n := n) D) := by
  have hpow (m : ℕ) : unaryConj V (D^m) = unaryCharge a ω ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,unaryConj_mul,ih,hD,pow_succ]
  have he (t : Exponents n) :
      inFrame V (cubicTorusMatrix D t) = cubicTorusMatrix (unaryCharge a ω) t := by
    unfold cubicTorusMatrix
    change inFrame V (PortTensorFactorization.tensorFactors (fun i => D ^ (t i).val)) = _
    rw [inFrame_tensorFactors]
    simp only [hpow]
    rfl
  intro t u h
  apply cubicTorusMatrix_injective_eigenbasis a ω ha hω
  rw [← he, ← he, h]

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
