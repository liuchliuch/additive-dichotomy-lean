import AdditiveDichotomyRebuild.NativeTetrahedralCubicRigidity
import AdditiveDichotomyRebuild.NativeLocalFrameDescent
import AdditiveDichotomyRebuild.StandardUnaryFlow

/-! Remove the common tetrahedral cubic sign by the physical Hadamard and
descend the resulting Clifford factorization on actual native placements. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower PauliSamplingCoordinates NativeTetrahedral
open NativeLocalFrameDescent NativeFiniteTowerCliffordAssemblyLibrary
open TensorFrameReflection MainDichotomySpecification StandardUnaryFlow StandardQuantumGateInverse
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open GlobalCommonDiagonal (siteOperator)
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

def hadamardTensor (n : ℕ) : QubitMatrix n := tensorPower unaryH n

theorem hadamardTensor_unitary (n : ℕ) : IsUnitary (hadamardTensor n) :=
  tensorPower_isUnitary unaryH_isUnitary n

@[simp] theorem hadamardTensor_adjoint (n : ℕ) :
    (hadamardTensor n).conjTranspose = hadamardTensor n := by
  rw [hadamardTensor, ← tensorPower_conjTranspose, unaryH_adjoint]

theorem hadamard_pauliY : unaryAd unaryH pauliY = -pauliY := by
  have hXZ : pauliX * pauliZ = (-Complex.I) • pauliY :=
    OddYLieGeneration.unary_product 1 3
  have hZX : pauliZ * pauliX = Complex.I • pauliY :=
    OddYLieGeneration.unary_product 3 1
  have hY : pauliY = Complex.I • (pauliX * pauliZ) := by
    rw [hXZ, smul_smul]
    simp [Complex.I_mul_I]
  have hprod : unaryAd unaryH (pauliX * pauliZ) = unaryAd unaryH pauliX * unaryAd unaryH pauliZ := by
    unfold unaryAd
    calc
      _ = unaryH * pauliX * (unaryH.conjTranspose * unaryH) * pauliZ * unaryH.conjTranspose := by
        rw [unaryH_isUnitary.1, mul_one]
        simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  calc
    unaryAd unaryH pauliY = Complex.I • unaryAd unaryH (pauliX * pauliZ) := by
      conv_lhs => rw [hY]
      simp only [unaryAd, Matrix.mul_smul, Matrix.smul_mul]
    _ = -pauliY := by
      rw [hprod, hadamard_pauliX, hadamard_pauliZ, hZX, smul_smul, Complex.I_mul_I,
        neg_one_smul]

private theorem hadamard_xyz :
    hadamardTensor 3 * pauli ![1,2,3] * (hadamardTensor 3).conjTranspose =
      -pauli ![3,2,1] := by
  change tensor (fun _ : Fin 3 => unaryH) * tensor (fun i => unaryPauli (![1,2,3] i)) *
    (tensor (fun _ : Fin 3 => unaryH)).conjTranspose = -pauli ![3,2,1]
  rw [tensor_conjTranspose, ← tensor_mul, ← tensor_mul]
  have hf : (fun i : Fin 3 => unaryAd unaryH (unaryPauli (![1,2,3] i))) =
      ![pauliZ, -pauliY, pauliX] := by
    funext i
    fin_cases i
    · exact hadamard_pauliX
    · exact hadamard_pauliY
    · exact hadamard_pauliZ
  change tensor (fun i : Fin 3 => unaryAd unaryH (unaryPauli (![1,2,3] i))) = _
  rw [hf]
  ext y x
  simp [tensor, pauli, unaryPauli, Fin.prod_univ_succ, Matrix.neg_apply]

private theorem hadamardTensor_commutes_permutation {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Commute (hadamardTensor n) (physicalPermutation σ) :=
  NativeFrameTowerTransport.tensorPower_commutes_physicalPermutation unaryH σ

theorem hadamard_cubic :
    hadamardTensor 3 * cubic * (hadamardTensor 3).conjTranspose = -cubic := by
  let P := physicalPermutation (n := 3)
  let B := pauli (![1,2,3] : Label 3)
  let B' := pauli (![3,2,1] : Label 3)
  let H := hadamardTensor 3
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hr : B' = P τ * B * (P τ).conjTranspose := by
    change pauli ![3,2,1] = physicalPermutation (Equiv.swap 0 2) * pauli ![1,2,3] *
      (physicalPermutation (Equiv.swap 0 2)).conjTranspose
    rw [pauli_relabel]
    congr 1
    decide
  have hsum : (∑ σ : Equiv.Perm (Fin 3), P σ * B' * (P σ).conjTranspose) = cubic := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin 3), P (σ*τ) * B * (P (σ*τ)).conjTranspose := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [hr]
        change _ = physicalPermutation (σ*τ) * B * (physicalPermutation (σ*τ)).conjTranspose
        rw [permutation_mul, Matrix.conjTranspose_mul]
        simp only [P, mul_assoc]
      _ = ∑ σ : Equiv.Perm (Fin 3), P σ * B * (P σ).conjTranspose :=
        Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
      _ = cubic := cubic_sum.symm
  have hXYZ : H * B * H = -B' := by simpa only [hadamardTensor_adjoint] using hadamard_xyz
  rw [hadamardTensor_adjoint]
  change H * cubic * H = -cubic
  conv_rhs => rw [← hsum]
  conv_lhs => rw [cubic_sum, Matrix.mul_sum, Matrix.sum_mul]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  have hP : H * P σ = P σ * H := hadamardTensor_commutes_permutation σ
  have hPa : (P σ).conjTranspose * H = H * (P σ).conjTranspose := by
    change (physicalPermutation σ).conjTranspose * H = H * (physicalPermutation σ).conjTranspose
    rw [physicalPermutation_adjoint]
    exact (hadamardTensor_commutes_permutation σ⁻¹).symm
  calc
    _ = (H * P σ) * B * ((P σ).conjTranspose * H) := by simp only [P, B, mul_assoc]
    _ = P σ * (H * B * H) * (P σ).conjTranspose := by
      rw [hP, hPa]
      simp only [mul_assoc]
    _ = _ := by rw [hXYZ, Matrix.mul_neg, Matrix.neg_mul]

theorem hadamard_placed_cubic {n : ℕ} (p : Placement 3 n) :
    hadamardTensor n * place p cubic * (hadamardTensor n).conjTranspose = -place p cubic := by
  let V : UnaryFrame := ⟨unaryH, unaryH_isUnitary⟩
  have he := MonomialCircuitEstimator.inFrame_place V p cubic
  change (hadamardTensor n).conjTranspose * place p cubic * hadamardTensor n =
    place p ((hadamardTensor 3).conjTranspose * cubic * hadamardTensor 3) at he
  rw [hadamardTensor_adjoint, hadamardTensor_adjoint] at he
  have h3 : hadamardTensor 3 * cubic * hadamardTensor 3 = -cubic := by
    simpa only [hadamardTensor_adjoint] using hadamard_cubic
  rw [hadamardTensor_adjoint, he, h3, place_neg_eq]

theorem hadamardTensor_clifford (n : ℕ) : IsCliffordUnitary (hadamardTensor n) := by
  let U := toMatrixUnit (hadamardTensor n) (hadamardTensor_unitary n)
  refine ⟨hadamardTensor_unitary n, normalizer_of_sites U ?_⟩
  intro i z
  have he : U * sitePauli z i * U⁻¹ = sitePauli (!z) i := by
    apply Units.ext
    change (hadamardTensor n) * (sitePauli z i).val * (hadamardTensor n).conjTranspose =
      (sitePauli (!z) i).val
    rw [sitePauli_val, sitePauli_val]
    change tensor (fun _ => unaryH) * siteOperator i (axis z) *
        (tensor (fun _ => unaryH)).conjTranspose = _
    rw [tensor_conj_site _ (fun _ => unaryH_isUnitary)]
    congr 1
    cases z
    · exact hadamard_pauliX
    · exact hadamard_pauliZ
  rw [he]
  exact sitePauli_mem _ _

private theorem conjugateUnit_comp {n : ℕ} (C D : (QubitMatrix n)ˣ) (A : QubitMatrix n) :
    conjugateUnit (C * D) A = conjugateUnit C (conjugateUnit D A) := by
  simp only [conjugateUnit, mul_inv_rev, Units.val_mul, mul_assoc]

/-- The normalizer is a uniform identity or Hadamard followed by a
unitary in the commutant of the actual collective fixed algebra. -/
theorem tetrahedral_net_hadamard_factor {n k : ℕ} (hk : k < n) (hthree : 3 ≤ k)
    (p : Placement 3 n) (C : (QubitMatrix n)ˣ) (hU : IsUnitary (C : QubitMatrix n))
    (hblocks : ∀ J : Finset (Fin n), J.card = k → Normalizes C (localFixed J)) :
    ∃ V : UnaryMatrix, (V = 1 ∨ V = unaryH) ∧ IsUnitary V ∧
      ∃ D : QubitMatrix n, IsUnitary D ∧ (C : QubitMatrix n) = tensorPower V n * D ∧
        ∀ A : QubitMatrix n, Fixed A → Commute D A := by
  have hp := net_normalizer_commutes_permutation hk (by omega) C hblocks
  obtain ⟨ε,hε,hF⟩ := net_normalizer_uniform_cubic_sign hk hthree p C hblocks
  rcases hε with hε | hε
  · refine ⟨1, Or.inl rfl, isUnitary_one, C, hU, ?_, ?_⟩
    · rw [tensorPower_one, one_mul]
    · have hf : Commute (C : QubitMatrix n) (place p cubic) :=
        (conjugateUnit_eq_iff C _).mp (by simpa only [hε,one_smul] using hF p)
      exact commute_fixed_of_generators p C hp hf
  · let U := toMatrixUnit (hadamardTensor n) (hadamardTensor_unitary n)
    let D := U⁻¹ * C
    have hi : U⁻¹ = U := Units.ext (hadamardTensor_adjoint n)
    have hv : IsUnitary (D : QubitMatrix n) := by
      change IsUnitary ((hadamardTensor n).conjTranspose * (C : QubitMatrix n))
      exact (conjTranspose_isUnitary (hadamardTensor_unitary n)).mul hU
    have hDperm (σ : Equiv.Perm (Fin n)) : Commute (D : QubitMatrix n) (physicalPermutation σ) := by
      change Commute ((↑U⁻¹ : QubitMatrix n) * (C : QubitMatrix n)) _
      rw [hi]
      exact (hadamardTensor_commutes_permutation σ).mul_left (hp σ)
    have hDcubic : Commute (D : QubitMatrix n) (place p cubic) := by
      apply (conjugateUnit_eq_iff D _).mp
      have hH : conjugateUnit U (place p cubic) = -place p cubic := hadamard_placed_cubic p
      change conjugateUnit (U⁻¹ * C) (place p cubic) = place p cubic
      rw [conjugateUnit_comp, hi, hF p, conjugateUnit_smul, hH, hε, neg_one_smul, neg_neg]
    refine ⟨unaryH, Or.inr rfl, unaryH_isUnitary, D, hv, ?_, ?_⟩
    · change (C : QubitMatrix n) = (U : QubitMatrix n) * (D : QubitMatrix n)
      rw [← Units.val_mul]
      exact congrArg (fun Q : (QubitMatrix n)ˣ => (Q : QubitMatrix n))
        (by change C = U * (U⁻¹ * C); group)
    · exact commute_fixed_of_generators p D hDperm hDcubic

/-- Native Clifford descent from the exact local-net and twisted Clifford
identifications in the paper's tetrahedral branch. -/
theorem native_clifford_of_tetrahedral_net (G : GateLibrary) {n k : ℕ}
    (hwidth : ∀ g, G.arity g < n) (hk : k < n) (hthree : 3 ≤ k)
    (p : Placement 3 n) (C : (QubitMatrix n)ˣ) (hU : IsUnitary (C : QubitMatrix n))
    (hblocks : ∀ J : Finset (Fin n), J.card = k → Normalizes C (localFixed J))
    (hfixed : ∀ g, Fixed (G.matrix g))
    (htwist : ∀ a : GateApplication G n, PermInvariantCliffordTwist
      ((C : QubitMatrix n) * place a.placement (G.matrix a.gate) * (C : QubitMatrix n).conjTranspose)) :
    ∀ g, IsCliffordUnitary (G.matrix g) := by
  obtain ⟨V,hVchoice,hV,D,hD,hDec,hDcomm⟩ := tetrahedral_net_hadamard_factor hk hthree p C hU hblocks
  let H := tensorPower V n
  have hH : IsUnitary H := tensorPower_isUnitary hV n
  have hHC : IsCliffordUnitary H := by
    rcases hVchoice with h | h
    · simp only [H,h,tensorPower_one]
      exact isCliffordUnitary_one n
    · simpa only [H,h,hadamardTensor] using hadamardTensor_clifford n
  intro g
  let e : Placement (G.arity g) n := Fin.castLEEmb (hwidth g).le
  let i : Fin n := ⟨G.arity g,hwidth g⟩
  let A := place e (G.matrix g)
  have hi : i ∉ Set.range e := by
    rintro ⟨j,hj⟩
    have h : j.val = G.arity g := congrArg Fin.val hj
    omega
  have hA : IsUnitary A := place_isUnitary _ (G.unitary g)
  have hDA : Commute D A := hDcomm A (fixed_place _ (hfixed g))
  have he : (C : QubitMatrix n) * A * (C : QubitMatrix n).conjTranspose =
      H * A * H.conjTranspose := by
    rw [hDec,Matrix.conjTranspose_mul]
    change (H*D)*A*(D.conjTranspose*H.conjTranspose) = _
    calc
      _ = H * (D*A) * D.conjTranspose * H.conjTranspose := by simp only [mul_assoc]
      _ = H * A * (D*D.conjTranspose) * H.conjTranspose := by
        rw [hDA.eq]
        simp only [mul_assoc]
      _ = _ := by rw [hD.2,mul_one]
  have hT : PermInvariantCliffordTwist (H * A * H.conjTranspose) := by
    rw [← he]
    exact htwist ⟨g,e⟩
  have hTcl : IsCliffordUnitary (H*A*H.conjTranspose) := by
    apply clifford_of_twist_of_spectator ((hH.mul hA).mul (conjTranspose_isUnitary hH)) i _ hT
    intro z
    exact tensor_placed_commutes_site (fun _ => V) (fun _ => hV) e (G.matrix g) i hi (axis z)
  have hcl := CliffordCircuitEstimator.clifford_mul
    (CliffordCircuitEstimator.clifford_mul (clifford_adjoint hHC) hTcl) hHC
  have hback : H.conjTranspose * (H*A*H.conjTranspose) * H = A := by
    calc
      _ = (H.conjTranspose*H) * A * (H.conjTranspose*H) := by simp only [mul_assoc]
      _ = A := by rw [hH.1,one_mul,mul_one]
  rw [hback] at hcl
  exact (isCliffordUnitary_place_iff e (G.unitary g)).mp hcl

theorem native_cliffordCondition_of_tetrahedral_net (G : GateLibrary) {n k : ℕ}
    (hwidth : ∀ g, G.arity g < n) (hk : k < n) (hthree : 3 ≤ k)
    (p : Placement 3 n) (C : (QubitMatrix n)ˣ) (hU : IsUnitary (C : QubitMatrix n))
    (hblocks : ∀ J : Finset (Fin n), J.card = k → Normalizes C (localFixed J))
    (hfixed : ∀ g, Fixed (G.matrix g))
    (htwist : ∀ a : GateApplication G n, PermInvariantCliffordTwist
      ((C : QubitMatrix n) * place a.placement (G.matrix a.gate) * (C : QubitMatrix n).conjTranspose)) :
    SatisfiesCliffordCondition G := by
  refine ⟨identityFrame, fun g => ?_⟩
  simpa [inFrame, identityFrame, tensorPower_one] using
    native_clifford_of_tetrahedral_net G hwidth hk hthree p C hU hblocks hfixed htwist g

end
end AdditiveDichotomyRebuild.NativeTetrahedral
