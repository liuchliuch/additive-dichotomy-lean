import AdditiveDichotomyRebuild.StandardUnaryInfinite
import AdditiveDichotomyRebuild.NoncommutingUnaryNativeControl
import AdditiveDichotomyRebuild.FullUnaryNonlocalWitness
import AdditiveDichotomyRebuild.ClosedMatrixDerivedTrace
import AdditiveDichotomyRebuild.DerivedMatrixTraceless
import AdditiveDichotomyRebuild.ClosedMatrixExponentialGenerationConjugation
import AdditiveDichotomyRebuild.NativeScalarSaturationLieDerived

/-! At width one, the original standard H and T gates conjugate the
actual commutator flow through all three Pauli directions. -/
namespace AdditiveDichotomyRebuild.StandardUnaryFlow

open GateSemantics StandardQuantumGateLibrary StandardQuantumGateInverse
open MainDichotomySpecification (unaryH unaryT invSqrtTwo invSqrtTwo_sq)
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open NoncommutingUnaryNativeControl (unaryMatrixEquiv unaryMatrixEquiv_apply)
open ClosedMatrixIdentityComponent ClosedMatrixCommutatorClosure ClosedMatrixFlowLie
open ClosedMatrixDerivedTrace ClosedMatrixExponentialGeneration PositiveInvariantLieDecomposition
open NativeCompactWordNet PositiveWordSubstitution
open scoped Matrix Matrix.Norms.L2Operator

attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev standardGroup (n : ℕ) := nativeMatrixMonoid standardLibrary n
abbrev standardCommGroup (n : ℕ) := commutatorClosure (standardGroup n)
abbrev standardCommFlow (n : ℕ) :=
  matrixFlowLieSubalgebra (standardCommGroup n) (commutatorClosure_closed (standardGroup n))

/-- Literal conjugation maps the actual commutator flow to itself, since it
restricts to a Lie homomorphism on the original closed group flow. -/
theorem nativeCommFlow_conjugate_mem {G : GateLibrary} {n : ℕ} {U X : QubitMatrix n}
    (hU : U ∈ nativeMatrixMonoid G n)
    (hX : X ∈ matrixFlowLieSubalgebra (commutatorClosure (nativeMatrixMonoid G n))
      (commutatorClosure_closed (nativeMatrixMonoid G n))) :
    U * X * Uᴴ ∈ matrixFlowLieSubalgebra (commutatorClosure (nativeMatrixMonoid G n))
      (commutatorClosure_closed (nativeMatrixMonoid G n)) := by
  let H := nativeMatrixMonoid G n
  let hc := nativeMatrixMonoid_closed G n
  let hu := nativeMatrixMonoid_unitary G n
  let hs := nativeMatrixMonoid_star G n
  let L := matrixFlowLieSubalgebra H hc
  have hmap := flowLie_commutatorClosure_eq_derivedMatrices H hc hu hs
  change X ∈ (matrixFlowLieSubalgebra (commutatorClosure H) _).toSubmodule at hX
  rw [hmap] at hX
  obtain ⟨Y, hY, hYX⟩ : ∃ Y : L, Y ∈ derived L ∧ (Y : QubitMatrix n) = X := hX
  have hstarU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem (hu hU)
  have hcMul (A B : QubitMatrix n) : (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A*B) * Uᴴ := by
    calc
      _ = U * A * (Uᴴ * U) * B * Uᴴ := by noncomm_ring
      _ = _ := by rw [hstarU, mul_one, mul_assoc U A B]
  let f : L →ₗ⁅ℝ⁆ L := {
    toFun := fun V => ⟨U * (V : QubitMatrix n) * Uᴴ,
      flowLie_conjugate_mem H hc hu hs hU V.property⟩
    map_add' := by
      intro A B
      apply Subtype.ext
      change U * ((A : QubitMatrix n) + B) * Uᴴ = U * A * Uᴴ + U * B * Uᴴ
      rw [mul_add, add_mul]
    map_smul' := by
      intro c A
      apply Subtype.ext
      change U * (c • (A : QubitMatrix n)) * Uᴴ = c • (U * A * Uᴴ)
      rw [mul_smul_comm, smul_mul_assoc]
    map_lie' := by
      intro A B
      apply Subtype.ext
      change U * ((A : QubitMatrix n)*B-B*A) * Uᴴ =
        (U * A * Uᴴ)*(U * B * Uᴴ) - (U * B * Uᴴ)*(U * A * Uᴴ)
      rw [mul_sub, sub_mul, hcMul, hcMul] }
  have hf : f Y ∈ derived L := (LieIdeal.derivedSeries_map_le (f := f) 1) (LieIdeal.mem_map hY)
  change U*X*Uᴴ ∈ (matrixFlowLieSubalgebra (commutatorClosure H) _).toSubmodule
  rw [hmap]
  exact ⟨f Y, hf, by change U*(Y : QubitMatrix n)*Uᴴ = _; rw [hYX]⟩

theorem nativeCommFlow_trace_zero {G : GateLibrary} {n : ℕ} {X : QubitMatrix n}
    (hX : X ∈ matrixFlowLieSubalgebra (commutatorClosure (nativeMatrixMonoid G n))
      (commutatorClosure_closed (nativeMatrixMonoid G n))) : Matrix.trace X = 0 := by
  let H := nativeMatrixMonoid G n
  let hc := nativeMatrixMonoid_closed G n
  have hd := flowLie_commutatorClosure_eq_derivedMatrices H hc
    (nativeMatrixMonoid_unitary G n) (nativeMatrixMonoid_star G n)
  change X ∈ (matrixFlowLieSubalgebra (commutatorClosure H) _).toSubmodule at hX
  rw [hd] at hX
  obtain ⟨Y, hY, rfl⟩ : ∃ Y : matrixFlowLieSubalgebra H hc, Y ∈ derived _ ∧
      (Y : QubitMatrix n) = X := hX
  exact DerivedMatrixTraceless.trace_eq_zero_of_mem_derived _ Y hY

theorem gate_mem_nativeMatrixMonoid {G : GateLibrary} {n : ℕ} (a : GateApplication G n) :
    a.matrix ∈ nativeMatrixMonoid G n := by
  change a.matrix ∈ (nativeMatrixMonoid G n : Set (QubitMatrix n))
  rw [nativeMatrixMonoid_carrier]
  apply subset_closure
  exact ⟨[⟨a, false⟩], by simp [evaluateSigned, SignedApplication.matrix]⟩

theorem unaryH_mem_standardGroup : unaryMatrixEquiv unaryH ∈ standardGroup 1 := by
  have h := gate_mem_nativeMatrixMonoid StandardUnaryInfinite.hadamardApplication
  rw [StandardUnaryInfinite.hadamardApplication_matrix] at h
  exact h

theorem unaryT_mem_standardGroup : unaryMatrixEquiv unaryT ∈ standardGroup 1 := by
  have h := gate_mem_nativeMatrixMonoid StandardUnaryInfinite.tApplication
  rw [StandardUnaryInfinite.tApplication_matrix] at h
  exact h

local notation "Unary" => OneSitePauliAlgebra.UnaryMatrix

/-- The second power of T, with its exact complex phase. -/
def phaseS : Unary := !![1, 0; 0, Complex.I]

theorem unaryT_sq : unaryT ^ 2 = phaseS := by
  have hp : ((1 + Complex.I) * invSqrtTwo)^2 = Complex.I := by
    rw [mul_pow, invSqrtTwo_sq]
    calc
      _ = (1 + 2*Complex.I + Complex.I^2) * (1/2 : ℂ) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unaryT, phaseS, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two, hp]

theorem phaseS_sq : phaseS ^ 2 = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseS, pauliZ, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

theorem phaseS_mem_standardGroup : unaryMatrixEquiv phaseS ∈ standardGroup 1 := by
  rw [← unaryT_sq, map_pow]
  exact (standardGroup 1).pow_mem unaryT_mem_standardGroup 2

theorem pauliZ_mem_standardGroup : unaryMatrixEquiv pauliZ ∈ standardGroup 1 := by
  rw [← phaseS_sq, map_pow]
  exact (standardGroup 1).pow_mem phaseS_mem_standardGroup 2

def unaryAd (U A : Unary) : Unary := U * A * Uᴴ

theorem hadamard_pauliZ : unaryAd unaryH pauliZ = pauliX := by
  rw [unaryAd, unaryH_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unaryH, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [invSqrtTwo_sq]

theorem hadamard_pauliX : unaryAd unaryH pauliX = pauliZ := by
  rw [← hadamard_pauliZ]
  have h := MainDichotomySpecification.unaryH_isUnitary
  have hi : unaryH * unaryHᴴ = 1 := h.2
  rw [unaryH_adjoint] at hi
  simp only [unaryAd, unaryH_adjoint]
  calc
    _ = (unaryH * unaryH) * pauliZ * (unaryH * unaryH) := by noncomm_ring
    _ = _ := by rw [hi, one_mul, mul_one]

theorem phaseS_pauliX : unaryAd phaseS pauliX = pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unaryAd, phaseS, pauliX, pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.star_def, Complex.conj_I]

theorem phaseS_pauliY : unaryAd phaseS pauliY = -pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unaryAd, phaseS, pauliX, pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.star_def, Complex.conj_I, Complex.I_mul_I]

private theorem pauliX_on_axes : unaryAd pauliX pauliX = pauliX ∧
    unaryAd pauliX pauliY = -pauliY ∧ unaryAd pauliX pauliZ = -pauliZ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [unaryAd, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.star_def]

private theorem pauliZ_on_axes : unaryAd pauliZ pauliX = -pauliX ∧
    unaryAd pauliZ pauliY = -pauliY ∧ unaryAd pauliZ pauliZ = pauliZ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [unaryAd, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.star_def]

private theorem unaryMatrixEquiv_ad (U A : Unary) :
    unaryMatrixEquiv (unaryAd U A) = unaryMatrixEquiv U * unaryMatrixEquiv A * (unaryMatrixEquiv U)ᴴ := by
  change unaryMatrixEquiv (U * A * star U) = _
  rw [map_mul, map_mul, map_star]
  rfl

theorem pauliX_mem_standardGroup : unaryMatrixEquiv pauliX ∈ standardGroup 1 := by
  rw [← hadamard_pauliZ, unaryMatrixEquiv_ad]
  exact (standardGroup 1).mul_mem
    ((standardGroup 1).mul_mem unaryH_mem_standardGroup pauliZ_mem_standardGroup)
    (nativeMatrixMonoid_star standardLibrary 1 _ unaryH_mem_standardGroup)

def imaginaryAxis (A : Unary) : QubitMatrix 1 := Complex.I • unaryMatrixEquiv A

private theorem imaginaryAxis_neg (A : Unary) : imaginaryAxis (-A) = -imaginaryAxis A := by
  simp only [imaginaryAxis, map_neg, smul_neg]

private def adLinear (U : QubitMatrix 1) : QubitMatrix 1 →ₗ[ℝ] QubitMatrix 1 where
  toFun X := U * X * Uᴴ
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by rw [mul_smul_comm, smul_mul_assoc]; rfl

private theorem adLinear_axis (U A : Unary) :
    adLinear (unaryMatrixEquiv U) (imaginaryAxis A) = imaginaryAxis (unaryAd U A) := by
  change unaryMatrixEquiv U * (Complex.I • unaryMatrixEquiv A) * (unaryMatrixEquiv U)ᴴ = _
  rw [mul_smul_comm, smul_mul_assoc, imaginaryAxis, unaryMatrixEquiv_ad]

private theorem adLinear_mem {U A : QubitMatrix 1} (hU : U ∈ standardGroup 1)
    (hA : A ∈ standardCommFlow 1) : adLinear U A ∈ standardCommFlow 1 :=
  nativeCommFlow_conjugate_mem hU hA

private theorem unaryMatrixEquiv_trace (A : Unary) : Matrix.trace (unaryMatrixEquiv A) = Matrix.trace A :=
  Equiv.sum_comp NoncommutingUnaryNativeControl.oneBitEquiv (fun i => A i i)

private theorem unaryMatrixEquiv_real_smul (c : ℝ) (A : Unary) :
    unaryMatrixEquiv (c • A) = c • unaryMatrixEquiv A :=
  unaryMatrixEquiv.toAlgEquiv.toAlgHom.map_smul_of_tower c A

theorem skew_expansion {A : QubitMatrix 1} (hskew : Aᴴ = -A) (htrace : Matrix.trace A = 0) :
    ∃ x y z : ℝ, A = x • imaginaryAxis pauliX + y • imaginaryAxis pauliY + z • imaginaryAxis pauliZ := by
  let B := unaryMatrixEquiv.symm ((-Complex.I) • A)
  have hB : B ∈ LocalAdjointProductRigidity.tracelessHermitian := by
    rw [LocalAdjointProductRigidity.mem_tracelessHermitian]
    constructor
    · change star (unaryMatrixEquiv.symm ((-Complex.I) • A)) = _
      rw [← map_star]
      congr 1
      change ((-Complex.I) • A)ᴴ = (-Complex.I) • A
      simp only [neg_smul, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_I, hskew, smul_neg, neg_neg]
    · rw [← unaryMatrixEquiv_trace]
      change Matrix.trace (unaryMatrixEquiv (unaryMatrixEquiv.symm ((-Complex.I) • A))) = 0
      rw [StarAlgEquiv.apply_symm_apply, Matrix.trace_smul, htrace, smul_zero]
  let x := (OneSitePauliAlgebra.vectorPart B).x
  let y := (OneSitePauliAlgebra.vectorPart B).y
  let z := (OneSitePauliAlgebra.vectorPart B).z
  have hxyz : B = x • pauliX + y • pauliY + z • pauliZ :=
    FullUnaryNonlocalWitness.tracelessHermitian_xyz hB
  have hmap := congrArg unaryMatrixEquiv hxyz
  simp only [map_add, unaryMatrixEquiv_real_smul] at hmap
  refine ⟨x,y,z,?_⟩
  calc
    A = Complex.I • unaryMatrixEquiv B := by
      change A = Complex.I • unaryMatrixEquiv (unaryMatrixEquiv.symm ((-Complex.I) • A))
      rw [StarAlgEquiv.apply_symm_apply, smul_smul]
      norm_num [Complex.I_mul_I]
    _ = _ := by
      rw [hmap]
      simp only [imaginaryAxis, smul_add, smul_comm Complex.I]

private theorem pauli_axes_of_invariant_space (P : Submodule ℝ (QubitMatrix 1))
    (hconj : ∀ {U A : QubitMatrix 1}, U ∈ standardGroup 1 → A ∈ P → adLinear U A ∈ P)
    {A : QubitMatrix 1} (hA : A ∈ P) (hskew : Aᴴ = -A) (htrace : Matrix.trace A = 0)
    (hne : A ≠ 0) : imaginaryAxis pauliX ∈ P ∧ imaginaryAxis pauliY ∈ P ∧ imaginaryAxis pauliZ ∈ P := by
  obtain ⟨x, y, z, hxyz⟩ := skew_expansion hskew htrace
  have hcancel (c : ℝ) (hc : c ≠ 0) {B : QubitMatrix 1} (hB : c • B ∈ P) : B ∈ P := by
    have h := P.smul_mem c⁻¹ hB
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h
  have projectX : (2*x) • imaginaryAxis pauliX ∈ P := by
    have h := P.add_mem hA (hconj pauliX_mem_standardGroup hA)
    have he : A + adLinear (unaryMatrixEquiv pauliX) A = (2*x) • imaginaryAxis pauliX := by
      rw [hxyz]
      simp only [map_add, map_smul, adLinear_axis, pauliX_on_axes.1,
        pauliX_on_axes.2.1, pauliX_on_axes.2.2, imaginaryAxis_neg]
      module
    rwa [he] at h
  have projectZ : (2*z) • imaginaryAxis pauliZ ∈ P := by
    have h := P.add_mem hA (hconj pauliZ_mem_standardGroup hA)
    have he : A + adLinear (unaryMatrixEquiv pauliZ) A = (2*z) • imaginaryAxis pauliZ := by
      rw [hxyz]
      simp only [map_add, map_smul, adLinear_axis, pauliZ_on_axes.1,
        pauliZ_on_axes.2.1, pauliZ_on_axes.2.2, imaginaryAxis_neg]
      module
    rwa [he] at h
  have hX : imaginaryAxis pauliX ∈ P := by
    by_cases hx : x = 0
    · by_cases hz : z = 0
      · have hy : y ≠ 0 := by
          intro hy
          apply hne
          simp only [hxyz, hx, hy, hz, zero_smul, add_zero]
        simp only [hxyz, hx, hz, zero_smul, zero_add, add_zero] at hA
        have hY := hcancel y hy hA
        have hneg := hconj phaseS_mem_standardGroup hY
        rw [adLinear_axis, phaseS_pauliY, imaginaryAxis_neg] at hneg
        simpa only [neg_neg] using P.neg_mem hneg
      · have hZ := hcancel (2*z) (mul_ne_zero (by norm_num) hz) projectZ
        simpa only [adLinear_axis, hadamard_pauliZ] using hconj unaryH_mem_standardGroup hZ
    · exact hcancel (2*x) (mul_ne_zero (by norm_num) hx) projectX
  refine ⟨hX, ?_, ?_⟩
  · simpa only [adLinear_axis, phaseS_pauliX] using hconj phaseS_mem_standardGroup hX
  · simpa only [adLinear_axis, hadamard_pauliX] using hconj unaryH_mem_standardGroup hX

/-- One nonzero direction in the actual standard commutator flow suffices
for all physical traceless skew-adjoint unary matrices. -/
theorem traceless_skew_mem_standardCommFlow
    (hne : ∃ X ∈ standardCommFlow 1, X ≠ 0) {A : QubitMatrix 1}
    (hskew : Aᴴ = -A) (htrace : Matrix.trace A = 0) : A ∈ standardCommFlow 1 := by
  obtain ⟨X, hX, hXne⟩ := hne
  have hxskew := ((mem_matrixFlowLieSubalgebra _ _ _).mp hX).1
  have hxtrace := nativeCommFlow_trace_zero hX
  obtain ⟨hP, hQ, hR⟩ := pauli_axes_of_invariant_space (standardCommFlow 1).toSubmodule
    (fun hU hA => adLinear_mem hU hA) hX hxskew hxtrace hXne
  obtain ⟨x,y,z,hxyz⟩ := skew_expansion hskew htrace
  rw [hxyz]
  exact (standardCommFlow 1).add_mem
    ((standardCommFlow 1).add_mem ((standardCommFlow 1).smul_mem x hP)
      ((standardCommFlow 1).smul_mem y hQ)) ((standardCommFlow 1).smul_mem z hR)

open NativeCompactFlowWitness NativeScalarSaturationLie

private theorem saturated_adLinear_mem {U A : QubitMatrix 1} (hU : U ∈ standardGroup 1)
    (hA : A ∈ nativeFlowLieAlgebra standardLibrary 1) : adLinear U A ∈ nativeFlowLieAlgebra standardLibrary 1 := by
  obtain ⟨hskew, hflow⟩ := (mem_nativeFlowLieAlgebra standardLibrary 1 A).mp hA
  apply (mem_nativeFlowLieAlgebra standardLibrary 1 _).mpr
  constructor
  · change (U * A * Uᴴ)ᴴ = -(U * A * Uᴴ)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hskew,
      mul_neg, neg_mul, mul_assoc]
  · intro t
    have he : t • adLinear U A = U * (t • A) * Uᴴ := (map_smul (adLinear U) t A).symm
    rw [he, exp_conjugate_unitary _ _ (nativeMatrixMonoid_unitary standardLibrary 1 hU)]
    exact (scalarSaturatedNativeMatrixMonoid standardLibrary 1).mul_mem
      ((scalarSaturatedNativeMatrixMonoid standardLibrary 1).mul_mem
        (nativeMatrixMonoid_le_saturated standardLibrary 1 hU) (hflow t))
      (nativeMatrixMonoid_le_saturated standardLibrary 1 (nativeMatrixMonoid_star standardLibrary 1 _ hU))

private theorem pauli_XY_not_commuting : pauliX * pauliY ≠ pauliY * pauliX := by
  intro he
  have hz := congrArg (fun A : Unary => (A 0 0).im) he
  norm_num [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two] at hz

private theorem imaginary_XY_not_commuting :
    imaginaryAxis pauliX * imaginaryAxis pauliY ≠ imaginaryAxis pauliY * imaginaryAxis pauliX := by
  intro he
  simp only [imaginaryAxis, smul_mul_smul, Complex.I_mul_I, neg_one_smul, neg_inj, ← map_mul] at he
  exact pauli_XY_not_commuting (unaryMatrixEquiv.injective he)

/-- The only input is projective infinitude of the original unary gate
group. The nonzero derived direction survives removal of scalar saturation. -/
theorem standardCommFlow_nonzero_of_projectiveInfinite
    (hInf : ¬ Finite (ProjectiveTower.projectiveWidthGroup standardLibrary 1)) :
    ∃ X ∈ standardCommFlow 1, X ≠ 0 := by
  obtain ⟨W, hW, htW, _, hneW⟩ := exists_traceless_native_lie_generator standardLibrary 1 hInf
  have hskW := ((mem_nativeFlowLieAlgebra standardLibrary 1 W).mp hW).1
  let L := nativeFlowLieAlgebra standardLibrary 1
  obtain ⟨hX,hY,_⟩ := pauli_axes_of_invariant_space L.toSubmodule
    (fun hU hA => saturated_adLinear_mem hU hA) hW hskW htW hneW
  let X : L := ⟨imaginaryAxis pauliX, hX⟩
  let Y : L := ⟨imaginaryAxis pauliY, hY⟩
  obtain ⟨Z,hZ,hEq⟩ := saturated_derived_exists_native_derived standardLibrary 1 ⁅X,Y⁆
    (bracket_mem_derived X Y)
  refine ⟨(Z : QubitMatrix 1), derived_mem_flowLie_commutatorClosure _ _ hZ, ?_⟩
  rw [hEq]
  exact sub_ne_zero.mpr imaginary_XY_not_commuting

theorem traceless_skew_mem_standardCommFlow_of_projectiveInfinite
    (hInf : ¬ Finite (ProjectiveTower.projectiveWidthGroup standardLibrary 1)) {A : QubitMatrix 1}
    (hskew : Aᴴ = -A) (htrace : Matrix.trace A = 0) : A ∈ standardCommFlow 1 :=
  traceless_skew_mem_standardCommFlow (standardCommFlow_nonzero_of_projectiveInfinite hInf) hskew htrace

/-- Every physical traceless skew-adjoint unary matrix generates a flow in
the original standard commutator group. -/
theorem traceless_skew_mem_standard_unary {A : QubitMatrix 1}
    (hskew : Aᴴ = -A) (htrace : Matrix.trace A = 0) : A ∈ standardCommFlow 1 :=
  traceless_skew_mem_standardCommFlow_of_projectiveInfinite
    StandardUnaryInfinite.not_finite_projectiveWidthGroup hskew htrace

end
end AdditiveDichotomyRebuild.StandardUnaryFlow
