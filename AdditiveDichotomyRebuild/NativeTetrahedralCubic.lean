import AdditiveDichotomyRebuild.NativeTetrahedralPauliOrbits
import AdditiveDichotomyRebuild.NativeFrameTowerTransport
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! The physical permutation and cubic generators on three wires. All
displayed identities are checked over Gaussian integers before transport to
complex matrices. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics PauliSamplingCoordinates ProjectiveTower
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

def pairSwap : Fin 3 → Equiv.Perm (Fin 3) :=
  ![Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1]

def cubic : QubitMatrix 3 := orbitMatrix 4 + orbitMatrix 5

def alternatingCubic : QubitMatrix 3 := orbitMatrix 4 - orbitMatrix 5

private abbrev GaussianMatrix := Matrix (Bits 3) (Bits 3) GaussianInt

private def gI : GaussianInt := ⟨0, 1⟩

private def gaussianPauli : Fin 4 → Matrix Bit Bit GaussianInt :=
  ![1, !![0, 1; 1, 0], !![0, -gI; gI, 0], !![1, 0; 0, -1]]

def gaussianTensor {n : ℕ} (p : Label n) : Matrix (Bits n) (Bits n) GaussianInt :=
  fun y x => ∏ i, gaussianPauli (p i) (y i) (x i)

private def gaussianOrbit (i : Fin 6) : GaussianMatrix :=
  ∑ p ∈ labelOrbit (representative i), gaussianTensor p

private def gaussianPermutation (σ : Equiv.Perm (Fin 3)) : GaussianMatrix :=
  fun y x => if y = wireAction σ x then 1 else 0

private def gaussianCubic : GaussianMatrix := gaussianOrbit 4 + gaussianOrbit 5

def gaussianToComplex {n : ℕ} : Matrix (Bits n) (Bits n) GaussianInt →+* QubitMatrix n where
  toFun A := A.map GaussianInt.toComplex
  map_zero' := by ext; simp
  map_one' := Matrix.map_one _ (map_zero _) (map_one _)
  map_add' _ _ := by ext; simp
  map_mul' _ _ := Matrix.map_mul

private abbrev complexMatrix := gaussianToComplex (n := 3)

theorem gaussianToComplex_smul {n : ℕ} (r : GaussianInt) (A : Matrix (Bits n) (Bits n) GaussianInt) :
    gaussianToComplex (r • A) = GaussianInt.toComplex r • gaussianToComplex A := by
  ext y x
  exact map_mul GaussianInt.toComplex r (A y x)

private theorem gaussianPauli_apply (j : Fin 4) (y x : Bit) :
    GaussianInt.toComplex (gaussianPauli j y x) = unaryPauli j y x := by
  fin_cases j <;> fin_cases y <;> fin_cases x <;>
    simp [gaussianPauli, gI, GaussianInt.toComplex_def', unaryPauli,
      pauliX, pauliY, pauliZ]

@[simp] theorem gaussianToComplex_tensor {n : ℕ} (p : Label n) :
    gaussianToComplex (gaussianTensor p) = pauli p := by
  ext y x
  change GaussianInt.toComplex (∏ i, gaussianPauli (p i) (y i) (x i)) = _
  simp only [map_prod, gaussianPauli_apply, pauli, tensor]

@[simp] private theorem complexMatrix_orbit (i : Fin 6) :
    complexMatrix (gaussianOrbit i) = orbitMatrix i := by
  simp only [gaussianOrbit, map_sum, gaussianToComplex_tensor, orbitMatrix]

@[simp] private theorem complexMatrix_permutation (σ : Equiv.Perm (Fin 3)) :
    complexMatrix (gaussianPermutation σ) = physicalPermutation σ := by
  ext y x
  change GaussianInt.toComplex (if y = wireAction σ x then 1 else 0) =
    (if y = wireAction σ x then 1 else 0)
  split <;> simp_all

@[simp] private theorem complexMatrix_cubic : complexMatrix gaussianCubic = cubic := by
  simp [gaussianCubic, cubic]

def gaussianEntryDecidable {n : ℕ} (A B : Matrix (Bits n) (Bits n) GaussianInt) :
    Decidable (∀ (y x : Bits n), A y x = B y x) :=
  @Fintype.decidableForallFintype _ _ (fun y =>
    @Fintype.decidableForallFintype _ _ (fun x =>
      (inferInstance : DecidableEq GaussianInt) (A y x) (B y x)) inferInstance) inferInstance

theorem gaussianChecked {n : ℕ} {A B : Matrix (Bits n) (Bits n) GaussianInt}
    (h : @decide _ (gaussianEntryDecidable A B) = true) : A = B :=
  Matrix.ext (@of_decide_eq_true _ (gaussianEntryDecidable A B) h)

private theorem gIdentity : gaussianOrbit 0 = 1 := by
  exact gaussianChecked (by decide +kernel)

private theorem gPair (i : Fin 3) :
    gaussianOrbit (Fin.castLE (by decide : 4 ≤ 6) i.succ) + 1 =
      2 * gaussianPermutation (pairSwap i) := by
  fin_cases i <;> exact gaussianChecked (by decide +kernel)

private theorem gAlternating :
    gaussianOrbit 3 * gaussianOrbit 1 - gaussianOrbit 1 * gaussianOrbit 3 =
      ((-2 * gI : GaussianInt) • (gaussianOrbit 4 - gaussianOrbit 5)) := by
  exact gaussianChecked (by decide +kernel)

private theorem gSquare :
    gaussianCubic ^ 2 = 2 * ∑ σ : Equiv.Perm (Fin 3), gaussianPermutation σ := by
  exact gaussianChecked (by decide +kernel)

private theorem gTrace : Matrix.trace gaussianCubic = 0 := by decide +kernel

private theorem gConjugateSum :
    gaussianCubic = ∑ σ : Equiv.Perm (Fin 3),
      gaussianPermutation σ * gaussianTensor ![1, 2, 3] * gaussianPermutation σ⁻¹ := by
  exact gaussianChecked (by decide +kernel)

@[simp] theorem orbit_identity : orbitMatrix 0 = 1 := by
  simpa only [complexMatrix_orbit, map_one] using congrArg complexMatrix gIdentity

theorem orbit_pair (i : Fin 3) :
    orbitMatrix (Fin.castLE (by decide : 4 ≤ 6) i.succ) + 1 =
      2 * physicalPermutation (pairSwap i) := by
  simpa only [map_add, map_mul, map_one, map_ofNat, complexMatrix_orbit,
    complexMatrix_permutation] using congrArg complexMatrix (gPair i)

theorem orbit_commutator :
    orbitMatrix 3 * orbitMatrix 1 - orbitMatrix 1 * orbitMatrix 3 =
      (-2 * Complex.I : ℂ) • alternatingCubic := by
  have hI : GaussianInt.toComplex gI = Complex.I := by
    simp [gI, GaussianInt.toComplex_def']
  simpa only [map_sub, map_mul, map_neg, map_ofNat, gaussianToComplex_smul, hI,
    complexMatrix_orbit, alternatingCubic] using congrArg complexMatrix gAlternating

theorem cubic_square :
    cubic ^ 2 = 2 * ∑ σ : Equiv.Perm (Fin 3), physicalPermutation σ := by
  simpa only [map_pow, map_mul, map_sum, map_ofNat, complexMatrix_cubic,
    complexMatrix_permutation] using congrArg complexMatrix gSquare

def symmetricProjection : QubitMatrix 3 :=
  (1 / 6 : ℂ) • ∑ σ : Equiv.Perm (Fin 3), physicalPermutation σ

theorem cubic_square_sym : cubic ^ 2 = (12 : ℂ) • symmetricProjection := by
  rw [cubic_square, symmetricProjection, smul_smul]
  norm_num [Algebra.smul_def]
  rw [map_ofNat]

theorem cubic_trace_zero : Matrix.trace cubic = 0 := by
  rw [← complexMatrix_cubic]
  change (∑ i, GaussianInt.toComplex (gaussianCubic i i)) = 0
  rw [← map_sum]
  change GaussianInt.toComplex (Matrix.trace gaussianCubic) = 0
  rw [gTrace, map_zero]

theorem cubic_sum :
    cubic = ∑ σ : Equiv.Perm (Fin 3),
      physicalPermutation σ * pauli ![1, 2, 3] * (physicalPermutation σ).conjTranspose := by
  have hPerm (σ : Equiv.Perm (Fin 3)) :
      physicalPermutation σ⁻¹ = (physicalPermutation σ).conjTranspose := by
    unfold physicalPermutation
    rw [permutationMatrix_conjTranspose]
    change permutationMatrix (wireActionHom 3 σ⁻¹) =
      permutationMatrix ((wireActionHom 3 σ)⁻¹)
    rw [map_inv]
  simpa only [map_sum, map_mul, complexMatrix_cubic, gaussianToComplex_tensor,
    complexMatrix_permutation, hPerm] using congrArg complexMatrix gConjugateSum

def fixedAlgebra (n : ℕ) : Subalgebra ℂ (QubitMatrix n) where
  carrier := {A | Fixed A}
  mul_mem' hA hB := ⟨hA.1.mul_right hB.1, hA.2.1.mul_right hB.2.1, hA.2.2.mul_right hB.2.2⟩
  add_mem' hA hB := ⟨hA.1.add_right hB.1, hA.2.1.add_right hB.2.1, hA.2.2.add_right hB.2.2⟩
  one_mem' := ⟨Commute.one_right _, Commute.one_right _, Commute.one_right _⟩
  zero_mem' := ⟨Commute.zero_right _, Commute.zero_right _, Commute.zero_right _⟩
  algebraMap_mem' c := ⟨Algebra.commute_algebraMap_right c _, Algebra.commute_algebraMap_right c _,
    Algebra.commute_algebraMap_right c _⟩

theorem fixed_physicalPermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Fixed (physicalPermutation σ) :=
  ⟨NativeFrameTowerTransport.tensorPower_commutes_physicalPermutation (unaryPauli 1) σ,
    NativeFrameTowerTransport.tensorPower_commutes_physicalPermutation (unaryPauli 3) σ,
    NativeFrameTowerTransport.tensorPower_commutes_physicalPermutation rotation σ⟩

def cubicGenerated : Subalgebra ℂ (QubitMatrix 3) :=
  Algebra.adjoin ℂ (Set.range (physicalPermutation (n := 3)) ∪ {cubic})

private theorem orbit_pair_mem (i : Fin 3) :
    orbitMatrix (Fin.castLE (by decide : 4 ≤ 6) i.succ) ∈ cubicGenerated := by
  have hswap : physicalPermutation (pairSwap i) ∈ cubicGenerated :=
    Algebra.subset_adjoin (Or.inl ⟨pairSwap i, rfl⟩)
  have htwo : (2 : QubitMatrix 3) ∈ cubicGenerated := cubicGenerated.natCast_mem 2
  have h := cubicGenerated.sub_mem (cubicGenerated.mul_mem htwo hswap)
    cubicGenerated.one_mem
  rwa [← orbit_pair i, add_sub_cancel_right] at h

private theorem alternatingCubic_mem : alternatingCubic ∈ cubicGenerated := by
  have h1 : orbitMatrix 1 ∈ cubicGenerated := orbit_pair_mem 0
  have h3 : orbitMatrix 3 ∈ cubicGenerated := orbit_pair_mem 2
  have hcomm := cubicGenerated.sub_mem (cubicGenerated.mul_mem h3 h1)
    (cubicGenerated.mul_mem h1 h3)
  rw [orbit_commutator] at hcomm
  have h := cubicGenerated.smul_mem hcomm (-2 * Complex.I : ℂ)⁻¹
  have hn : (-2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at h

/-- Every invariant on the three-wire block is generated by physical
permutations and the symmetric cubic. -/
theorem fixed_three_mem_cubicGenerated (A : QubitMatrix 3) (hA : Fixed A) :
    A ∈ cubicGenerated := by
  have hC : cubic ∈ cubicGenerated := Algebra.subset_adjoin (Or.inr rfl)
  have h4 : orbitMatrix 4 ∈ cubicGenerated := by
    have h := cubicGenerated.smul_mem (cubicGenerated.add_mem hC alternatingCubic_mem) (1 / 2 : ℂ)
    convert h using 1
    dsimp [cubic, alternatingCubic]
    module
  have h5 : orbitMatrix 5 ∈ cubicGenerated := by
    have h := cubicGenerated.smul_mem (cubicGenerated.sub_mem hC alternatingCubic_mem) (1 / 2 : ℂ)
    convert h using 1
    dsimp [cubic, alternatingCubic]
    module
  rw [fixed_three_expansion A hA]
  apply cubicGenerated.sum_mem
  intro i _
  apply cubicGenerated.smul_mem
  fin_cases i
  · simp
  · exact orbit_pair_mem 0
  · exact orbit_pair_mem 1
  · exact orbit_pair_mem 2
  · exact h4
  · exact h5

theorem cubicGenerated_eq_fixedAlgebra : cubicGenerated = fixedAlgebra 3 := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro A (⟨σ, rfl⟩ | hC)
    · exact fixed_physicalPermutation σ
    · obtain rfl := Set.mem_singleton_iff.mp hC
      exact (fixedAlgebra 3).add_mem (fixed_orbitMatrix 4) (fixed_orbitMatrix 5)
  · exact fun A hA => fixed_three_mem_cubicGenerated A hA

end
end AdditiveDichotomyRebuild.NativeTetrahedral
