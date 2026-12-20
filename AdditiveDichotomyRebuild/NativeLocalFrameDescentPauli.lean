import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLibrary

/-! Concrete site-generator tests, support and wire transport used in the
descent of a product frame modulo exact symmetries. -/
namespace AdditiveDichotomyRebuild.NativeLocalFrameDescent

open GateSemantics ProjectiveTower PauliNormalForm PauliSamplingCoordinates
open TensorFrameReflection NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeFiniteTowerCliffordAssemblyNormalizer (siteOperator_pauliX)
open GlobalCommonDiagonal LocalAdjointProductRigidity PortTensorFactorization
open OneSitePauliAlgebra (pauliX pauliZ)
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def axis (z : Bool) : UnaryMatrix := if z then pauliZ else pauliX

def sitePauli {n : ℕ} (z : Bool) (i : Fin n) : AmbientGroup n :=
  if z then zPauliUnit i else xPauliUnit i

@[simp] theorem sitePauli_val {n : ℕ} (z : Bool) (i : Fin n) :
    (sitePauli z i).val = siteOperator i (axis z) := by
  cases z <;> simp [sitePauli, axis, xPauliUnit, zPauliUnit, siteOperator_pauliX, siteOperator_pauliZ]

theorem sitePauli_mem {n : ℕ} (z : Bool) (i : Fin n) :
    sitePauli z i ∈ pauliSubgroup n := by
  cases z
  · exact xPauliUnit_mem i
  · exact zPauliUnit_mem i

theorem pauliSubgroup_finite (n : ℕ) : Finite (pauliSubgroup n) := by
  classical
  let roots : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
  have hroot (i : Fin 4) : roots i ^ 4 = 1 := by
    have hI : Complex.I ^ 4 = 1 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, Complex.I_sq]; norm_num
    have hnI : (-Complex.I) ^ 4 = 1 := by
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, neg_sq, Complex.I_sq]
      norm_num
    fin_cases i <;> norm_num [roots, hI, hnI]
  let decode : Fin 4 × Bits n × Bits n → pauliSubgroup n :=
    fun q => ⟨normalUnit (roots q.1) (hroot q.1) q.2.1 q.2.2,
      normalUnit_mem (roots q.1) (hroot q.1) q.2.1 q.2.2⟩
  apply Finite.of_surjective decode
  intro P
  obtain ⟨c,a,b,hc,hP⟩ := (mem_pauliSubgroup_iff _).mp P.property
  have hex : ∃ i, roots i = c := by
    rcases fourthRoot_cases hc with h | h | h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
  obtain ⟨i,hi⟩ := hex
  refine ⟨(i,a,b), Subtype.ext (Units.ext ?_)⟩
  change normalMatrix (roots i) a b = P.val.val
  rw [hi,hP]

/-- The actual Pauli matrix group is finite, so forward conjugation of its
original unary generators suffices for the full normalizer. -/
theorem normalizer_of_sites {n : ℕ} (U : AmbientGroup n)
    (h : ∀ i z, U * sitePauli z i * U⁻¹ ∈ pauliSubgroup n) :
    U ∈ Subgroup.normalizer (pauliSubgroup n : Set (AmbientGroup n)) := by
  let P := pauliSubgroup n
  let F := (MulAut.conj U).toMonoidHom
  have hle : P ≤ P.comap F := by
    apply (Subgroup.closure_le _).mpr
    intro Q hQ
    rcases hQ with hphase | ⟨i,hx⟩ | ⟨i,hz⟩
    · have e : Q = phasePauliUnit n := Units.ext hphase
      have hc : U * phasePauliUnit n * U⁻¹ = phasePauliUnit n := by
        apply Units.ext
        change U.val * (Complex.I • 1) * (U⁻¹).val = Complex.I • 1
        rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, ← Units.val_mul, mul_inv_cancel]
        rfl
      change U * Q * U⁻¹ ∈ P
      rw [e,hc]
      exact phasePauliUnit_mem n
    · have e : Q = xPauliUnit i := Units.ext hx
      change U * Q * U⁻¹ ∈ P
      rw [e]
      exact h i false
    · have e : Q = zPauliUnit i := Units.ext hz
      change U * Q * U⁻¹ ∈ P
      rw [e]
      exact h i true
  let _ : Finite P := pauliSubgroup_finite n
  let f : P → P := fun Q => ⟨F Q, hle Q.property⟩
  have hfinj : Function.Injective f := by
    intro X Y hXY
    exact Subtype.ext ((MulAut.conj U).injective (congrArg Subtype.val hXY))
  apply Subgroup.mem_normalizer_iff.mpr
  intro Q
  change Q ∈ P ↔ F Q ∈ P
  constructor
  · exact fun hQ => hle hQ
  · intro hQ
    obtain ⟨X,hX⟩ := Finite.surjective_of_injective hfinj ⟨F Q,hQ⟩
    have he : F X = F Q := congrArg Subtype.val hX
    exact ((MulAut.conj U).injective he) ▸ X.property

theorem sitePauli_permutation {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Bool) (i : Fin n) :
    physicalPermutationHom n σ * sitePauli z i * (physicalPermutationHom n σ)⁻¹ =
      sitePauli z (σ i) := by
  apply Units.ext
  change physicalPermutation σ * (sitePauli z i).val *
      (physicalPermutation σ).conjTranspose = (sitePauli z (σ i)).val
  rw [sitePauli_val, sitePauli_val, siteOperator_eq_place, siteOperator_eq_place,
    place_relabelPlacement]
  have he : relabelPlacement σ (singlePort i) = singlePort (σ i) := by
    ext j
    rfl
  rw [he]

theorem physicalPermutation_clifford {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsCliffordUnitary (physicalPermutation σ) := by
  refine ⟨permutationMatrix_isUnitary (wireAction σ), ?_⟩
  change physicalPermutationHom n σ ∈ Subgroup.normalizer (pauliSubgroup n : Set (AmbientGroup n))
  apply normalizer_of_sites
  intro i z
  rw [sitePauli_permutation]
  exact sitePauli_mem z (σ i)

theorem local_operator_commutes_site {n : ℕ} {S : Set (Fin n)} {U : QubitMatrix n}
    (hU : U ∈ localSpace S) (i : Fin n) (hi : i ∉ S) (A : UnaryMatrix) :
    U * siteOperator i A = siteOperator i A * U := by
  classical
  induction hU using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨q,hq,rfl⟩ := hM
    rw [physicalBasis_apply]
    change tensor (fun j => unaryPauli (q j)) * tensor (siteFactors i A) =
      tensor (siteFactors i A) * tensor (fun j => unaryPauli (q j))
    rw [← tensor_mul, ← tensor_mul]
    congr 1
    funext j
    by_cases he : j = i
    · subst j
      have hz := hq i hi
      simp [siteFactors, hz, unaryPauli]
    · simp [siteFactors, he]
  | zero => simp
  | add A B _ _ hA hB => simp [add_mul, mul_add, hA, hB]
  | smul c A _ hA => rw [Matrix.smul_mul, Matrix.mul_smul, hA]

theorem place_commutes_site {n r : ℕ} (p : Placement r n) (U : QubitMatrix r)
    (i : Fin n) (hi : i ∉ Set.range p) (A : UnaryMatrix) :
    place p U * siteOperator i A = siteOperator i A * place p U := by
  apply local_operator_commutes_site _ i hi
  rw [localSpace_range_placement]
  exact ⟨U,rfl⟩

theorem tensor_unitary {n : ℕ} (v : Fin n → UnaryMatrix) (hv : ∀ i, IsUnitary (v i)) :
    IsUnitary (tensor v) := tensorFactors_isUnitary v hv

theorem tensor_conj_site {n : ℕ} (v : Fin n → UnaryMatrix) (hv : ∀ i, IsUnitary (v i))
    (i : Fin n) (A : UnaryMatrix) :
    tensor v * siteOperator i A * (tensor v).conjTranspose =
      siteOperator i (v i * A * (v i).conjTranspose) := by
  classical
  change tensor v * tensor (siteFactors i A) * (tensor v).conjTranspose =
    tensor (siteFactors i (v i * A * (v i).conjTranspose))
  rw [tensor_conjTranspose, ← tensor_mul, ← tensor_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [siteFactors]
  · simp [siteFactors, h, (hv j).2]

theorem tensor_placed_commutes_site {n r : ℕ} (v : Fin n → UnaryMatrix)
    (hv : ∀ i, IsUnitary (v i)) (p : Placement r n) (U : QubitMatrix r)
    (i : Fin n) (hi : i ∉ Set.range p) (A : UnaryMatrix) :
    (tensor v * place p U * (tensor v).conjTranspose) * siteOperator i A =
      siteOperator i A * (tensor v * place p U * (tensor v).conjTranspose) := by
  have hV := tensor_unitary v hv
  let V := tensor v
  let P := siteOperator i A
  let Q := V.conjTranspose * P * V
  have he : Q = siteOperator i ((v i).conjTranspose * A * v i) := by
    have h := tensor_conj_site (fun j => (v j).conjTranspose)
      (fun j => conjTranspose_isUnitary (hv j)) i A
    rw [← tensor_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
    simpa only [Matrix.conjTranspose_conjTranspose] using h
  have hP : P = V * Q * V.conjTranspose := by
    calc
      _ = (V * V.conjTranspose) * P * (V * V.conjTranspose) := by rw [hV.2, one_mul, mul_one]
      _ = _ := by simp [Q, mul_assoc]
  have hcomm : place p U * Q = Q * place p U := by rw [he, place_commutes_site p U i hi]
  change (V * place p U * V.conjTranspose) * P = P * (V * place p U * V.conjTranspose)
  rw [hP]
  calc
    _ = V * place p U * (V.conjTranspose * V) * Q * V.conjTranspose := by simp only [mul_assoc]
    _ = V * (place p U * Q) * V.conjTranspose := by rw [hV.1]; simp only [mul_assoc, mul_one]
    _ = V * (Q * place p U) * V.conjTranspose := by rw [hcomm]
    _ = V * Q * (V.conjTranspose * V) * place p U * V.conjTranspose := by
      rw [hV.1]; simp only [mul_assoc, mul_one]
    _ = _ := by simp only [mul_assoc]

end
end AdditiveDichotomyRebuild.NativeLocalFrameDescent
