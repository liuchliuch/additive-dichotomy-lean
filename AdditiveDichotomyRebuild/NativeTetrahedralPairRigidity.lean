import AdditiveDichotomyRebuild.NativeTetrahedralGeneration
import AdditiveDichotomyRebuild.NativeTetrahedralNet
import AdditiveDichotomyRebuild.NativeFlowPlacementFamilyTransport

/-! The two-wire part of the tetrahedral net normalizer. The swap is
recognized by its square and trace in the two-dimensional local algebra. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower PauliSamplingCoordinates NativeTetrahedral
open MonomialCircuitEstimator TensorFrameReflection TensorMonomialReflection
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeInversePlacement NativeFlowPlacementFamily
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

def wires {k n : ℕ} (p : Placement k n) : Finset (Fin n) := Finset.univ.map p

theorem coe_wires {k n : ℕ} (p : Placement k n) :
    (wires p : Set (Fin n)) = Set.range p := by
  ext i
  simp [wires]

@[simp] theorem wires_card {k n : ℕ} (p : Placement k n) : (wires p).card = k := by
  simp [wires]

private theorem tensorPower_commute_place_iff {k n : ℕ} (p : Placement k n)
    (U : UnaryMatrix) (hU : U ≠ 0) (A : QubitMatrix k) :
    Commute (tensorPower U n) (place p A) ↔ Commute (tensorPower U k) A := by
  classical
  refine ⟨?_, tensorPower_commute_place p U⟩
  intro hh
  have he := hh.eq
  rw [tensorPower_placement_blocks p U, place_placement_blocks p A,
    ← reindex_mul, ← reindex_mul, ← blockMatrix_mul, ← blockMatrix_mul, mul_one, one_mul] at he
  obtain ⟨b,c,hbc⟩ : ∃ b c, U b c ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hU (Matrix.ext hc)
  let e := placementBitsEquiv p
  let vb : OffWire p → Bit := fun _ => b
  let vc : OffWire p → Bit := fun _ => c
  have hB : homogeneousMatrix (OffWire p) U vb vc ≠ 0 := by
    simpa only [homogeneousMatrix, vb, vc, Finset.prod_const, Finset.card_univ] using
      pow_ne_zero (Fintype.card (OffWire p)) hbc
  apply Matrix.ext
  intro y x
  have h := congrArg (fun M : QubitMatrix n => M (e.symm (y,vb)) (e.symm (x,vc))) he
  change _ = _ at h
  simp only [TensorMonomialReflection.reindex, e, Equiv.apply_symm_apply, blockMatrix] at h
  exact mul_right_cancel₀ hB h

theorem fixed_place_iff {k n : ℕ} (p : Placement k n) (A : QubitMatrix k) :
    Fixed (place p A) ↔ Fixed A := by
  have hP (a : Fin 4) : unaryPauli a ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : UnaryMatrix) ≠ 0) (by simpa [h] using (unaryPauli_square a).symm)
  have hR : rotation ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : UnaryMatrix) ≠ 0) (by simpa [h] using rotation_mul_adjoint.symm)
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fixed_place p⟩
  · exact (tensorPower_commute_place_iff p (unaryPauli 1) (hP 1) A).mp h.1
  · exact (tensorPower_commute_place_iff p (unaryPauli 3) (hP 3) A).mp h.2.1
  · exact (tensorPower_commute_place_iff p rotation hR A).mp h.2.2

theorem mem_localFixed_iff_placed {k n : ℕ} (p : Placement k n) (A : QubitMatrix n) :
    A ∈ localFixed (wires p) ↔ ∃ B : QubitMatrix k, Fixed B ∧ place p B = A := by
  rw [mem_localFixed, coe_wires, localSpace_range_placement]
  constructor
  · rintro ⟨⟨B, rfl⟩, hB⟩
    exact ⟨B, (fixed_place_iff p B).mp hB, rfl⟩
  · rintro ⟨B,hB,rfl⟩
    exact ⟨⟨B,rfl⟩, fixed_place p hB⟩

def pairSwapMatrix : QubitMatrix 2 := physicalPermutation (Equiv.swap (0 : Fin 2) 1)

private def gaussSwap : Matrix (Bits 2) (Bits 2) GaussianInt :=
  fun y x => if y = wireAction (Equiv.swap (0 : Fin 2) 1) x then 1 else 0

private theorem gaussSwap_map : gaussianToComplex gaussSwap = pairSwapMatrix := by
  classical
  ext y x
  change GaussianInt.toComplex (if y = _ then 1 else 0) = (if y = _ then 1 else 0)
  split <;> simp_all

private def pairRepresentative : Label 2 := ![1,1]

private def pairOrbit : Finset (Label 2) :=
  {pairRepresentative, labelCycle 2 pairRepresentative,
    labelCycle 2 (labelCycle 2 pairRepresentative)}

private def pairOrbitMatrix : QubitMatrix 2 := ∑ p ∈ pairOrbit, pauli p

private theorem pairOrbitMatrix_add_one : pairOrbitMatrix + 1 = 2 * pairSwapMatrix := by
  have ha : (∑ p ∈ pairOrbit, gaussianTensor p) + 1 = 2 * gaussSwap :=
    gaussianChecked (by decide +kernel)
  simpa only [map_add, map_one, map_mul, map_ofNat, map_sum, gaussianToComplex_tensor,
    pairOrbitMatrix, gaussSwap_map] using congrArg (gaussianToComplex (n := 2)) ha

theorem trace_pairSwapMatrix : Matrix.trace pairSwapMatrix = 2 := by
  have h : Matrix.trace gaussSwap = 2 := by decide +kernel
  rw [← gaussSwap_map]
  change (∑ i, GaussianInt.toComplex (gaussSwap i i)) = 2
  rw [← map_sum]
  change GaussianInt.toComplex (Matrix.trace gaussSwap) = 2
  rw [h, map_ofNat]

private theorem pairSwapMatrix_sq : pairSwapMatrix ^ 2 = 1 := by
  have h : pairSwapMatrix.conjTranspose = pairSwapMatrix := by
    rw [pairSwapMatrix, physicalPermutation_adjoint, Equiv.swap_inv]
  rw [pow_two]
  calc
    _ = pairSwapMatrix * pairSwapMatrix.conjTranspose := by rw [h]
    _ = 1 := (permutationMatrix_isUnitary _).2

private def zeroPairLabel : Label 2 := fun _ => 0

private theorem pair_basis (A : QubitMatrix 2) (hA : Fixed A) :
    ∃ a b : ℂ, A = a • (1 : QubitMatrix 2) + b • pairSwapMatrix := by
  have hclass : ∀ p : Label 2,
      (labelSign 1 p = 1 ∧ labelSign 3 p = 1) ↔ p = zeroPairLabel ∨ p ∈ pairOrbit :=
    by decide +kernel
  have hzero : zeroPairLabel ∉ pairOrbit := by decide
  classical
  let f (p : Label 2) := (physicalBasis 2).repr A p
  have hone : pauli zeroPairLabel = (1 : QubitMatrix 2) := by
    change tensor (fun _ : Fin 2 => unaryPauli 0) = 1
    exact tensor_one 2
  have hc0 (p : Label 2) :
      (physicalBasis 2).repr (1 : QubitMatrix 2) p = if p = zeroPairLabel then 1 else 0 := by
    simpa only [Finset.sum_singleton, Finset.mem_singleton, one_smul, hone] using
      coordinate_sum_pauli {zeroPairLabel} (fun _ => 1) p
  have hcp (p : Label 2) :
      (physicalBasis 2).repr pairOrbitMatrix p = if p ∈ pairOrbit then 1 else 0 := by
    simpa only [pairOrbitMatrix, one_smul] using coordinate_sum_pauli pairOrbit (fun _ => 1) p
  have hconst (p : Label 2) (hp : p ∈ pairOrbit) : f pairRepresentative = f p := by
    simp only [pairOrbit, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rfl
    · exact rotation_coordinate hA.2.2 _
    · exact (rotation_coordinate hA.2.2 _).trans (rotation_coordinate hA.2.2 _)
  have he : A = f zeroPairLabel • (1 : QubitMatrix 2) + f pairRepresentative • pairOrbitMatrix := by
    apply (physicalBasis 2).repr.injective
    ext p
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, hc0, hcp, smul_eq_mul]
    by_cases hp : p = zeroPairLabel
    · subst p
      simp [hzero, f]
    by_cases hpp : p ∈ pairOrbit
    · simp only [hp, hpp, ite_false, ite_true, mul_zero, mul_one, zero_add]
      exact (hconst p hpp).symm
    have hz := coordinate_zero_of_bad_sign hA p (fun h => (hclass p).mp h |>.elim hp hpp)
    simp only [hp, hpp, ite_false, mul_zero, add_zero, hz]
  refine ⟨f zeroPairLabel - f pairRepresentative, 2 * f pairRepresentative, ?_⟩
  have hsum : pairOrbitMatrix = (2 : ℂ) • pairSwapMatrix - 1 := by
    rw [eq_sub_iff_add_eq]
    simpa only [Algebra.smul_def, map_ofNat] using pairOrbitMatrix_add_one
  rw [he, hsum]
  module

private def pairVacancy : Bits 2 := ![0,1]
private def pairFill : Bits 2 := ![1,0]

private theorem diagonal_test : pairSwapMatrix pairVacancy pairVacancy = 0 := by
  have h : pairVacancy ≠ wireAction (Equiv.swap (0 : Fin 2) 1) pairVacancy := by decide
  simp [pairSwapMatrix, physicalPermutation, permutationMatrix, h]

private theorem offdiagonal_test : pairSwapMatrix pairFill pairVacancy = 1 := by
  have h : pairFill = wireAction (Equiv.swap (0 : Fin 2) 1) pairVacancy := by decide
  simp [pairSwapMatrix, physicalPermutation, permutationMatrix, h]

/-- Trace distinguishes the two eigenspaces of the actual two-wire swap. -/
theorem pair_trace_rigidity (A : QubitMatrix 2) (hA : Fixed A) (hSq : A ^ 2 = 1)
    (hTr : Matrix.trace A = 2) : A = pairSwapMatrix := by
  obtain ⟨a,b,rfl⟩ := pair_basis A hA
  have hPoly : (a ^ 2 + b ^ 2) • (1 : QubitMatrix 2) + (2*a*b) • pairSwapMatrix = 1 := by
    rw [pow_two, add_mul, mul_add, mul_add] at hSq
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      ← pow_two pairSwapMatrix, pairSwapMatrix_sq, smul_smul] at hSq
    convert hSq using 1
    module
  have h0 : a ^ 2 + b ^ 2 = 1 := by
    have ht := congrArg (fun M : QubitMatrix 2 => M pairVacancy pairVacancy) hPoly
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, diagonal_test,
      smul_eq_mul, mul_one, mul_zero, add_zero] using ht
  have hd : 2*a*b = 0 := by
    have hn : pairFill ≠ pairVacancy := by decide
    have ht := congrArg (fun M : QubitMatrix 2 => M pairFill pairVacancy) hPoly
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hn, offdiagonal_test,
      smul_eq_mul, mul_one, mul_zero, zero_add] using ht
  have ht : 4*a + 2*b = 2 := by
    have hc : Fintype.card (Bits 2) = 4 := by decide
    simp only [Matrix.trace_add, Matrix.trace_smul, trace_pairSwapMatrix, Matrix.trace_one,
      hc, Nat.cast_ofNat, smul_eq_mul] at hTr
    simpa [mul_comm] using hTr
  have hab : a*b = 0 :=
    (mul_eq_zero.mp (by simpa only [mul_assoc] using hd : (2 : ℂ) * (a*b) = 0)).resolve_left
      (by norm_num)
  rcases mul_eq_zero.mp hab with ha | hb
  · have h1 : b = 1 := by linear_combination (1/2:ℂ) * ht - 2 * ha
    simp [ha, h1]
  · have h1 : a = (1/2 : ℂ) := by linear_combination (1/4:ℂ) * ht - (1/2:ℂ) * hb
    rw [h1,hb] at h0
    norm_num at h0

def conjugateUnit {n : ℕ} (C : (QubitMatrix n)ˣ) (A : QubitMatrix n) : QubitMatrix n :=
  (C : QubitMatrix n) * A * (↑C⁻¹ : QubitMatrix n)

theorem conjugateUnit_mul {n : ℕ} (C : (QubitMatrix n)ˣ) (A B : QubitMatrix n) :
    conjugateUnit C (A * B) = conjugateUnit C A * conjugateUnit C B := by
  unfold conjugateUnit
  have he : (↑C⁻¹ : QubitMatrix n) * (C : QubitMatrix n) = 1 := C.inv_mul
  calc
    _ = (C : QubitMatrix n) * A * ((↑C⁻¹ : QubitMatrix n) * (C : QubitMatrix n)) *
          B * (↑C⁻¹ : QubitMatrix n) := by rw [he, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

@[simp] theorem conjugateUnit_one {n : ℕ} (C : (QubitMatrix n)ˣ) :
    conjugateUnit C 1 = 1 := by
  rw [conjugateUnit, mul_one]
  exact C.mul_inv

theorem conjugateUnit_trace {n : ℕ} (C : (QubitMatrix n)ˣ) (A : QubitMatrix n) :
    Matrix.trace (conjugateUnit C A) = Matrix.trace A := by
  unfold conjugateUnit
  rw [Matrix.trace_mul_comm, ← mul_assoc]
  have he : (↑C⁻¹ : QubitMatrix n) * (C : QubitMatrix n) = 1 := C.inv_mul
  rw [he, one_mul]

theorem conjugateUnit_eq_iff {n : ℕ} (C : (QubitMatrix n)ˣ) (A : QubitMatrix n) :
    conjugateUnit C A = A ↔ Commute (C : QubitMatrix n) A := by
  have he : (↑C⁻¹ : QubitMatrix n) * (C : QubitMatrix n) = 1 := C.inv_mul
  have hC : (C : QubitMatrix n) * (↑C⁻¹ : QubitMatrix n) = 1 := C.mul_inv
  constructor
  · intro h
    have hv := congrArg (fun M : QubitMatrix n => M * (C : QubitMatrix n)) h
    change (C : QubitMatrix n) * A = A * (C : QubitMatrix n)
    simpa only [conjugateUnit, mul_assoc, he, mul_one] using hv
  · intro h
    rw [conjugateUnit, h.eq, mul_assoc, hC, mul_one]

theorem normalizes_pair_fixes_placed_swap {n : ℕ} (p : Placement 2 n)
    (C : (QubitMatrix n)ˣ) (hC : Normalizes C (localFixed (wires p))) :
    Commute (C : QubitMatrix n) (place p pairSwapMatrix) := by
  have hS : place p pairSwapMatrix ∈ localFixed (wires p) :=
    (mem_localFixed_iff_placed p _).mpr ⟨_, fixed_physicalPermutation _, rfl⟩
  have hM : conjugateUnit C (place p pairSwapMatrix) ∈ localFixed (wires p) :=
    (hC _).mp hS
  obtain ⟨A, hA, hEq⟩ := (mem_localFixed_iff_placed p _).mp hM
  have hSq : A^2 = 1 := by
    apply place_injective p
    rw [place_pow, pow_two, hEq, ← conjugateUnit_mul, ← place_mul, ← pow_two,
      pairSwapMatrix_sq, place_one, conjugateUnit_one]
  have hTr : Matrix.trace A = 2 := by
    have ht := congrArg Matrix.trace hEq
    rw [conjugateUnit_trace, trace_place, trace_place, trace_pairSwapMatrix] at ht
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) ht
  exact (conjugateUnit_eq_iff C _).mp
    (hEq.symm.trans (congrArg (place p) (pair_trace_rigidity A hA hSq hTr)))

private def pairPlacement {n : ℕ} (i j : Fin n) (h : i ≠ j) : Placement 2 n where
  toFun := ![i,j]
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

private theorem pairPlacement_swap {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    place (pairPlacement i j h) pairSwapMatrix = physicalPermutation (Equiv.swap i j) := by
  classical
  let p := pairPlacement i j h
  rw [pairSwapMatrix, place_physicalPermutation]
  congr 1
  apply Equiv.ext
  intro w
  by_cases hi : w = i
  · subst w
    change ((Equiv.swap (0 : Fin 2) 1).viaFintypeEmbedding p) (p 0) = _
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.swap_apply_left, Equiv.swap_apply_left]
    rfl
  by_cases hj : w = j
  · subst w
    change ((Equiv.swap (0 : Fin 2) 1).viaFintypeEmbedding p) (p 1) = _
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.swap_apply_right, Equiv.swap_apply_right]
    rfl
  have hw : w ∉ Set.range p := by
    rintro ⟨a,rfl⟩
    fin_cases a
    · exact hi rfl
    · exact hj rfl
  rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hw,
    Equiv.swap_apply_of_ne_of_ne hi hj]

theorem permutation_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    physicalPermutation (σ*τ) = physicalPermutation σ * physicalPermutation τ :=
  congrArg (fun u : AmbientGroup n => (u : QubitMatrix n)) (map_mul (physicalPermutationHom n) σ τ)

theorem permutation_one (n : ℕ) : physicalPermutation (1 : Equiv.Perm (Fin n)) = 1 :=
  congrArg (fun u : AmbientGroup n => (u : QubitMatrix n)) (map_one (physicalPermutationHom n))

theorem net_normalizer_commutes_permutation {n k : ℕ} (hk : k < n) (hpair : 2 ≤ k)
    (C : (QubitMatrix n)ˣ)
    (hblocks : ∀ J : Finset (Fin n), J.card = k → Normalizes C (localFixed J)) :
    ∀ σ : Equiv.Perm (Fin n), Commute (C : QubitMatrix n) (physicalPermutation σ) := by
  classical
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
      rw [permutation_one]
      exact Commute.one_right _
  | swap_mul σ i j hij ih =>
      rw [permutation_mul]
      refine Commute.mul_right ?_ ih
      rw [← pairPlacement_swap i j hij]
      apply normalizes_pair_fixes_placed_swap
      apply normalizes_localFixed C hk hblocks
      rwa [wires_card]

end
end AdditiveDichotomyRebuild.NativeTetrahedral
