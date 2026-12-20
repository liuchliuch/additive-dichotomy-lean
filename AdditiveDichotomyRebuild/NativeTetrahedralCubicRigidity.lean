import AdditiveDichotomyRebuild.NativeTetrahedralPairRigidity

/-! The three-wire sign of a tetrahedral net normalizer. Trace and the
square on the symmetric support recognize the two possible orientations. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower PauliSamplingCoordinates NativeTetrahedral
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeInversePlacement NativeFlowPlacementFamily NativeCleanBlockPlacement
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def permuteLabel {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Label n) where
  toFun p i := p (σ.symm i)
  invFun p i := p (σ i)
  left_inv p := by funext i; simp
  right_inv p := by funext i; simp

theorem pauli_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Label n) :
    physicalPermutation σ * pauli p * (physicalPermutation σ).conjTranspose =
      pauli (permuteLabel σ p) := by
  ext y x
  rw [physicalPermutation, permutationMatrix_conjTranspose, permutationMatrix_conjugate_apply]
  change (∏ i, unaryPauli (p i) (y (σ i)) (x (σ i))) =
    ∏ i, unaryPauli (p (σ.symm i)) (y i) (x i)
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.prod_comp σ (fun i => unaryPauli (p (σ.symm i)) (y i) (x i)))

private theorem coordinate_wirePerm {n : ℕ} {A : QubitMatrix n}
    (σ : Equiv.Perm (Fin n)) (hA : Commute (physicalPermutation σ) A) (p : Label n) :
    (physicalBasis n).repr A p = (physicalBasis n).repr A (permuteLabel σ p) := by
  let P := physicalPermutation σ
  let f (q : Label n) := (physicalBasis n).repr A q
  have he : P * A * P.conjTranspose = A := by
    have hp : physicalPermutation σ * P.conjTranspose = 1 :=
      (permutationMatrix_isUnitary (wireAction σ)).2
    rw [hA.eq, mul_assoc, hp, mul_one]
  have hExp : (∑ q, f q • pauli q) = A := by
    simpa only [f, physicalBasis_apply] using (physicalBasis n).sum_repr A
  have hs : (∑ q, f q • pauli (permuteLabel σ q)) = A := by
    calc
      _ = P * (∑ q, f q • pauli q) * P.conjTranspose := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro q _
        rw [mul_smul_comm, smul_mul_assoc, pauli_relabel]
      _ = A := by rw [hExp, he]
  have hr : (∑ q, f q • pauli (permuteLabel σ q)) =
      ∑ q, f ((permuteLabel σ).symm q) • pauli q :=
    Fintype.sum_equiv (permuteLabel σ) _ _ (fun q => by simp)
  rw [hr] at hs
  have hc := congrArg (fun M => (physicalBasis n).repr M (permuteLabel σ p)) hs
  simpa only [coordinate_sum_pauli, Finset.mem_univ, ite_true, Equiv.symm_apply_apply, f] using hc

private theorem central_three_expansion (A : QubitMatrix 3) (hA : Fixed A)
    (hPerm : ∀ σ : Equiv.Perm (Fin 3), Commute (physicalPermutation σ) A) :
    ∃ a b c : ℂ, A = a • (1 : QubitMatrix 3) +
      b • (orbitMatrix 1 + orbitMatrix 2 + orbitMatrix 3) + c • cubic := by
  let f (i : Fin 6) := (physicalBasis 3).repr A (representative i)
  have h12 : f 1 = f 2 := by
    have h : permuteLabel (Equiv.swap (0 : Fin 3) 1) (representative 1) = representative 2 := by decide
    simpa only [f, h] using coordinate_wirePerm _ (hPerm (Equiv.swap 0 1)) (representative 1)
  have h23 : f 2 = f 3 := by
    have h : permuteLabel (Equiv.swap (1 : Fin 3) 2) (representative 2) = representative 3 := by decide
    simpa only [f, h] using coordinate_wirePerm _ (hPerm (Equiv.swap 1 2)) (representative 2)
  have h45 : f 4 = f 5 := by
    have h : permuteLabel (Equiv.swap (1 : Fin 3) 2) (representative 4) = representative 5 := by decide
    simpa only [f, h] using coordinate_wirePerm _ (hPerm (Equiv.swap 1 2)) (representative 4)
  refine ⟨f 0, f 1, f 4, ?_⟩
  have he : A = ∑ i, f i • orbitMatrix i := fixed_three_expansion A hA
  rw [he]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, orbit_identity]
  change f 0 • (1 : QubitMatrix 3) + (f 1 • orbitMatrix 1 + (f 2 • orbitMatrix 2 +
      (f 3 • orbitMatrix 3 + (f 4 • orbitMatrix 4 + f 5 • orbitMatrix 5)))) = _
  rw [← h23, ← h12, ← h45]
  unfold cubic
  module

private abbrev G3 := Matrix (Bits 3) (Bits 3) GaussianInt

private def gaussPerm (σ : Equiv.Perm (Fin 3)) : G3 :=
  fun y x => if y = wireAction σ x then 1 else 0

private def gaussCubic : G3 :=
  (∑ p ∈ labelOrbit (representative 4), gaussianTensor p) +
    ∑ p ∈ labelOrbit (representative 5), gaussianTensor p

private theorem gaussPerm_map (σ : Equiv.Perm (Fin 3)) :
    gaussianToComplex (gaussPerm σ) = physicalPermutation σ := by
  classical
  ext y x
  change GaussianInt.toComplex (if y = wireAction σ x then 1 else 0) =
    (if y = wireAction σ x then 1 else 0)
  split <;> simp_all

private theorem gaussCubic_map : gaussianToComplex gaussCubic = cubic := by
  simp only [gaussCubic, cubic, orbitMatrix, map_add, map_sum, gaussianToComplex_tensor]

private theorem trace_symmetricProjection : Matrix.trace symmetricProjection = 4 := by
  have h : Matrix.trace (∑ σ : Equiv.Perm (Fin 3), gaussPerm σ) = 24 := by decide +kernel
  have hm : gaussianToComplex (∑ σ : Equiv.Perm (Fin 3), gaussPerm σ) =
      ∑ σ : Equiv.Perm (Fin 3), physicalPermutation σ := by simp [gaussPerm_map]
  have ht : Matrix.trace (∑ σ : Equiv.Perm (Fin 3), physicalPermutation σ) = 24 := by
    rw [← hm]
    change (∑ j, GaussianInt.toComplex ((∑ σ : Equiv.Perm (Fin 3), gaussPerm σ) j j)) = 24
    rw [← map_sum]
    change GaussianInt.toComplex (Matrix.trace (∑ σ : Equiv.Perm (Fin 3), gaussPerm σ)) = 24
    rw [h, map_ofNat]
  rw [symmetricProjection, Matrix.trace_smul, ht]
  norm_num

private theorem symmetric_cubic_mul : symmetricProjection * cubic = cubic := by
  have h : (∑ σ : Equiv.Perm (Fin 3), gaussPerm σ) * gaussCubic = (6 : GaussianInt) • gaussCubic :=
    gaussianChecked (by decide +kernel)
  have hc : (∑ σ : Equiv.Perm (Fin 3), physicalPermutation σ) * cubic =
      (6 : ℂ) • cubic := by
    simpa only [map_mul, map_sum, map_ofNat, gaussPerm_map, gaussCubic_map,
      gaussianToComplex_smul] using congrArg (gaussianToComplex (n := 3)) h
  rw [symmetricProjection, Matrix.smul_mul, hc, smul_smul]
  norm_num

private theorem perm_mul_symmetric (σ : Equiv.Perm (Fin 3)) :
    physicalPermutation σ * symmetricProjection = symmetricProjection := by
  rw [symmetricProjection, Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  simp_rw [← permutation_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)

private theorem symmetric_mul_perm (σ : Equiv.Perm (Fin 3)) :
    symmetricProjection * physicalPermutation σ = symmetricProjection := by
  rw [symmetricProjection, Matrix.smul_mul, Matrix.sum_mul]
  congr 1
  simp_rw [← permutation_mul]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun _ => rfl)

private theorem symmetric_mul_orbitPairs :
    symmetricProjection * (orbitMatrix 1 + orbitMatrix 2 + orbitMatrix 3) =
      (3 : ℂ) • symmetricProjection := by
  have h (i : Fin 3) : symmetricProjection * orbitMatrix (Fin.castLE (by decide : 4 ≤ 6) i.succ) =
      symmetricProjection := by
    have htwo : (2 : QubitMatrix 3) * physicalPermutation (pairSwap i) =
        (2 : ℂ) • physicalPermutation (pairSwap i) := by
      simp only [Algebra.smul_def, map_ofNat]
    have hf : symmetricProjection * (orbitMatrix (Fin.castLE (by decide : 4 ≤ 6) i.succ) + 1) =
        (2 : ℂ) • symmetricProjection := by
      rw [orbit_pair i, htwo, Matrix.mul_smul, symmetric_mul_perm]
    rw [Matrix.mul_add, mul_one, two_smul] at hf
    exact add_right_cancel hf
  have h0 : symmetricProjection * orbitMatrix 1 = symmetricProjection := h 0
  have h1 : symmetricProjection * orbitMatrix 2 = symmetricProjection := h 1
  have h2 : symmetricProjection * orbitMatrix 3 = symmetricProjection := h 2
  rw [Matrix.mul_add, Matrix.mul_add, h0, h1, h2]
  module

theorem cubic_commutes_permutation (σ : Equiv.Perm (Fin 3)) :
    Commute (physicalPermutation σ) cubic := by
  have hLeft (τ : Equiv.Perm (Fin 3)) : physicalPermutation τ * cubic = cubic := by
    calc
      _ = physicalPermutation τ * (symmetricProjection * cubic) := by rw [symmetric_cubic_mul]
      _ = _ := by rw [← mul_assoc, perm_mul_symmetric, symmetric_cubic_mul]
  have hRight : cubic * physicalPermutation σ = cubic := by
    simpa only [Matrix.conjTranspose_mul, cubic_adjoint, physicalPermutation_adjoint, inv_inv] using
      congrArg Matrix.conjTranspose (hLeft σ⁻¹)
  exact (hLeft σ).trans hRight.symm

/-- The square and trace on the symmetric support determine the two
possible cubic orientations. -/
theorem cubic_sign_rigidity (A : QubitMatrix 3) (hA : Fixed A)
    (hPerm : ∀ σ : Equiv.Perm (Fin 3), Commute (physicalPermutation σ) A)
    (hS : symmetricProjection * A = A) (hTr : Matrix.trace A = 0)
    (hSq : A ^ 2 = (12 : ℂ) • symmetricProjection) :
    A = cubic ∨ A = -cubic := by
  obtain ⟨a,b,c,he⟩ := central_three_expansion A hA hPerm
  have hf : A = (a+3*b) • symmetricProjection + c • cubic := by
    calc
      A = symmetricProjection * A := hS.symm
      _ = _ := by
        rw [he, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_smul, mul_one, symmetric_mul_orbitPairs, symmetric_cubic_mul]
        module
  have ha : a + 3*b = 0 := by
    rw [hf] at hTr
    simp only [Matrix.trace_add, Matrix.trace_smul, trace_symmetricProjection,
      cubic_trace_zero, smul_eq_mul, mul_zero, add_zero] at hTr
    exact (mul_eq_zero.mp hTr).resolve_right (by norm_num)
  have hw : A = c • cubic := by simp [hf, ha]
  have hc : c ^ 2 = 1 := by
    have hp : (c • cubic)^2 = c^2 • cubic^2 := by
      simp only [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hw, hp, cubic_square_sym, smul_smul] at hSq
    have ht := congrArg Matrix.trace hSq
    simp only [Matrix.trace_smul, trace_symmetricProjection, smul_eq_mul] at ht
    linear_combination (1/48 : ℂ) * ht
  have hz : (c-1)*(c+1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp hz with hh | hh
  · left
    rw [hw, sub_eq_zero.mp hh, one_smul]
  · right
    have hneg : c = -1 := by linear_combination hh
    rw [hw, hneg, neg_one_smul]

theorem conjugateUnit_smul {n : ℕ} (C : (QubitMatrix n)ˣ) (z : ℂ) (A : QubitMatrix n) :
    conjugateUnit C (z • A) = z • conjugateUnit C A := by
  rw [conjugateUnit, conjugateUnit, Matrix.mul_smul, Matrix.smul_mul]

theorem place_neg_eq {k n : ℕ} (p : Placement k n) (A : QubitMatrix k) :
    place p (-A) = -place p A := map_neg (placementStarAlgHom p).toAlgHom A

private theorem conjugateUnit_sum {n : ℕ} {α : Type*} [Fintype α]
    (C : (QubitMatrix n)ˣ) (f : α → QubitMatrix n) :
    conjugateUnit C (∑ x, f x) = ∑ x, conjugateUnit C (f x) := by
  simp only [conjugateUnit, Matrix.mul_sum, Matrix.sum_mul]

private theorem conjugate_placed_symmetric {n : ℕ} (p : Placement 3 n)
    (C : (QubitMatrix n)ˣ) (hPerm : ∀ σ : Equiv.Perm (Fin n),
      Commute (C : QubitMatrix n) (physicalPermutation σ)) :
    conjugateUnit C (place p symmetricProjection) = place p symmetricProjection := by
  change conjugateUnit C (placementLinear p symmetricProjection) =
    placementLinear p symmetricProjection
  rw [symmetricProjection, map_smul, map_sum, conjugateUnit_smul, conjugateUnit_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  change conjugateUnit C (place p (physicalPermutation σ)) = place p (physicalPermutation σ)
  rw [place_physicalPermutation]
  exact (conjugateUnit_eq_iff C _).mpr (hPerm _)

theorem normalizes_triple_cubic_sign {n : ℕ} (p : Placement 3 n)
    (C : (QubitMatrix n)ˣ) (hC : Normalizes C (localFixed (wires p)))
    (hPerm : ∀ σ : Equiv.Perm (Fin n), Commute (C : QubitMatrix n) (physicalPermutation σ)) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ conjugateUnit C (place p cubic) = ε • place p cubic := by
  have hF : place p cubic ∈ localFixed (wires p) :=
    (mem_localFixed_iff_placed p _).mpr ⟨cubic,fixed_cubic,rfl⟩
  obtain ⟨A,hA,hEq⟩ := (mem_localFixed_iff_placed p _).mp ((hC _).mp hF)
  change place p A = conjugateUnit C (place p cubic) at hEq
  have hCS : conjugateUnit C (place p symmetricProjection) = place p symmetricProjection :=
    conjugate_placed_symmetric p C hPerm
  have hPerm' (σ : Equiv.Perm (Fin 3)) : Commute (physicalPermutation σ) A := by
    have he : conjugateUnit C (place p (physicalPermutation σ)) = place p (physicalPermutation σ) := by
      rw [place_physicalPermutation]
      exact (conjugateUnit_eq_iff C _).mpr (hPerm _)
    change physicalPermutation σ * A = A * physicalPermutation σ
    apply place_injective p
    rw [place_mul, place_mul, hEq, ← he, ← conjugateUnit_mul, ← conjugateUnit_mul,
      ← place_mul, ← place_mul, (cubic_commutes_permutation σ).eq]
  have hSupport : symmetricProjection * A = A := by
    apply place_injective p
    calc
      _ = place p symmetricProjection * conjugateUnit C (place p cubic) := by rw [place_mul,hEq]
      _ = conjugateUnit C (place p (symmetricProjection * cubic)) := by
        rw [place_mul, conjugateUnit_mul, hCS]
      _ = _ := by rw [symmetric_cubic_mul, hEq]
  have hTr : Matrix.trace A = 0 := by
    have ht := congrArg Matrix.trace hEq
    rw [trace_place, conjugateUnit_trace, trace_place, cubic_trace_zero, mul_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ (by norm_num))
  have hSq : A^2 = (12 : ℂ) • symmetricProjection := by
    apply place_injective p
    calc
      _ = conjugateUnit C (place p (cubic^2)) := by
        simp only [pow_two, place_mul, hEq, conjugateUnit_mul]
      _ = _ := by rw [cubic_square_sym, place_smul, conjugateUnit_smul, hCS]
  rcases cubic_sign_rigidity A hA hPerm' hSupport hTr hSq with h | h
  · exact ⟨1, Or.inl rfl, by rw [← hEq, h, one_smul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [← hEq, h, neg_one_smul, place_neg_eq]⟩

/-- The orientation is the same on every ordered physical triple. -/
theorem net_normalizer_uniform_cubic_sign {n k : ℕ} (hk : k < n) (hthree : 3 ≤ k)
    (p : Placement 3 n) (C : (QubitMatrix n)ˣ)
    (hblocks : ∀ J : Finset (Fin n), J.card = k → Normalizes C (localFixed J)) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ q : Placement 3 n,
      conjugateUnit C (place q cubic) = ε • place q cubic := by
  have hPerm := net_normalizer_commutes_permutation hk (by omega) C hblocks
  obtain ⟨ε,hε,hF⟩ := normalizes_triple_cubic_sign p C
    (normalizes_localFixed C hk hblocks (wires p) (by simpa using hthree)) hPerm
  refine ⟨ε,hε,?_⟩
  intro q
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair p q p.injective q.injective
  have he : relabelPlacement σ p = q := Function.Embedding.ext hσ
  have hc : conjugateUnit C (physicalPermutation σ) = physicalPermutation σ :=
    (conjugateUnit_eq_iff C _).mpr (hPerm σ)
  have hcAdj : conjugateUnit C (physicalPermutation σ).conjTranspose =
      (physicalPermutation σ).conjTranspose := by
    rw [physicalPermutation_adjoint]
    exact (conjugateUnit_eq_iff C _).mpr (hPerm σ⁻¹)
  rw [← he, ← place_relabelPlacement, conjugateUnit_mul, conjugateUnit_mul, hc, hcAdj, hF,
    Matrix.mul_smul, Matrix.smul_mul]

end
end AdditiveDichotomyRebuild.NativeTetrahedral
