import AdditiveDichotomyRebuild.NativePermutedTensorObstruction

/-! The two-factor permutation obstruction transported through arbitrary
ordinary representation coordinates. The source physical action alone is unitary. -/
namespace AdditiveDichotomyRebuild.NativePermutedTensorObstruction
open DesignCommutantGenerators FiniteMomentCommutant NativeDesignTensorIndecomposability
open NativeDesignGLTensorIndecomposability
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] [Nontrivial I]

theorem no_rectangular_permuted_products_of_unitarySpan {G : Type*}
    (ρ : G → Matrix K K ℂ) (hC : pairCommutant ρ ≤ unitarySpan)
    (W : Matrix (I × I) K ℂ) (V : Matrix K (I × I) ℂ)
    (hWV : W * V = 1) (hVW : V * W = 1) :
    ¬ ∀ g, IsPermutedProduct (W * ρ g * V) := by
  intro hprod
  let T := tensorRect W
  let S := tensorRect V
  have hTS : T * S = 1 := by
    dsimp [T,S]
    rw [← tensorRect_mul, hWV, tensorRect_square, tensorSquareMatrix_one]
  have hST : S * T = 1 := by
    dsimp [T,S]
    rw [← tensorRect_mul, hVW, tensorRect_square, tensorSquareMatrix_one]
  have hcomm := localFlipSum_mem_pairCommutant (fun g => W * ρ g * V) hprod
  have hQ : S * (localFlipSum : PairMatrix (I × I)) * T ∈ pairCommutant ρ := by
    intro g
    have h := congrArg (fun A : PairMatrix (I × I) => S * A * T) (hcomm g)
    have ht : tensorSquareMatrix (W * ρ g * V) = T * tensorSquareMatrix (ρ g) * S := by
      change tensorRect (W * ρ g * V) = _
      rw [tensorRect_mul, tensorRect_mul, tensorRect_square]
    rw [ht] at h
    calc
      (S * (localFlipSum : PairMatrix (I × I)) * T) * tensorSquareMatrix (ρ g) =
          (S * (localFlipSum : PairMatrix (I × I)) * T) * tensorSquareMatrix (ρ g) * (S * T) := by
            rw [hST, Matrix.mul_one]
      _ = S * ((localFlipSum : PairMatrix (I × I)) *
          (T * tensorSquareMatrix (ρ g) * S)) * T := by simp only [Matrix.mul_assoc]
      _ = S * ((T * tensorSquareMatrix (ρ g) * S) *
          (localFlipSum : PairMatrix (I × I))) * T := h
      _ = (S * T) * tensorSquareMatrix (ρ g) *
          (S * (localFlipSum : PairMatrix (I × I)) * T) := by simp only [Matrix.mul_assoc]
      _ = tensorSquareMatrix (ρ g) * (S * (localFlipSum : PairMatrix (I × I)) * T) := by
        rw [hST, Matrix.one_mul]
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hC hQ)
  have he := congrArg (fun A : PairMatrix K => T * A * S) hc.symm
  have hcancel : T * (S * (localFlipSum : PairMatrix (I × I)) * T) * S = (localFlipSum : PairMatrix (I × I)) := by
    calc
      _ = (T * S) * (localFlipSum : PairMatrix (I × I)) * (T * S) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTS, Matrix.one_mul, Matrix.mul_one]
  have hflip : T * (flipMatrix : PairMatrix K) * S = (flipMatrix : PairMatrix (I × I)) := by
    rw [show T * flipMatrix = flipMatrix * T from tensorRect_flip W, Matrix.mul_assoc, hTS, Matrix.mul_one]
  have hid : T * (1 : PairMatrix K) * S = 1 := by rw [Matrix.mul_one, hTS]
  obtain ⟨a,b,hab⟩ := exists_pair_ne I
  apply localFlipSum_ne_identity_flip a b hab a b hab (c 0) (c 1)
  simpa only [hcancel, unitaryGenerators, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hid, hflip] using he

theorem no_rectangular_permuted_products_of_formSpan {G : Type*}
    (ρ : G → Matrix K K ℂ) (v : PairVector K) (hC : pairCommutant ρ ≤ formSpan v)
    (hd : 5 ≤ Fintype.card (I × I))
    (W : Matrix (I × I) K ℂ) (V : Matrix K (I × I) ℂ)
    (hWV : W * V = 1) (hVW : V * W = 1) :
    ¬ ∀ g, IsPermutedProduct (W * ρ g * V) := by
  intro hprod
  let T := tensorRect W
  let S := tensorRect V
  have hTS : T * S = 1 := by
    dsimp [T,S]
    rw [← tensorRect_mul, hWV, tensorRect_square, tensorSquareMatrix_one]
  have hST : S * T = 1 := by
    dsimp [T,S]
    rw [← tensorRect_mul, hVW, tensorRect_square, tensorSquareMatrix_one]
  have hcomm := localFlipSum_mem_pairCommutant (fun g => W * ρ g * V) hprod
  have hQ : S * (localFlipSum : PairMatrix (I × I)) * T ∈ pairCommutant ρ := by
    intro g
    have h := congrArg (fun A : PairMatrix (I × I) => S * A * T) (hcomm g)
    have ht : tensorSquareMatrix (W * ρ g * V) = T * tensorSquareMatrix (ρ g) * S := by
      change tensorRect (W * ρ g * V) = _
      rw [tensorRect_mul, tensorRect_mul, tensorRect_square]
    rw [ht] at h
    calc
      (S * (localFlipSum : PairMatrix (I × I)) * T) * tensorSquareMatrix (ρ g) =
          (S * (localFlipSum : PairMatrix (I × I)) * T) * tensorSquareMatrix (ρ g) * (S * T) := by
            rw [hST, Matrix.mul_one]
      _ = S * ((localFlipSum : PairMatrix (I × I)) *
          (T * tensorSquareMatrix (ρ g) * S)) * T := by simp only [Matrix.mul_assoc]
      _ = S * ((T * tensorSquareMatrix (ρ g) * S) *
          (localFlipSum : PairMatrix (I × I))) * T := h
      _ = (S * T) * tensorSquareMatrix (ρ g) *
          (S * (localFlipSum : PairMatrix (I × I)) * T) := by simp only [Matrix.mul_assoc]
      _ = tensorSquareMatrix (ρ g) * (S * (localFlipSum : PairMatrix (I × I)) * T) := by
        rw [hST, Matrix.one_mul]
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hC hQ)
  have he := congrArg (fun A : PairMatrix K => T * A * S) hc.symm
  have hcancel : T * (S * (localFlipSum : PairMatrix (I × I)) * T) * S = (localFlipSum : PairMatrix (I × I)) := by
    calc
      _ = (T * S) * (localFlipSum : PairMatrix (I × I)) * (T * S) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTS, Matrix.one_mul, Matrix.mul_one]
  have hflip : T * (flipMatrix : PairMatrix K) * S = (flipMatrix : PairMatrix (I × I)) := by
    rw [show T * flipMatrix = flipMatrix * T from tensorRect_flip W, Matrix.mul_assoc, hTS, Matrix.mul_one]
  have hid : T * (1 : PairMatrix K) * S = 1 := by rw [Matrix.mul_one, hTS]
  have hdyad : T * contraction v * S =
      Matrix.vecMulVec (T.mulVec v) ((fun p => star (v p)) ᵥ* S) := by
    change T * Matrix.vecMulVec v (fun p => star (v p)) * S = _
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  apply localFlipSum_ne_identity_flip_dyad hd
    (T.mulVec v) ((fun p => star (v p)) ᵥ* S) (c 0) (c 1) (c 2)
  simpa only [hcancel, formGenerators, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hid, hflip, hdyad, add_assoc] using he

section Source
variable {G : Type*} [Group G] [Fintype G]

/-- Factor permutations are allowed independently for every represented group
element; no fixed-factor hypothesis is substituted for this condition. -/
theorem moment_two_no_permuted_products_of_equiv
    (ρ : G →* Matrix.unitaryGroup K ℂ) (σ : G →* (Matrix (I × I) (I × I) ℂ)ˣ)
    (E : Representation.Equiv (matrixRepresentation σ) (MultiplicityBellForms.representation ρ))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    ¬ ∀ g, IsPermutedProduct (matrixValue σ g) := by
  have hd := equiv_product_card_ge_four ρ σ E
  have hC := pairCommutant_eq_unitarySpan_of_moment_two (unitaryUnits ρ)
    (unitaryUnits_isUnitary ρ) (by omega) hm
  intro hp
  apply no_rectangular_permuted_products_of_unitarySpan (fun g => (ρ g).val)
    (by rw [show pairCommutant (fun g => (ρ g).val) = unitarySpan from hC])
    (inverseCoordinates E.toLinearEquiv) (forwardCoordinates E.toLinearEquiv)
    (inverse_forward_coordinates E.toLinearEquiv) (forward_inverse_coordinates E.toLinearEquiv)
  intro g
  rw [equiv_coordinates_matrix ρ σ E g]
  exact hp g

/-- The form branch retains the actual ambient dimension at least five.
The exceptional two-by-two tensor product is not ruled out by this theorem. -/
theorem moment_three_no_permuted_products_of_equiv
    (ρ : G →* Matrix.unitaryGroup K ℂ) (σ : G →* (Matrix (I × I) (I × I) ℂ)ˣ)
    (E : Representation.Equiv (matrixRepresentation σ) (MultiplicityBellForms.representation ρ))
    (hd : 5 ≤ Fintype.card K) (B : Matrix K K ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    ¬ ∀ g, IsPermutedProduct (matrixValue σ g) := by
  have hcard : Fintype.card (I × I) = Fintype.card K := by simpa using E.toLinearEquiv.finrank_eq
  have hC := pairCommutant_eq_formSpan_of_moment_three (unitaryUnits ρ)
    (unitaryUnits_isUnitary ρ) (by omega) B hBn hB hm
  intro hp
  apply no_rectangular_permuted_products_of_formSpan (fun g => (ρ g).val) (vec B)
    (by rw [show pairCommutant (fun g => (ρ g).val) = formSpan (vec B) from hC])
    (by omega) (inverseCoordinates E.toLinearEquiv) (forwardCoordinates E.toLinearEquiv)
    (inverse_forward_coordinates E.toLinearEquiv) (forward_inverse_coordinates E.toLinearEquiv)
  intro g
  rw [equiv_coordinates_matrix ρ σ E g]
  exact hp g

end Source
end
end AdditiveDichotomyRebuild.NativePermutedTensorObstruction
