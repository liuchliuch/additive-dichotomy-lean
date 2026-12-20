import AdditiveDichotomyRebuild.NativeDesignGLPrimitivity

/-! Primitivity in arbitrary ordinary linear coordinates, including changes
of finite basis index type. Only the original representation is unitary. -/
namespace AdditiveDichotomyRebuild.NativeDesignGLPrimitivity
open DesignCommutantGenerators FiniteMomentCommutant NativeDesignTensorIndecomposability
open NativeDesignPrimitivity NativeDesignGLTensorIndecomposability
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {J K β : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
  [DecidableEq β]

omit [DecidableEq K] in
private theorem tensorRect_inverse (W : Matrix J K ℂ) (V : Matrix K J ℂ)
    (hWV : W * V = 1) : tensorRect W * tensorRect V = 1 := by
  rw [← tensorRect_mul, hWV, tensorRect_square, tensorSquareMatrix_one]

/-- Any actual commutant element can be transported back through rectangular
inverse coordinate matrices. -/
theorem rectangular_inverse_mem_pairCommutant {G : Type*}
    (ρ : G → Matrix K K ℂ) (W : Matrix J K ℂ) (V : Matrix K J ℂ)
    (hVW : V * W = 1) (P : PairMatrix J)
    (hP : P ∈ pairCommutant (fun g => W * ρ g * V)) :
    tensorRect V * P * tensorRect W ∈ pairCommutant ρ := by
  let T := tensorRect W
  let S := tensorRect V
  have hST : S * T = 1 := tensorRect_inverse V W hVW
  intro g
  have h := congrArg (fun A : PairMatrix J => S * A * T) (hP g)
  have ht : tensorSquareMatrix (W * ρ g * V) = T * tensorSquareMatrix (ρ g) * S := by
    change tensorRect (W * ρ g * V) = _
    rw [tensorRect_mul, tensorRect_mul, tensorRect_square]
  rw [ht] at h
  change (S * P * T) * tensorSquareMatrix (ρ g) = tensorSquareMatrix (ρ g) * (S * P * T)
  calc
    (S * P * T) * tensorSquareMatrix (ρ g) =
        (S * P * T) * tensorSquareMatrix (ρ g) * (S * T) := by rw [hST, Matrix.mul_one]
    _ = S * (P * (T * tensorSquareMatrix (ρ g) * S)) * T := by simp only [Matrix.mul_assoc]
    _ = S * ((T * tensorSquareMatrix (ρ g) * S) * P) * T := h
    _ = (S * T) * tensorSquareMatrix (ρ g) * (S * P * T) := by simp only [Matrix.mul_assoc]
    _ = tensorSquareMatrix (ρ g) * (S * P * T) := by rw [hST, Matrix.one_mul]

omit [DecidableEq K] in
private theorem tensorRect_cancel (W : Matrix J K ℂ) (V : Matrix K J ℂ)
    (hWV : W * V = 1) (P : PairMatrix J) :
    tensorRect W * (tensorRect V * P * tensorRect W) * tensorRect V = P := by
  calc
    _ = (tensorRect W * tensorRect V) * P * (tensorRect W * tensorRect V) := by
      simp only [Matrix.mul_assoc]
    _ = P := by rw [tensorRect_inverse W V hWV, Matrix.one_mul, Matrix.mul_one]

private theorem tensorRect_flip_cancel (W : Matrix J K ℂ) (V : Matrix K J ℂ)
    (hWV : W * V = 1) :
    tensorRect W * (flipMatrix : PairMatrix K) * tensorRect V = (flipMatrix : PairMatrix J) := by
  rw [tensorRect_flip, Matrix.mul_assoc, tensorRect_inverse W V hWV, Matrix.mul_one]

/-- The unitary two-generator commutant excludes a block system in arbitrary
invertible coordinates, without any dimension premise on those coordinates. -/
theorem no_rectangular_block_system_of_unitarySpan {G : Type*}
    (ρ : G → Matrix K K ℂ) (hC : pairCommutant ρ ≤ unitarySpan)
    (W : Matrix J K ℂ) (V : Matrix K J ℂ) (hWV : W * V = 1) (hVW : V * W = 1)
    (label : J → β) : ¬ HasBlockSystem (fun g => W * ρ g * V) label := by
  rintro ⟨hsplit, hblocks⟩
  have hQ := rectangular_inverse_mem_pairCommutant ρ W V hVW (blockSelector label)
    (blockSelector_mem_pairCommutant _ label hblocks)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hC hQ)
  have he := congrArg (fun A : PairMatrix K => tensorRect W * A * tensorRect V) hc
  have hid : tensorRect W * (1 : PairMatrix K) * tensorRect V = 1 := by
    rw [Matrix.mul_one, tensorRect_inverse W V hWV]
  have hrel : c 0 • (1 : PairMatrix J) + c 1 • flipMatrix = blockSelector label := by
    simpa only [unitaryGenerators, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, hid, tensorRect_flip_cancel W V hWV,
      tensorRect_cancel W V hWV] using he
  apply blockSelector_not_mem_unitarySpan label hsplit
  rw [← hrel]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- The rank-one form contribution remains a general dyad after the coordinate
change and is excluded by its exact two-by-two minors. -/
theorem no_rectangular_block_system_of_formSpan {G : Type*}
    (ρ : G → Matrix K K ℂ) (v : PairVector K) (hC : pairCommutant ρ ≤ formSpan v)
    (hd : 3 ≤ Fintype.card J)
    (W : Matrix J K ℂ) (V : Matrix K J ℂ) (hWV : W * V = 1) (hVW : V * W = 1)
    (label : J → β) : ¬ HasBlockSystem (fun g => W * ρ g * V) label := by
  rintro ⟨hsplit, hblocks⟩
  have hQ := rectangular_inverse_mem_pairCommutant ρ W V hVW (blockSelector label)
    (blockSelector_mem_pairCommutant _ label hblocks)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hC hQ)
  have he := congrArg (fun A : PairMatrix K => tensorRect W * A * tensorRect V) hc.symm
  have hid : tensorRect W * (1 : PairMatrix K) * tensorRect V = 1 := by
    rw [Matrix.mul_one, tensorRect_inverse W V hWV]
  have hdyad : tensorRect W * contraction v * tensorRect V =
      Matrix.vecMulVec ((tensorRect W).mulVec v) ((fun p => star (v p)) ᵥ* tensorRect V) := by
    change tensorRect W * Matrix.vecMulVec v (fun p => star (v p)) * tensorRect V = _
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  apply blockSelector_ne_identity_flip_dyad label hd hsplit
    ((tensorRect W).mulVec v) ((fun p => star (v p)) ᵥ* tensorRect V) (c 0) (c 1) (c 2)
  simpa only [formGenerators, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hid, hdyad, tensorRect_flip_cancel W V hWV,
    tensorRect_cancel W V hWV, add_assoc] using he

/-- Matrices attached to an arbitrary ordinary linear equivalence. -/
def coordinateMatrix (e : (J → ℂ) ≃ₗ[ℂ] (K → ℂ)) : Matrix K J ℂ :=
  LinearMap.toMatrix' e.toLinearMap

def inverseCoordinateMatrix (e : (J → ℂ) ≃ₗ[ℂ] (K → ℂ)) : Matrix J K ℂ :=
  LinearMap.toMatrix' e.symm.toLinearMap

theorem inverse_coordinateMatrix (e : (J → ℂ) ≃ₗ[ℂ] (K → ℂ)) :
    inverseCoordinateMatrix e * coordinateMatrix e = 1 := by
  rw [inverseCoordinateMatrix, coordinateMatrix, ← LinearMap.toMatrix'_comp]
  have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext x; simp
  rw [he, LinearMap.toMatrix'_id]

theorem coordinateMatrix_inverse (e : (J → ℂ) ≃ₗ[ℂ] (K → ℂ)) :
    coordinateMatrix e * inverseCoordinateMatrix e = 1 := by
  rw [inverseCoordinateMatrix, coordinateMatrix, ← LinearMap.toMatrix'_comp]
  have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
  rw [he, LinearMap.toMatrix'_id]

section Equivalence
variable {G : Type*} [Group G] [Fintype G]

/-- Direct ordinary-linear-equivalence interface; its coordinate matrices and
inverse laws are constructed internally from the given equivalence. -/
theorem moment_two_primitive_of_linearEquiv
    (ρ : G →* Matrix.unitaryGroup K ℂ) (e : (J → ℂ) ≃ₗ[ℂ] (K → ℂ))
    (hd : 2 ≤ Fintype.card K)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) (label : J → β) :
    ¬ HasBlockSystem
      (fun g => inverseCoordinateMatrix e * (ρ g).val * coordinateMatrix e) label := by
  have hC := pairCommutant_eq_unitarySpan_of_moment_two (unitaryUnits ρ)
    (unitaryUnits_isUnitary ρ) hd hm
  exact no_rectangular_block_system_of_unitarySpan (fun g => (ρ g).val)
    (by rw [show pairCommutant (fun g => (ρ g).val) = unitarySpan from hC])
    (inverseCoordinateMatrix e) (coordinateMatrix e)
    (inverse_coordinateMatrix e) (coordinateMatrix_inverse e) label

theorem moment_three_primitive_of_linearEquiv
    (ρ : G →* Matrix.unitaryGroup K ℂ) (e : (J → ℂ) ≃ₗ[ℂ] (K → ℂ))
    (hd : 3 ≤ Fintype.card K) (B : Matrix K K ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) (label : J → β) :
    ¬ HasBlockSystem
      (fun g => inverseCoordinateMatrix e * (ρ g).val * coordinateMatrix e) label := by
  have hcard : Fintype.card J = Fintype.card K := by simpa using e.finrank_eq
  have hC := pairCommutant_eq_formSpan_of_moment_three (unitaryUnits ρ)
    (unitaryUnits_isUnitary ρ) hd B hBn hB hm
  exact no_rectangular_block_system_of_formSpan (fun g => (ρ g).val) (vec B)
    (by rw [show pairCommutant (fun g => (ρ g).val) = formSpan (vec B) from hC])
    (by omega) (inverseCoordinateMatrix e) (coordinateMatrix e)
    (inverse_coordinateMatrix e) (coordinateMatrix_inverse e) label

omit [Fintype G] in
theorem equiv_coordinate_matrix
    (ρ : G →* Matrix.unitaryGroup K ℂ) (σ : G →* (Matrix J J ℂ)ˣ)
    (E : Representation.Equiv (matrixRepresentation σ) (MultiplicityBellForms.representation ρ))
    (g : G) :
    inverseCoordinateMatrix E.toLinearEquiv * (ρ g).val * coordinateMatrix E.toLinearEquiv =
      matrixValue σ g := by
  apply Matrix.toLin'.injective
  simp only [Matrix.toLin'_mul, coordinateMatrix, inverseCoordinateMatrix,
    Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  have he := congrArg (fun f : (J → ℂ) →ₗ[ℂ] (K → ℂ) => f x) (E.isIntertwining' g)
  change E.toLinearEquiv (Matrix.toLin' (matrixValue σ g) x) =
    Matrix.toLin' (ρ g).val (E.toLinearEquiv x) at he
  change E.toLinearEquiv.symm (Matrix.toLin' (ρ g).val (E.toLinearEquiv x)) = _
  rw [← he, LinearEquiv.symm_apply_apply]

/-- Moment two of the original unitary representation excludes a block system
in any equivalent ordinary representation on any finite coordinate index. -/
theorem moment_two_primitive_of_equiv
    (ρ : G →* Matrix.unitaryGroup K ℂ) (σ : G →* (Matrix J J ℂ)ˣ)
    (E : Representation.Equiv (matrixRepresentation σ) (MultiplicityBellForms.representation ρ))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) (label : J → β) :
    ¬ HasBlockSystem (matrixValue σ) label := by
  intro hblocks
  obtain ⟨i, j, hij⟩ := hblocks.1
  have hne : i ≠ j := fun h => hij (congrArg label h)
  have hcard : Fintype.card J = Fintype.card K := by simpa using E.toLinearEquiv.finrank_eq
  have hdJ : 2 ≤ Fintype.card J := by
    exact Fintype.one_lt_card_iff.mpr ⟨i, j, hne⟩
  have hC := pairCommutant_eq_unitarySpan_of_moment_two (unitaryUnits ρ)
    (unitaryUnits_isUnitary ρ) (by omega) hm
  apply no_rectangular_block_system_of_unitarySpan (fun g => (ρ g).val)
    (by rw [show pairCommutant (fun g => (ρ g).val) = unitarySpan from hC])
    (inverseCoordinateMatrix E.toLinearEquiv) (coordinateMatrix E.toLinearEquiv)
    (inverse_coordinateMatrix E.toLinearEquiv) (coordinateMatrix_inverse E.toLinearEquiv) label
  simpa only [equiv_coordinate_matrix ρ σ E] using hblocks

/-- The preserved-form moment-three branch in arbitrary ordinary coordinates.
The dimension restriction is on the original physical representation. -/
theorem moment_three_primitive_of_equiv
    (ρ : G →* Matrix.unitaryGroup K ℂ) (σ : G →* (Matrix J J ℂ)ˣ)
    (E : Representation.Equiv (matrixRepresentation σ) (MultiplicityBellForms.representation ρ))
    (hd : 3 ≤ Fintype.card K) (B : Matrix K K ℂ) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) (label : J → β) :
    ¬ HasBlockSystem (matrixValue σ) label := by
  have hcard : Fintype.card J = Fintype.card K := by simpa using E.toLinearEquiv.finrank_eq
  have hC := pairCommutant_eq_formSpan_of_moment_three (unitaryUnits ρ)
    (unitaryUnits_isUnitary ρ) hd B hBn hB hm
  intro hblocks
  apply no_rectangular_block_system_of_formSpan (fun g => (ρ g).val) (vec B)
    (by rw [show pairCommutant (fun g => (ρ g).val) = formSpan (vec B) from hC])
    (by omega) (inverseCoordinateMatrix E.toLinearEquiv) (coordinateMatrix E.toLinearEquiv)
    (inverse_coordinateMatrix E.toLinearEquiv) (coordinateMatrix_inverse E.toLinearEquiv) label
  simpa only [equiv_coordinate_matrix ρ σ E] using hblocks

end Equivalence
end
end AdditiveDichotomyRebuild.NativeDesignGLPrimitivity
