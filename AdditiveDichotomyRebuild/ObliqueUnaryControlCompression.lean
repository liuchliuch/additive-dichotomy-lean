import AdditiveDichotomyRebuild.ObliqueUnaryControlRotations

namespace AdditiveDichotomyRebuild.ObliqueUnaryControlClassification
open GateSemantics GlobalCommonDiagonal ObliqueUnaryProjectors
open HomogeneousPowerActivation ComputationalSlicing ProductProjectorTomography
open PortLocalAxisGeometry PortTensorFactorization PauliSamplingCoordinates
open TensorMonomialReflection TensorFrameReflection OneSiteCoefficientExtraction
open OneSitePauliAlgebra hiding UnaryMatrix
open scoped BigOperators Matrix
noncomputable section

theorem tensor_joinPort {n : ℕ} (F : Fin n → UnaryMatrix) (j : Fin n)
    (a b : Bit) (x y : PortBits j) :
    tensor F (joinPort j a x) (joinPort j b y) =
      F j a b * ∏ k : PortLocalAxisGeometry.OtherPort j, F k.val (x k) (y k) := by
  classical
  unfold tensor
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  rw [Finset.prod_subtype (p := fun k : Fin n => k ≠ j) (Finset.univ.erase j) (by simp)]
  simp only [joinPort_selected,joinPort_other]
  exact mul_comm _ _

theorem portMatrix_tensor {n : ℕ} (F : Fin n → UnaryMatrix) (j : Fin n) :
    PortLocalAxisGeometry.portMatrix j (tensor F) =
      tailTensor (F j) (tensorOn (PortLocalAxisGeometry.OtherPort j) (fun k => F k.val)) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact tensor_joinPort F j a b x y

theorem portMatrix_mul {n : ℕ} (j : Fin n) (A B : QubitMatrix n) :
    PortLocalAxisGeometry.portMatrix j (A*B) =
      PortLocalAxisGeometry.portMatrix j A * PortLocalAxisGeometry.portMatrix j B :=
  reindex_mul _ _ _ A B

theorem portMatrix_star {n : ℕ} (j : Fin n) (A : QubitMatrix n) :
    PortLocalAxisGeometry.portMatrix j A.conjTranspose =
      (PortLocalAxisGeometry.portMatrix j A).conjTranspose :=
  (reindex_conjTranspose _ _ _).symm

theorem joinPort_endpoint {n : ℕ} (j : Fin n) (z : Bits n) (b : Bit) :
    joinPort j b (fun k => z k.val) = Function.update z j b := by
  funext i
  by_cases hi : i=j
  · subst i; simp
  · simp [joinPort,hi,Function.update_of_ne hi]

/-- The whole product-state test equals one complete computational endpoint
compression after the actual tensor of local coordinate rotations. -/
theorem productCompression_tensor_rotation {n : ℕ} (A : QubitMatrix n) (j : Fin n)
    (F : Fin n → UnaryMatrix) (hF : F j=1) (z : Bits n) :
    unarySlice ((tensor F).conjTranspose*A*tensor F) j z =
      portCompression A j (fun k => Matrix.vecMulVec (fun b => F k.val b (z k.val))
        (fun b => star (F k.val b (z k.val)))) := by
  have he : PortLocalAxisGeometry.portMatrix j ((tensor F).conjTranspose*A*tensor F) =
      (tailTensor (1 : UnaryMatrix) (tensorOn (PortLocalAxisGeometry.OtherPort j) (fun k => F k.val))).conjTranspose *
        PortLocalAxisGeometry.portMatrix j A *
          tailTensor (1 : UnaryMatrix) (tensorOn (PortLocalAxisGeometry.OtherPort j) (fun k => F k.val)) := by
    rw [portMatrix_mul,portMatrix_mul,portMatrix_star,portMatrix_tensor,hF]
  ext a b
  have heab := congrArg (fun M : Matrix (Bit × PortBits j) (Bit × PortBits j) ℂ =>
    M (a,fun k => z k.val) (b,fun k => z k.val)) he
  simp only [PortLocalAxisGeometry.portMatrix_apply,joinPort_endpoint] at heab
  change ((tensor F).conjTranspose*A*tensor F) (Function.update z j a) (Function.update z j b) = _
  rw [heab]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    tailTensor,Matrix.one_apply]
  simp only [star_mul]
  simp
  simp only [portCompression_apply,Matrix.vecMulVec_apply,tensorOn_apply,map_prod,
    Finset.prod_mul_distrib,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

def tailLabels {n : ℕ} (j : Fin n) (q : PortLocalAxisGeometry.OtherPort j → Fin 4) :
    Fin n → Fin 4 := fun k => if h : k=j then 1 else q ⟨k,h⟩

def tailFactors {n : ℕ} (u : Coordinates) (j : Fin n)
    (q : PortLocalAxisGeometry.OtherPort j → Fin 4) : Fin n → UnaryMatrix :=
  fun k => if h : k=j then 1 else testRotation u (q ⟨k,h⟩)

theorem partialRotation_tail {n : ℕ} (u : Coordinates) (j : Fin n)
    (q : PortLocalAxisGeometry.OtherPort j → Fin 4) :
    partialRotation u (tailLabels j q) (Finset.univ.erase j) = tensor (tailFactors u j q) := by
  unfold partialRotation
  congr 1
  funext k
  by_cases hk : k=j
  · subst k; simp [tailFactors]
  · simp [tailFactors,tailLabels,hk]

/-- All four tomography tests are implemented by native-control operations
followed by a complete computational endpoint, including the rotated poles. -/
theorem recipe_productCompression {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s}
    (u : Coordinates) (hu : normSq u=1)
    (rN : SeededControlRecipe G S (unaryQubitMatrix (axis u)))
    {A : QubitMatrix n} (rA : SeededControlRecipe G S A) (j : Fin n)
    (q : PortLocalAxisGeometry.OtherPort j → Fin 4) :
    Nonempty (SeededControlRecipe G S (unaryQubitMatrix
      (portCompression A j (fun k => pureProjectorFamily u (q k))))) := by
  obtain ⟨rT⟩ := recipe_partialRotation u hu rN rA (tailLabels j q) (Finset.univ.erase j)
  let z : Bits n := joinPort j 0 (fun k => testEndpoint (q k))
  have hr := ComputationalAxisControl.recipe_unarySlice rT j z
  refine ⟨hr.cast ?_⟩
  rw [partialRotation_tail,productCompression_tensor_rotation A j (tailFactors u j q)
    (by simp [tailFactors]) z]
  congr 2
  funext k
  ext a b
  simp only [Matrix.vecMulVec_apply]
  simpa [tailFactors,k.property,z] using (test_projector_entries u (q k) a b).symm

end
end AdditiveDichotomyRebuild.ObliqueUnaryControlClassification
