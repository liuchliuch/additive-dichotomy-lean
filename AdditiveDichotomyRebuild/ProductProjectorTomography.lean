import AdditiveDichotomyRebuild.UnaryAxisDiagonalNormalizer
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Product-projector tomography at actual native ports

Multilinearity extends tests on a spanning unary family to arbitrary tail
matrix units. The resulting coefficients are the literal physical port
blocks, not assumed tensor coefficients or a supplied decomposition.
-/
namespace AdditiveDichotomyRebuild.ProductProjectorTomography

open GateSemantics CommonUnaryFrame GlobalCommonDiagonal PortLocalAxisGeometry
open OneSiteCoefficientExtraction UnaryAxisTensorAlgebra PortTensorFactorization
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Testing a multilinear map on every product of generators determines
membership in a linear subspace on every input. -/
theorem multilinear_mem_of_spanning
    {α β M E : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup E] [Module ℂ E]
    (f : MultilinearMap ℂ (fun _ : α => M) E)
    (P : β → M) (hP : Submodule.span ℂ (Set.range P) = ⊤)
    (W : Submodule ℂ E)
    (hgen : ∀ q : α → β, f (fun i => P (q i)) ∈ W) (v : α → M) : f v ∈ W := by
  classical
  have h (s : Finset α) : ∀ v : α → M,
      (∀ i, i ∉ s → v i ∈ Set.range P) → f v ∈ W := by
    induction s using Finset.induction_on with
    | empty =>
      intro v hv
      choose q hq using fun i => hv i (by simp)
      have he : v = fun i => P (q i) := funext (fun i => (hq i).symm)
      rw [he]
      exact hgen q
    | @insert i s hi ih =>
      intro v hv
      let L := f.toLinearMap v i
      have hspan : Submodule.span ℂ (Set.range P) ≤ W.comap L := by
        apply Submodule.span_le.mpr
        rintro _ ⟨q, rfl⟩
        apply ih (Function.update v i (P q))
        intro j hj
        by_cases hji : j = i
        · subst j
          simp
        · rw [Function.update_of_ne hji]
          exact hv j (by simp [hji, hj])
      have hvspan : v i ∈ Submodule.span ℂ (Set.range P) := by rw [hP]; trivial
      have hh := hspan hvspan
      simpa [L] using hh
  exact h Finset.univ v (by simp)

def entryLinear (a b : Bit) : GateSemantics.UnaryMatrix →ₗ[ℂ] ℂ where
  toFun M := M a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Literal tensor products on arbitrary finite physical site labels. -/
def tensorOn (α : Type*) [Fintype α] :
    MultilinearMap ℂ (fun _ : α => GateSemantics.UnaryMatrix)
      (Matrix (α → Bit) (α → Bit) ℂ) :=
  MultilinearMap.pi fun x => MultilinearMap.pi fun y =>
    (MultilinearMap.mkPiAlgebra ℂ α ℂ).compLinearMap (fun j => entryLinear (x j) (y j))

@[simp] theorem tensorOn_apply {α : Type*} [Fintype α]
    (F : α → GateSemantics.UnaryMatrix) (x y : α → Bit) :
    tensorOn α F x y = ∏ j, F j (x j) (y j) := rfl

/-- Trace pairing with the whole tail density matrix, retaining the selected
unary input and output indices. For Q=vv† this is the actual compression by v. -/
def tailCompression {α : Type*} [Fintype α]
    (A : Matrix (Bit × α) (Bit × α) ℂ) :
    Matrix α α ℂ →ₗ[ℂ] GateSemantics.UnaryMatrix where
  toFun Q a b := ∑ x, ∑ y, Q y x * A (a, x) (b, y)
  map_add' Q R := by
    ext a b
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c Q := by
    ext a b
    simp [Finset.mul_sum, mul_assoc]

/-- A rank-one tail density gives the ordinary bra/ket compression, with
no supplied abstract pairing or coefficient-identification premise. -/
theorem tailCompression_rankOne {α : Type*} [Fintype α]
    (A : Matrix (Bit × α) (Bit × α) ℂ) (v : α → ℂ) (a b : Bit) :
    tailCompression A (Matrix.vecMulVec v (fun x => star (v x))) a b =
      ∑ x, ∑ y, star (v x) * A (a,x) (b,y) * v y := by
  simp only [tailCompression, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

/-- The actual density of a product state is the tensor product of its unary
rank-one densities. -/
theorem tensorOn_rankOne {α : Type*} [Fintype α]
    (v : α → Bit → ℂ) :
    tensorOn α (fun j => Matrix.vecMulVec (v j) (fun a => star (v j a))) =
      Matrix.vecMulVec (fun x : α → Bit => ∏ j, v j (x j))
        (fun y : α → Bit => star (∏ j, v j (y j))) := by
  ext x y
  simp [Matrix.vecMulVec_apply, Finset.prod_mul_distrib, map_prod]

/-- Product tomography is taken at the original arbitrary physical port. -/
def portCompression {n : ℕ} (A : QubitMatrix n) (i : Fin n) :
    MultilinearMap ℂ (fun _ : OtherPort i => GateSemantics.UnaryMatrix)
      GateSemantics.UnaryMatrix :=
  (tailCompression (portMatrix i A)).compMultilinearMap (tensorOn (OtherPort i))

@[simp] theorem portCompression_apply {n : ℕ} (A : QubitMatrix n) (i : Fin n)
    (F : OtherPort i → GateSemantics.UnaryMatrix) (a b : Bit) :
    portCompression A i F a b = ∑ x : PortBits i, ∑ y : PortBits i,
      (∏ j, F j (y j) (x j)) * A (joinPort i a x) (joinPort i b y) := rfl

/-- Adjoint compatibility of the actual tail trace pairing. -/
theorem tailCompression_conjTranspose {α : Type*} [Fintype α]
    (A : Matrix (Bit × α) (Bit × α) ℂ) (Q : Matrix α α ℂ) :
    (tailCompression A Q).conjTranspose =
      tailCompression A.conjTranspose Q.conjTranspose := by
  ext a b
  simp only [Matrix.conjTranspose_apply, tailCompression, LinearMap.coe_mk,
    AddHom.coe_mk, star_sum, star_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem tensorOn_conjTranspose {α : Type*} [Fintype α]
    (F : α → GateSemantics.UnaryMatrix) :
    (tensorOn α F).conjTranspose = tensorOn α (fun j => (F j).conjTranspose) := by
  ext x y
  simp [Matrix.conjTranspose_apply]

/-- Physical product compressions of Hermitian operators by Hermitian test
matrices are Hermitian. -/
theorem portCompression_hermitian {n : ℕ} (A : QubitMatrix n) (i : Fin n)
    (hA : A.conjTranspose = A) (F : OtherPort i → GateSemantics.UnaryMatrix)
    (hF : ∀ j, (F j).conjTranspose = F j) :
    (portCompression A i F).conjTranspose = portCompression A i F := by
  change (tailCompression (portMatrix i A) (tensorOn (OtherPort i) F)).conjTranspose = _
  rw [tailCompression_conjTranspose, tensorOn_conjTranspose]
  have hport : (portMatrix i A).conjTranspose = portMatrix i A := by
    ext p q
    have h := congrArg (fun T : QubitMatrix n =>
      T (joinPort i p.1 p.2) (joinPort i q.1 q.2)) hA
    exact h
  rw [hport]
  simp_rw [hF]
  rfl

/-- Product matrix units select a single literal tail row and column. -/
theorem tensorOn_matrixUnits {α : Type*} [Fintype α] [DecidableEq α]
    (u v : α → Bit) :
    tensorOn α (fun j => Matrix.single (v j) (u j) (1 : ℂ)) = Matrix.single v u 1 := by
  classical
  ext x y
  rw [tensorOn_apply]
  by_cases hx : x = v
  · subst x
    by_cases hy : y = u
    · subst y
      simp
    · have hex : ∃ j, y j ≠ u j := by
        by_contra h
        push Not at h
        exact hy (funext h)
      obtain ⟨j, hj⟩ := hex
      rw [show (∏ k, Matrix.single (v k) (u k) (1 : ℂ) (v k) (y k)) = 0 from
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.single_apply, hj, hj.symm])]
      simp [Matrix.single_apply, hy, Ne.symm hy]
  · have hex : ∃ j, x j ≠ v j := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨j, hj⟩ := hex
    rw [show (∏ k, Matrix.single (v k) (u k) (1 : ℂ) (x k) (y k)) = 0 from
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.single_apply, hj, hj.symm])]
    simp [Matrix.single_apply, hx, Ne.symm hx]

@[simp] theorem tailCompression_matrixUnit {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (Bit × α) (Bit × α) ℂ) (u v : α) :
    tailCompression A (Matrix.single v u 1) = fun a b => A (a,u) (b,v) := by
  ext a b
  simp [tailCompression, Matrix.single_apply, ite_and]

/-- Every literal port block lies in the specified unary subspace when all
products of a spanning family of tail tests do. -/
theorem portBlock_mem_of_product_tests {β : Type*} {n : ℕ}
    (P : β → GateSemantics.UnaryMatrix)
    (hP : Submodule.span ℂ (Set.range P) = ⊤)
    (A : QubitMatrix n) (i : Fin n) (W : Submodule ℂ GateSemantics.UnaryMatrix)
    (hA : ∀ q : OtherPort i → β, portCompression A i (fun j => P (q j)) ∈ W)
    (u v : PortBits i) :
    (fun a b => A (joinPort i a u) (joinPort i b v)) ∈ W := by
  have h := multilinear_mem_of_spanning (portCompression A i) P hP W hA
    (fun j => Matrix.single (v j) (u j) 1)
  change tailCompression (portMatrix i A)
    (tensorOn (OtherPort i) (fun j => Matrix.single (v j) (u j) 1)) ∈ W at h
  rw [tensorOn_matrixUnits, tailCompression_matrixUnit] at h
  exact h


/-- The identity/axis plane commutes with its actual axis. -/
theorem unaryAxisSpan_commutes {N M : GateSemantics.UnaryMatrix}
    (hM : M ∈ unaryAxisSpan N) : M * N = N * M := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hM
  rw [← hab]
  simp [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]

def portBlock {n : ℕ} (A : QubitMatrix n) (i : Fin n) (u v : PortBits i) :
    GateSemantics.UnaryMatrix := fun a b => A (joinPort i a u) (joinPort i b v)

/-- Literal unary blocks detect commutation with the selected physical axis. -/
theorem commutes_siteOperator_of_blocks {n : ℕ} (A : QubitMatrix n)
    (i : Fin n) (N : GateSemantics.UnaryMatrix)
    (hblock : ∀ u v : PortBits i,
      portBlock A i u v * N = N * portBlock A i u v) :
    A * siteOperator i N = siteOperator i N * A := by
  classical
  apply portMatrix_injective i
  rw [portMatrix_mul, portMatrix_mul, portMatrix_siteOperator]
  ext ⟨a,u⟩ ⟨b,v⟩
  have h := congrArg (fun M : GateSemantics.UnaryMatrix => M a b) (hblock u v)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, tailTensor, portMatrix_apply, portBlock, Matrix.one_apply]
    using h

/-- Product tests in the unary axis plane force actual all-port commutation. -/
theorem commutes_axis_of_product_tests {β : Type*} {n : ℕ}
    (P : β → GateSemantics.UnaryMatrix)
    (hP : Submodule.span ℂ (Set.range P) = ⊤)
    (N : GateSemantics.UnaryMatrix) (A : QubitMatrix n)
    (hA : ∀ i : Fin n, ∀ q : OtherPort i → β,
      portCompression A i (fun j => P (q j)) ∈ unaryAxisSpan N) :
    ∀ i : Fin n, A * siteOperator i N = siteOperator i N * A := by
  intro i
  apply commutes_siteOperator_of_blocks A i N
  intro u v
  exact unaryAxisSpan_commutes
    (portBlock_mem_of_product_tests P hP A i (unaryAxisSpan N) (hA i) u v)

/-- Actual one-dimensional spectral projectors of the common unary axis. -/
def axisSpectralProjector (N : GateSemantics.UnaryMatrix) (b : Bit) :
    GateSemantics.UnaryMatrix :=
  (1 / 2 : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) • N)

theorem axisSpectralProjector_mem (N : GateSemantics.UnaryMatrix) (b : Bit) :
    axisSpectralProjector N b ∈ unaryAxisSpan N :=
  (unaryAxisSpan N).smul_mem _ ((unaryAxisSpan N).add_mem
    (one_mem_unaryAxisSpan N) ((unaryAxisSpan N).smul_mem _ (axis_mem_unaryAxisSpan N)))

/-- In an axis eigenframe, the projectors are literal coordinate rank-one units. -/
theorem unaryConj_axisSpectralProjector (V : UnaryFrame)
    {N : GateSemantics.UnaryMatrix}
    (hN : unaryConj V N = OneSitePauliAlgebra.pauliZ) (b : Bit) :
    unaryConj V (axisSpectralProjector N b) = Matrix.single b b 1 := by
  rw [axisSpectralProjector, unaryConj_smul, unaryConj_add, unaryConj_one,
    unaryConj_smul, hN]
  ext x y
  fin_cases b <;> fin_cases x <;> fin_cases y <;>
    norm_num [OneSitePauliAlgebra.pauliZ, Matrix.single_apply]

/-- Tensor products of the physical axis projectors are all rank-one
coordinate projectors in the same unary frame. -/
theorem inFrame_axisSpectralProduct (V : UnaryFrame)
    {N : GateSemantics.UnaryMatrix}
    (hN : unaryConj V N = OneSitePauliAlgebra.pauliZ)
    {n : ℕ} (x : Bits n) :
    inFrame V (tensorFactors (fun j => axisSpectralProjector N (x j))) =
      Matrix.single x x 1 := by
  rw [inFrame_tensorFactors]
  simp_rw [unaryConj_axisSpectralProjector V hN]
  exact tensorOn_matrixUnits x x

theorem diagonal_eq_sum_matrixUnits {n : ℕ} (D : QubitMatrix n)
    (hD : IsDiagonal D) : D = ∑ x : Bits n, D x x • Matrix.single x x 1 := by
  classical
  ext u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst v
    simp [Matrix.single_apply]
  · rw [hD u v huv]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hxu : x = u
    · subst x
      simp [Matrix.single_apply, huv]
    · simp [Matrix.single_apply, hxu]

/-- Tensor conjugation by an actual unary frame is injective. -/
theorem inFrame_injective (V : UnaryFrame) (n : ℕ) :
    Function.Injective (inFrame V : QubitMatrix n → QubitMatrix n) := by
  intro A B h
  have hV := TensorFrameReflection.tensorPower_isUnitary V.unitary n
  have undo (D : QubitMatrix n) :
      tensorPower V.matrix n * inFrame V D * (tensorPower V.matrix n).conjTranspose = D := by
    dsimp [inFrame]
    calc
      _ = (tensorPower V.matrix n * (tensorPower V.matrix n).conjTranspose) * D *
          (tensorPower V.matrix n * (tensorPower V.matrix n).conjTranspose) := by
            simp only [mul_assoc]
      _ = D := by rw [hV.2]; simp
  have hh := congrArg (fun D : QubitMatrix n =>
    tensorPower V.matrix n * D * (tensorPower V.matrix n).conjTranspose) h
  simpa only [undo] using hh

/-- Every actual matrix diagonal in an axis frame belongs to the explicitly
generated axis tensor algebra, including width zero. -/
theorem mem_axisTensorAlgebra_of_inFrame_diagonal (V : UnaryFrame)
    {N : GateSemantics.UnaryMatrix}
    (hN : unaryConj V N = OneSitePauliAlgebra.pauliZ)
    {n : ℕ} (A : QubitMatrix n) (hA : IsDiagonal (inFrame V A)) :
    A ∈ axisTensorAlgebra N n := by
  classical
  let B : QubitMatrix n := ∑ x : Bits n, (inFrame V A) x x •
    tensorFactors (fun j => axisSpectralProjector N (x j))
  have hB : B ∈ axisTensorAlgebra N n := by
    apply Submodule.sum_mem
    intro x hx
    exact (axisTensorAlgebra N n).smul_mem _
      (tensorFactors_mem_axisTensorAlgebra N _ (fun j => axisSpectralProjector_mem N (x j)))
  have he : inFrame V B = inFrame V A := by
    calc
      inFrame V B = ∑ x : Bits n, (inFrame V A) x x •
          inFrame V (tensorFactors (fun j => axisSpectralProjector N (x j))) := by
        simp only [B, inFrame, Matrix.mul_sum, Matrix.sum_mul,
          mul_smul_comm, smul_mul_assoc]
      _ = ∑ x : Bits n, (inFrame V A) x x • Matrix.single x x 1 := by
        simp_rw [inFrame_axisSpectralProduct V hN]
      _ = inFrame V A := (diagonal_eq_sum_matrixUnits _ hA).symm
  exact (inFrame_injective V n he) ▸ hB

/-- Full complex product tomography gives membership in the actual axis tensor
algebra. The spanning premise is local and independently verifiable. -/
theorem axisTensorAlgebra_of_product_tests {β : Type*} {n : ℕ}
    (P : β → GateSemantics.UnaryMatrix)
    (hP : Submodule.span ℂ (Set.range P) = ⊤)
    (N : GateSemantics.UnaryMatrix) (hN : OneSitePauliAlgebra.IsUnaryAxis N)
    (A : QubitMatrix n)
    (hA : ∀ i : Fin n, ∀ q : OtherPort i → β,
      portCompression A i (fun j => P (q j)) ∈ unaryAxisSpan N) :
    A ∈ axisTensorAlgebra N n := by
  obtain ⟨V, hV⟩ := exists_axis_frame hN
  apply mem_axisTensorAlgebra_of_inFrame_diagonal V hV A
  exact inFrame_diagonal_of_port_commutation V N hV A
    (commutes_axis_of_product_tests P hP N A hA)

end
end AdditiveDichotomyRebuild.ProductProjectorTomography
