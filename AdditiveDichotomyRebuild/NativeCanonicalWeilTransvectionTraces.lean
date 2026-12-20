import AdditiveDichotomyRebuild.NativeCyclicWeilCanonicalCubic
import AdditiveDichotomyRebuild.NativeTetrahedralPlacement
import AdditiveDichotomyRebuild.NativeTetrahedralCubic

/-! Literal traces of a wire transposition, a three-cycle, and two
commuting transpositions on the two nonreal canonical cubic sectors. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix ProjectiveTower Module NativeCanonicalWeilCenter
open TensorMonomialReflection TensorFrameReflection MonomialCircuitEstimator NativeTetrahedral
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- The three reference actions in four orthonormal coordinates. -/
def weilReferencePermutation : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 1,Equiv.swap 0 1*Equiv.swap 1 2,Equiv.swap 0 1*Equiv.swap 2 3]

private def cubicDoubled : Matrix Bit Bit GaussianInt :=
  !![⟨-1,-1⟩,⟨-1,-1⟩;⟨1,-1⟩,⟨-1,1⟩]

private def gaussianWeightedTrace (j m : Fin 3) : GaussianInt :=
  ∑ x : Bits 4, ∏ i : Fin 4,
    (cubicDoubled ^ m.val) (x i) (wireAction (weilReferencePermutation j) x i)

private def referenceUntwisted : Fin 3 → ℤ := ![8,4,4]
private def referenceTwisted : Fin 3 → ℤ := ![-1,-2,1]
private def referenceWeight (j m : Fin 3) : ℤ :=
  if m=0 then referenceUntwisted j else referenceTwisted j

private theorem gaussianWeightedTrace_exact (j m : Fin 3) :
    gaussianWeightedTrace j m=(2:GaussianInt)^(4*m.val)*(referenceWeight j m:GaussianInt) := by
  fin_cases j <;> fin_cases m <;> decide +kernel

private theorem cubicDoubled_map : cubicDoubled.map GaussianInt.toComplex=(2:ℂ) • canonicalCubicUnary := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cubicDoubled,canonicalCubicUnary,Matrix.smul_apply,GaussianInt.toComplex_def] <;> ring

private theorem cubicDoubled_pow_map (m : ℕ) :
    (cubicDoubled^m).map GaussianInt.toComplex=(2:ℂ)^m • canonicalCubicUnary^m := by
  induction m with
  | zero => simp [Matrix.map_one]
  | succ m ih =>
      rw [pow_succ,Matrix.map_mul,ih,cubicDoubled_map,Matrix.smul_mul,Matrix.mul_smul,
        smul_smul,pow_succ,pow_succ]

private theorem trace_tensorPermutation {n : ℕ} (D : UnaryMatrix) (σ : Equiv.Perm (Fin n)) :
    Matrix.trace (tensorPower D n*physicalPermutation σ)=
      ∑ x : Bits n, ∏ i : Fin n, D (x i) (wireAction σ x i) := by
  classical
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro x _
  change (∑ y, tensorPower D n x y*(if y=wireAction σ x then (1:ℂ) else 0))=_
  simp [tensorPower,mul_ite]

/-- The exact traces on the four supported physical wires. -/
theorem trace_canonical_reference_four (j m : Fin 3) :
    Matrix.trace (tensorPower (canonicalCubicUnary^m.val) 4 *
      physicalPermutation (weilReferencePermutation j))=(referenceWeight j m:ℂ) := by
  have h := congrArg GaussianInt.toComplex (gaussianWeightedTrace_exact j m)
  simp only [gaussianWeightedTrace,map_sum,map_prod,map_mul,map_pow,map_ofNat,map_intCast] at h
  have hentry (i k : Bit) : GaussianInt.toComplex ((cubicDoubled^m.val) i k)=
      (2:ℂ)^m.val*(canonicalCubicUnary^m.val) i k := by
    exact congrArg (fun A : UnaryMatrix => A i k) (cubicDoubled_pow_map m.val)
  simp only [hentry,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←pow_mul,mul_comm m.val 4,←Finset.mul_sum] at h
  rw [trace_tensorPermutation]
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2:ℂ)≠0)) h

/-- Unused wires contribute only the unary trace factor. -/
theorem trace_placed_tensor_product {k n : ℕ} (p : Placement k n) (D : UnaryMatrix) (U : QubitMatrix k) :
    Matrix.trace (tensorPower D n * place p U)=
      Matrix.trace (tensorPower D k*U)*(D.trace)^(n-k) := by
  classical
  letI : Fintype (OffWire p) := Subtype.fintype (fun w : Fin n => w ∉ Set.range p)
  rw [tensorPower_placement_blocks,place_placement_blocks,←reindex_mul,←blockMatrix_mul,Matrix.mul_one]
  let W := OffWire p
  let A := tensorPower D k*U
  let B := homogeneousMatrix W D
  change (∑ x : Bits n, A (placementBitsEquiv p x).1 (placementBitsEquiv p x).1 *
    B (placementBitsEquiv p x).2 (placementBitsEquiv p x).2)=_
  rw [Equiv.sum_comp (placementBitsEquiv p)
    (fun x : Bits k × (W → Bit) => A x.1 x.1 * B x.2 x.2)]
  simp only [Fintype.sum_prod_type,←Finset.mul_sum,←Finset.sum_mul]
  have hc : Fintype.card W=n-k := by
    have h : k + Fintype.card W = n := by
      simpa only [Fintype.card_sum,Fintype.card_fin] using
        Fintype.card_congr (placementWireEquiv p)
    omega
  have hB : (∑ x : W→Bit, B x x)=D.trace^(n-k) := by
    change (∑ x : W→Bit, ∏ i : W, D (x i) (x i))=(∑ i : Bit, D i i)^(n-k)
    rw [←Fintype.prod_sum (fun (_ : W) (i : Bit) => D i i)]
    simp [hc]
  rw [hB]
  rfl

private theorem canonicalCubicUnary_trace_square : (canonicalCubicUnary^2).trace=(-1:ℂ) := by
  have hd : canonicalCubicUnary^2=canonicalCubicUnaryᴴ := by
    calc
      _ = (canonicalCubicUnary^2*canonicalCubicUnary)*canonicalCubicUnaryᴴ := by
        rw [Matrix.mul_assoc,canonicalCubicUnary_unitary.2,Matrix.mul_one]
      _ = _ := by rw [←pow_succ,canonicalCubicUnary_cube,Matrix.one_mul]
  rw [hd,Matrix.trace_conjTranspose,canonicalCubicUnary_trace]
  simp

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Restriction of a commuting operator to the specified actual charge eigenspace. -/
def commutingEigenspaceRestriction (D A : Module.End ℂ V) (ζ : ℂ) (hA : Commute D A) :
    Module.End ℂ (D.eigenspace ζ) where
  toFun x := ⟨A x.val,Module.End.mem_eigenspace_iff.mpr (by
    have he := congrArg (fun B : Module.End ℂ V => B x.val) hA.eq
    change D (A x.val)=A (D x.val) at he
    rw [he,Module.End.mem_eigenspace_iff.mp x.property,map_smul])⟩
  map_add' x y := Subtype.ext (map_add A x.val y.val)
  map_smul' c x := Subtype.ext (map_smul A c x.val)

/-- The Fourier expression is the trace of the literal restriction. -/
theorem trace_commutingEigenspaceRestriction (D A : Module.End ℂ V) (ζ : ℂ)
    (hA : Commute D A) (hD : D^3=1) (hζ : ζ^3=1) :
    LinearMap.trace ℂ (D.eigenspace ζ) (commutingEigenspaceRestriction D A ζ hA) =
      (LinearMap.trace ℂ V A+ζ^2*LinearMap.trace ℂ V (D*A)+ζ*LinearMap.trace ℂ V (D^2*A))/3 := by
  let E := D.eigenspace ζ
  let P := cubicProjection D ζ
  let R := commutingEigenspaceRestriction D A ζ hA
  let p : V→ₗ[ℂ] E := (P*A).codRestrict E (fun x => (cubicProjection_isProj D ζ hD hζ).map_mem (A x))
  have h₁ : E.subtype.comp p=P*A := rfl
  have h₂ : p.comp E.subtype=R := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (cubicProjection_isProj D ζ hD hζ).map_id (A x.val) (R x).property
  change LinearMap.trace ℂ E R = _
  rw [←h₂,←LinearMap.trace_comp_comm' p E.subtype,h₁]
  exact trace_cubicProjection_mul D A ζ

/-- The signed reference operators: minus the root swap, and the two
products of such roots. -/
def canonicalReferenceOperator {n : ℕ} (p : Placement 4 n) (j : Fin 3) : QubitMatrix n :=
  (if j=0 then (-1:ℂ) else 1) • place p (physicalPermutation (weilReferencePermutation j))

/-- Explicit traces of the three reference operators on each cubic charge. -/
theorem canonical_reference_charge_trace {n : ℕ} (hn : 4≤n) (p : Placement 4 n)
    (ζ : ℂ) (hζ : ζ^3=1) (j : Fin 3)
    (hcomm : Commute (collectiveOperator canonicalCubicUnary n)
      (Matrix.toLinAlgEquiv' (canonicalReferenceOperator p j))) :
    let D := collectiveOperator canonicalCubicUnary n
    let a := (2:ℂ)^(n-2)
    let s := (-1:ℂ)^n
    LinearMap.trace ℂ (D.eigenspace ζ) (commutingEigenspaceRestriction D
      (Matrix.toLinAlgEquiv' (canonicalReferenceOperator p j)) ζ hcomm) =
        (![(-2*a+s*(ζ^2+ζ))/3,(a-2*s*(ζ^2+ζ))/3,(a+s*(ζ^2+ζ))/3] : Fin 3→ℂ) j := by
  dsimp only
  let D := collectiveOperator canonicalCubicUnary n
  have hD : D^3=1 := by rw [collectiveOperator_pow,canonicalCubicUnary_cube,collectiveOperator,tensorPower_one,map_one]
  have hsgn : (-1:ℂ)^(n-4)=(-1)^n := by
    conv_rhs => rw [show n=(n-4)+4 by omega,pow_add]
    norm_num
  have hpow : (2:ℂ)^(n-2)=4*2^(n-4) := by
    conv_lhs => rw [show n-2=2+(n-4) by omega,pow_add]
    norm_num
  have htrace (X : QubitMatrix n) :
      LinearMap.trace ℂ (Bits n → ℂ) (Matrix.toLinAlgEquiv' X) = X.trace :=
    Matrix.trace_toLin'_eq X
  rw [trace_commutingEigenspaceRestriction _ _ _ hcomm hD hζ]
  rw [collectiveOperator_pow]
  simp only [collectiveOperator,←map_mul,htrace,
    canonicalReferenceOperator,Matrix.trace_smul,Matrix.mul_smul,smul_eq_mul,
    trace_placed_tensor_product,canonicalCubicUnary_trace,canonicalCubicUnary_trace_square,hsgn]
  have h₀ := trace_canonical_reference_four j (0:Fin 3)
  have h₁ := trace_canonical_reference_four j (1:Fin 3)
  have h₂ := trace_canonical_reference_four j (2:Fin 3)
  simp only [Fin.val_zero,pow_zero,tensorPower_one,Matrix.one_mul] at h₀
  simp only [Fin.val_one,pow_one] at h₁
  change (physicalPermutation (weilReferencePermutation j)).trace=(referenceUntwisted j:ℂ) at h₀
  have h₁' : (tensorPower canonicalCubicUnary 4*physicalPermutation (weilReferencePermutation j)).trace=
    (referenceTwisted j:ℂ) := by simpa [referenceWeight] using h₁
  have h₂' : (tensorPower (canonicalCubicUnary^2) 4*physicalPermutation (weilReferencePermutation j)).trace=
    (referenceTwisted j:ℂ) := by simpa [referenceWeight] using h₂
  have h₀' := trace_placed_tensor_product p (1:UnaryMatrix) (physicalPermutation (weilReferencePermutation j))
  simp only [tensorPower_one,Matrix.one_mul,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat,h₀] at h₀'
  rw [h₀',h₁',h₂',hpow]
  fin_cases j
  · norm_num [referenceWeight,referenceUntwisted,referenceTwisted]
    ring
  · norm_num [referenceWeight,referenceUntwisted,referenceTwisted]
    ring
  · norm_num [referenceWeight,referenceUntwisted,referenceTwisted]
    ring

/-- The two nonreal charges give identical reference traces. -/
theorem canonical_nonreal_reference_trace {n : ℕ} (hn : 4≤n) (p : Placement 4 n)
    (ζ : ℂ) (hζ : ζ^3=1) (hζ₀ : ζ≠1) (j : Fin 3)
    (hcomm : Commute (collectiveOperator canonicalCubicUnary n)
      (Matrix.toLinAlgEquiv' (canonicalReferenceOperator p j))) :
    let D := collectiveOperator canonicalCubicUnary n
    let a := (2:ℂ)^(n-2)
    let s := (-1:ℂ)^n
    LinearMap.trace ℂ (D.eigenspace ζ) (commutingEigenspaceRestriction D
      (Matrix.toLinAlgEquiv' (canonicalReferenceOperator p j)) ζ hcomm) =
        (![(-2*a-s)/3,(a+2*s)/3,(a-s)/3] : Fin 3→ℂ) j := by
  dsimp only
  have hz := (mul_eq_zero.mp (show (ζ-1)*(ζ^2+ζ+1)=0 by linear_combination hζ)).resolve_left
    (sub_ne_zero.mpr hζ₀)
  have h : ζ^2+ζ= -1 := by linear_combination hz
  have he := canonical_reference_charge_trace hn p ζ hζ j hcomm
  dsimp only at he
  rw [h] at he
  rw [he]
  fin_cases j <;> norm_num <;> ring

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
