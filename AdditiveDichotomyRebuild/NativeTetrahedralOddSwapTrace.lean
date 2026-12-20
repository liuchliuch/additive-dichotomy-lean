import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeKernel
import AdditiveDichotomyRebuild.NativeTetrahedralPairRigidity
import AdditiveDichotomyRebuild.NativeCanonicalWeilTransvectionTraces

/-! On all three literal odd logical cubic charges, the physical swap
has a nonzero trace. This fixes the scalar of an aligned swap. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics Matrix Module NumberConservingTower ProjectiveTower
open NativeParityTranspositionTrace NativePhysicalV4Sector
open NativeCanonicalWeilCenter NativeCyclicChargeNormalizer
open NativeTetrahedral NativeFlowPlacementFamily
open scoped BigOperators Kronecker Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem place_pair_swap {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ∃ p : Placement 2 n, place p pairSwapMatrix = physicalPermutation (Equiv.swap a b) := by
  let p : Placement 2 n :=
    ⟨![a,b],by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
  refine ⟨p,?_⟩
  rw [pairSwapMatrix,place_physicalPermutation]
  congr 1
  apply Equiv.ext
  intro z
  by_cases hz : z ∈ Set.range p
  · obtain ⟨i,rfl⟩ := hz
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
    fin_cases i
    · exact (congrArg p (Equiv.swap_apply_left (0 : Fin 2) 1)).trans
        (Equiv.swap_apply_left a b).symm
    · exact (congrArg p (Equiv.swap_apply_right (0 : Fin 2) 1)).trans
        (Equiv.swap_apply_right a b).symm
  · have ha : z ≠ a := fun h => hz ⟨0,h.symm⟩
    have hb : z ≠ b := fun h => hz ⟨1,h.symm⟩
    rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hz,
      Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem trace_tensor_pairSwap (D : UnaryMatrix) :
    (tensorPower D 2*pairSwapMatrix).trace=(D^2).trace := by
  classical
  calc
    _ = ∑ x : Bits 2, D (x 0) (x 1)*D (x 1) (x 0) := by
      unfold Matrix.trace
      apply Finset.sum_congr rfl
      intro x _
      let σ := Equiv.swap (0 : Fin 2) (1 : Fin 2)
      change (∑ y : Bits 2, tensorPower D 2 x y*(if y=wireAction σ x then (1:ℂ) else 0))=_
      simp [tensorPower,Fin.prod_univ_two,mul_ite,wireAction_apply,σ,Equiv.symm_swap,
        Equiv.swap_apply_left,Equiv.swap_apply_right]
    _ = _ := by
      rw [←Equiv.sum_comp (finTwoArrowEquiv Bit).symm,Fintype.sum_prod_type]
      simp [pow_two,Matrix.trace,Matrix.mul_apply,finTwoArrowEquiv]

private theorem cubicRotation_trace_square : (cubicRotation^2).trace = (-1:ℂ) := by
  have he : cubicRotation^2=cubicRotation.conjTranspose := by
    calc
      _ = (cubicRotation^2*cubicRotation)*cubicRotation.conjTranspose := by
        rw [mul_assoc,cubicRotation_unitary.2,mul_one]
      _ = _ := by rw [←pow_succ,cubicRotation_cube,one_mul]
  rw [he,Matrix.trace_conjTranspose,cubicRotation_trace]
  simp

private theorem tensorPower_pow_for_swap (D : UnaryMatrix) (n k : ℕ) :
    (tensorPower D n)^k = tensorPower (D^k) n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ (tensorPower D n),ih,←TensorFrameReflection.tensorPower_mul,pow_succ]

private theorem kronecker_pow_for_swap {n : ℕ} (D : UnaryMatrix) (L : OddLogicalMatrix n) (k : ℕ) :
    (D ⊗ₖ L)^k = (D^k) ⊗ₖ (L^k) := by
  induction k with
  | zero => simp [Matrix.one_kronecker_one]
  | succ k ih => rw [pow_succ,pow_succ D,pow_succ L,ih,Matrix.mul_kronecker_mul]

private theorem trace_oddGaugeMatrix_for_swap {n : ℕ} (hn : Odd n) (A : QubitMatrix n) :
    (oddGaugeMatrix hn A).trace = A.trace := by
  change (∑ i, A ((oddGaugeEquiv hn).symm i) ((oddGaugeEquiv hn).symm i)) = ∑ i, A i i
  exact Equiv.sum_comp (oddGaugeEquiv hn).symm (fun i => A i i)

/-- The ordinary gauge-free matrix of the literal physical
transposition. -/
def oddLogicalSwap {n : ℕ} (a b : Fin n) : OddLogicalMatrix n :=
  tensorZParityRestriction 0 (physicalPermutation (Equiv.swap a b))

theorem oddLogicalLift_swap {n : ℕ} (hn : Odd n) (a b : Fin n) :
    oddLogicalLift hn (oddLogicalSwap a b) = physicalPermutation (Equiv.swap a b) :=
  oddLogicalLift_of_commutes hn
    ⟨(fixed_physicalPermutation (Equiv.swap a b)).1.symm,
      (fixed_physicalPermutation (Equiv.swap a b)).2.1.symm⟩

theorem oddLogicalSwap_commutes {n : ℕ} (hn : Odd n) (a b : Fin n) :
    Commute (oddLogicalCubic hn) (oddLogicalSwap a b) := by
  obtain ⟨L,hL,hComm⟩ := (fixed_iff_oddLogicalLift_cubic_commutant hn _).mp
    (fixed_physicalPermutation (Equiv.swap a b))
  have h := congrArg (tensorZParityRestriction 0) hL
  rw [oddLogicalLift_restriction] at h
  change Commute (oddLogicalCubic hn)
    (tensorZParityRestriction 0 (physicalPermutation (Equiv.swap a b)))
  rw [h]
  exact hComm

private theorem trace_weighted_swap_gauge {n : ℕ} (hn : Odd n) (a b : Fin n) (j : ℕ) :
    let U := physicalPermutation (Equiv.swap a b)
    (tensorPower cubicRotation n ^ j*U).trace =
      (oddGaugeCubic n ^ j).trace*((oddLogicalCubic hn)^j*oddLogicalSwap a b).trace := by
  dsimp
  rw [←trace_oddGaugeMatrix_for_swap hn,map_mul,map_pow,oddGauge_collectiveCubic,
    kronecker_pow_for_swap,←oddLogicalLift_swap hn a b,oddGauge_logicalLift,
    ←Matrix.mul_kronecker_mul,mul_one,Matrix.trace_kronecker]

theorem oddLogicalSwap_trace_three {n : ℕ} (hn : Odd n) (hn₂ : 2≤n)
    {a b : Fin n} (hab : a ≠ b) :
    let U := oddLogicalSwap a b
    U.trace=(2:ℂ)^(n-2) ∧
      (oddLogicalCubic hn*U).trace=(-1:ℂ) ∧ ((oddLogicalCubic hn)^2*U).trace=(-1:ℂ) := by
  dsimp
  obtain ⟨p,hp⟩ := place_pair_swap hab
  have hOdd : Odd (n-2) := by obtain ⟨k,hk⟩ := hn; refine ⟨k-1,?_⟩; omega
  have hsgn : (-1:ℂ)^(n-2) = -1 := hOdd.neg_one_pow
  have h₀ := trace_weighted_swap_gauge hn a b 0
  dsimp only at h₀
  simp only [pow_zero,Matrix.one_mul,←hp,trace_place,trace_pairSwapMatrix,Matrix.trace_one,
    Fintype.card_fin,Nat.cast_ofNat] at h₀
  have h₁ := trace_weighted_swap_gauge hn a b 1
  dsimp only at h₁
  rw [pow_one,pow_one,pow_one,oddGaugeCubic_trace,←hp,trace_placed_tensor_product,
    trace_tensor_pairSwap,cubicRotation_trace_square,cubicRotation_trace,hsgn] at h₁
  have h₂ := trace_weighted_swap_gauge hn a b 2
  dsimp only at h₂
  rw [oddGaugeCubic_trace_square,tensorPower_pow_for_swap,←hp,trace_placed_tensor_product,
    trace_tensor_pairSwap,←pow_mul,show 2*2=3+1 by decide,pow_succ,cubicRotation_cube,
    one_mul,cubicRotation_trace,cubicRotation_trace_square,hsgn] at h₂
  exact ⟨(mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) ((mul_comm _ _).trans h₀)).symm,
    by linear_combination h₁,by linear_combination h₂⟩

private theorem trace_toEuclideanLin_for_swap {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) : LinearMap.trace ℂ _ A.toEuclideanLin = A.trace := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,Matrix.trace_toLin_eq]

/-- The physical odd logical swap on a literal cubic charge has its
exact Fourier trace. -/
theorem oddLogicalSwap_charge_trace {n : ℕ} (hn : Odd n) (hn₂ : 2≤n)
    {a b : Fin n} (hab : a ≠ b) (ζ : ℂ) (hζ : ζ^3=1) :
    let D : Module.End ℂ (EuclideanSpace ℂ (parityLabels n 0)) := (oddLogicalCubic hn).toEuclideanLin
    let A := (oddLogicalSwap a b).toEuclideanLin
    let h := (oddLogicalSwap_commutes hn a b).map (Matrix.toLpLinAlgEquiv 2 : _)
    LinearMap.trace ℂ (D.eigenspace ζ) (commutingEigenspaceRestriction D A ζ h) =
      ((2:ℂ)^(n-2)-ζ^2-ζ)/3 := by
  dsimp
  have ⟨h₀,h₁,h₂⟩ := oddLogicalSwap_trace_three hn hn₂ hab
  let e : OddLogicalMatrix n ≃ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (parityLabels n 0)) :=
    Matrix.toLpLinAlgEquiv 2
  have hPair (j : ℕ) : (e (oddLogicalCubic hn))^j * e (oddLogicalSwap a b) =
      e ((oddLogicalCubic hn)^j * oddLogicalSwap a b) := by rw [map_mul,map_pow]
  rw [trace_commutingEigenspaceRestriction _ _ _ _ (oddLogicalCubic_euclidean_cube hn) hζ]
  change (LinearMap.trace ℂ _ (e (oddLogicalSwap a b)) +
    ζ^2 * LinearMap.trace ℂ _ (e (oddLogicalCubic hn) * e (oddLogicalSwap a b)) +
    ζ * LinearMap.trace ℂ _ (e (oddLogicalCubic hn)^2 * e (oddLogicalSwap a b)))/3 = _
  have hPair₁ := hPair 1
  rw [pow_one,pow_one] at hPair₁
  rw [hPair₁,hPair 2]
  change (LinearMap.trace ℂ _ (oddLogicalSwap a b).toEuclideanLin +
    ζ^2 * LinearMap.trace ℂ _ (oddLogicalCubic hn * oddLogicalSwap a b).toEuclideanLin +
    ζ * LinearMap.trace ℂ _ ((oddLogicalCubic hn)^2 * oddLogicalSwap a b).toEuclideanLin)/3 = _
  rw [trace_toEuclideanLin_for_swap,trace_toEuclideanLin_for_swap,trace_toEuclideanLin_for_swap,h₀,h₁,h₂]
  ring

theorem oddLogicalSwap_charge_trace_ne_zero {n : ℕ} (hn : Odd n) (hn₄ : 4≤n)
    {a b : Fin n} (hab : a ≠ b) (ζ : ℂ) (hζ : ζ^3=1) :
    let D : Module.End ℂ (EuclideanSpace ℂ (parityLabels n 0)) := (oddLogicalCubic hn).toEuclideanLin
    let A := (oddLogicalSwap a b).toEuclideanLin
    let h := (oddLogicalSwap_commutes hn a b).map (Matrix.toLpLinAlgEquiv 2 : _)
    LinearMap.trace ℂ (D.eigenspace ζ) (commutingEigenspaceRestriction D A ζ h) ≠ 0 := by
  dsimp
  rw [oddLogicalSwap_charge_trace hn (by omega) hab ζ hζ]
  apply div_ne_zero _ (by norm_num)
  have hLarge : (2:ℝ)<2^(n-2) := by
    simpa only [pow_one] using pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) (by omega : 1<n-2)
  have hRe : ((2:ℂ)^(n-2)).re = (2:ℝ)^(n-2) := by
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,←Complex.ofReal_pow,Complex.ofReal_re]
  intro h
  by_cases hz : ζ=1
  · subst ζ
    have ht := congrArg Complex.re h
    simp only [one_pow,Complex.sub_re,Complex.one_re,Complex.zero_re,hRe] at ht
    linarith
  · have hs : ζ^2+ζ+1=0 :=
      (mul_eq_zero.mp (show (ζ-1)*(ζ^2+ζ+1)=0 by linear_combination hζ)).resolve_left
        (sub_ne_zero.mpr hz)
    have ht : (2:ℂ)^(n-2) + 1=0 := by linear_combination h+hs
    have hh := congrArg Complex.re ht
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re,hRe] at hh
    linarith


/-- The charge-wise scalar comparison of a physical swap becomes exact
because each of its three actual charge traces is nonzero. -/
theorem oddLogicalSwap_commutes_of_charge_scalars {n : ℕ} (hn : Odd n) (hn₄ : 4≤n)
    {a b : Fin n} (hab : a ≠ b) (w : ℂ) (hw : IsPrimitiveRoot w 3)
    (C : EuclideanSpace ℂ (parityLabels n 0) ≃ₗ[ℂ] EuclideanSpace ℂ (parityLabels n 0))
    (hC : Commute (oddLogicalCubic hn).toEuclideanLin C.toLinearMap)
    (hPhase : ∀ (j : Fin 3), ∃ z : ℂ, ∀ x ∈ Module.End.eigenspace
      ((oddLogicalCubic hn).toEuclideanLin) (w^j.val),
      C ((oddLogicalSwap a b).toEuclideanLin x) =
        z • (oddLogicalSwap a b).toEuclideanLin (C x)) :
    Commute C.toLinearMap (oddLogicalSwap a b).toEuclideanLin := by
  let V := EuclideanSpace ℂ (parityLabels n 0)
  let D : Module.End ℂ V := (oddLogicalCubic hn).toEuclideanLin
  let A : Module.End ℂ V := (oddLogicalSwap a b).toEuclideanLin
  let hA : Commute D A := (oddLogicalSwap_commutes hn a b).map (Matrix.toLpLinAlgEquiv 2 : _)
  have hζ (j : Fin 3) : (w^j.val)^3=1 := by rw [pow_right_comm,hw.pow_eq_one,one_pow]
  have hEach (j : Fin 3) (x : V) (hx : x ∈ D.eigenspace (w^j.val)) : C (A x)=A (C x) := by
    let ζ := w^j.val
    let Z := D.eigenspace ζ
    let T : Module.End ℂ Z := commutingEigenspaceRestriction D C.toLinearMap ζ hC
    have hInjective : Function.Injective T := fun _ _ h =>
      Subtype.ext (C.injective (congrArg Subtype.val h))
    let E := LinearEquiv.ofInjectiveEndo T hInjective
    let R : Module.End ℂ Z := commutingEigenspaceRestriction D A ζ hA
    obtain ⟨z,hz⟩ := hPhase j
    have hEq : E.conj R = z • R := by
      apply LinearMap.ext
      intro y
      apply Subtype.ext
      change C (A (E.symm y).val) = z • A y.val
      have hEY : C (E.symm y).val = y.val := congrArg Subtype.val (E.apply_symm_apply y)
      exact (hz _ (E.symm y).property).trans (by rw [hEY])
    have hTr : LinearMap.trace ℂ Z R ≠ 0 :=
      oddLogicalSwap_charge_trace_ne_zero hn hn₄ hab ζ (hζ j)
    have he := (LinearMap.trace_conj' (R:=ℂ) R E).symm.trans
      (congrArg (LinearMap.trace ℂ Z) hEq)
    rw [map_smul,smul_eq_mul] at he
    have hz₁ : z=1 := mul_right_cancel₀ hTr (he.symm.trans (one_mul _).symm)
    simpa only [hz₁,one_smul] using hz x hx
  let p (j : Fin 3) := cubicProjection D (w^j.val)
  have hP (j : Fin 3) (x : V) : p j x ∈ D.eigenspace (w^j.val) :=
    (cubicProjection_isProj D _ (oddLogicalCubic_euclidean_cube hn) (hζ j)).map_mem x
  have hS (x : V) : p 0 x+p 1 x+p 2 x=x := by
    have h := congrArg (fun q : Module.End ℂ V => q x) (cubicProjection_sum_primitive D w hw)
    have hTwo : (2 : Fin 3).val = 2 := rfl
    simpa only [p,Fin.val_zero,Fin.val_one,hTwo,pow_zero,pow_one,LinearMap.add_apply,
      Module.End.one_apply] using h
  change C.toLinearMap*A=A*C.toLinearMap
  apply LinearMap.ext
  intro x
  change C (A x)=A (C x)
  rw [←hS x]
  simp only [map_add,hEach 0 _ (hP 0 x),hEach 1 _ (hP 1 x),hEach 2 _ (hP 2 x)]

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
