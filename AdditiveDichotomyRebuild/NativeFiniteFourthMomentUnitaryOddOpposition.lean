import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryOppositionRank

/-! Odd compression under an axial involution, using the two trace
moments of its fixed-point-free shift on the opposition orbit. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {X : Type*} [Fintype X] [DecidableEq X]

def oppositionShiftMatrix (z : Equiv.Perm X) : Matrix X X ℂ :=
  fun i j => if j=z i then 1 else 0

@[simp] theorem oppositionShiftMatrix_mul_apply (z : Equiv.Perm X) (C : Matrix X X ℂ) (i j : X) :
    (oppositionShiftMatrix z*C) i j=C (z i) j := by
  simp only [oppositionShiftMatrix,Matrix.mul_apply,ite_mul,one_mul,zero_mul]
  simp

@[simp] theorem mul_oppositionShiftMatrix_apply (z : Equiv.Perm X)
    (hz : Function.Involutive z) (C : Matrix X X ℂ) (i j : X) :
    (C*oppositionShiftMatrix z) i j=C i (z j) := by
  have he (k : X) : j=z k ↔ k=z j := by
    constructor <;> intro h
    · rw [h,hz]
    · rw [h,hz]
  simp only [oppositionShiftMatrix,Matrix.mul_apply,he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

/-- The odd compression has enough rank for the two off-diagonal blocks.
The no-common-neighbor condition yields its second trace moment. -/
theorem odd_opposition_rank_from_shift
    (C : Matrix X X ℂ) (hC : C.IsHermitian) (z : Equiv.Perm X)
    (hz : Function.Involutive z) (hzfree : ∀ i, z i ≠ i)
    (hCz : ∀ i j, C (z i) (z j)=C i j)
    (hdiag : ∀ i, C i i=1) (hentry : ∀ i j, C i j=0 ∨ C i j=1)
    (hdisj : ∀ i j, C i j * C j (z i)=0)
    (a b : ℕ) (x : ℝ) (hc : Fintype.card X=2*a^2)
    (hrow : ∀ i, ∑ j, C i j=((x:ℂ)^2+x)/2)
    (hxb : 3*(b:ℝ)*x=(a:ℝ)*(x-1)) (ha : 0 < a) (hpos : 0 < x*(x-1)) :
    let Z := oppositionShiftMatrix z
    let H := ((x:ℂ) • (1:Matrix X X ℂ)-C) * ((1/2:ℂ) • (1-Z))
    2*a*b ≤ H.rank := by
  let Z := oppositionShiftMatrix z
  let R : Matrix X X ℂ := (x:ℂ) • (1:Matrix X X ℂ)-C
  let P : Matrix X X ℂ := (1/2:ℂ) • (1-Z)
  let H := R*P
  have hZ₂ : Z*Z=1 := by
    ext i j
    rw [show (Z*Z) i j=Z (z i) j from oppositionShiftMatrix_mul_apply z Z i j]
    simp [Z,oppositionShiftMatrix,hz i,Matrix.one_apply,eq_comm]
  have hZ : Z.IsHermitian := by
    change Zᴴ=Z
    ext i j
    have he : j=z i ↔ i=z j := by constructor <;> intro h <;> rw [h,hz]
    rw [Matrix.conjTranspose_apply]
    change star (if i=z j then (1:ℂ) else 0) = if j=z i then 1 else 0
    by_cases h : j=z i
    · simp only [ite_eq_left (he.mp h),ite_eq_left h,star_one]
    · simp only [ite_eq_right (he.not.mp h),ite_eq_right h,star_zero]
  have hCcomm : C*Z=Z*C := by
    ext i j
    change (C*oppositionShiftMatrix z) i j=(oppositionShiftMatrix z*C) i j
    rw [mul_oppositionShiftMatrix_apply z hz,oppositionShiftMatrix_mul_apply]
    simpa only [hz j] using (hCz i (z j)).symm
  have hRcomm : R*Z=Z*R := by
    simp only [R,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,hCcomm]
  have hRP : Commute R P := by
    change R*P=P*R
    simp only [P,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_one,Matrix.one_mul,hRcomm]
  have hRh : R.IsHermitian := by
    change Rᴴ=R
    simp [R,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,show Cᴴ=C from hC]
  have hPh : P.IsHermitian := by
    change Pᴴ=P
    simp [P,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,show Zᴴ=Z from hZ]
  have hHh : H.IsHermitian := by
    change (R*P)ᴴ=R*P
    rw [Matrix.conjTranspose_mul,hRh,hPh,hRP.eq]
  have hP₂ : P*P=P := by
    simp only [P,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.one_mul,Matrix.mul_one,hZ₂,smul_smul,smul_sub]
    module
  have hHH : H*H=(R*R)*P := by
    change (R*P)*(R*P)=(R*R)*P
    rw [hRP.symm.mul_mul_mul_comm,hP₂]
  have htrZ : Z.trace=0 := by
    simp [Matrix.trace,Matrix.diag,Z,oppositionShiftMatrix,fun i => (hzfree i).symm]
  have htrC : C.trace=(Fintype.card X:ℂ) := by simp [Matrix.trace,Matrix.diag,hdiag]
  have htrCZ : (C*Z).trace=0 := by
    have hCdiag (i : X) : C i (z i)=0 := by simpa only [hdiag,one_mul] using hdisj i i
    change (C*oppositionShiftMatrix z).trace=0
    simp [Matrix.trace,Matrix.diag,mul_oppositionShiftMatrix_apply z hz,hCdiag]
  have htrCCZ : (C*C*Z).trace=0 := by
    change (C*C*oppositionShiftMatrix z).trace=0
    simp only [Matrix.trace,Matrix.diag,mul_oppositionShiftMatrix_apply z hz,Matrix.mul_apply,hdisj]
    simp
  have htrCC : (C*C).trace = (Fintype.card X:ℂ)*(((x:ℂ)^2+x)/2) := by
    have hC₂ (i j : X) : C i j*C j i=C i j := by
      have hstar : star (C j i) = C i j := congrArg (fun A : Matrix X X ℂ => A i j) hC
      rcases hentry j i with he | he
      · have hi : C i j=0 := by simpa [he] using hstar.symm
        simp [he,hi]
      · simp [he]
    simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,hC₂,hrow]
  have htrPR (A : Matrix X X ℂ) : (A*P).trace=(A.trace-(A*Z).trace)/2 := by
    simp only [P,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,Matrix.trace_smul,
      Matrix.trace_sub,smul_eq_mul]
    ring
  have htrR : R.trace = (Fintype.card X:ℂ)*((x:ℂ)-1) := by
    rw [show R=(x:ℂ) • (1:Matrix X X ℂ)-C from rfl,Matrix.trace_sub,Matrix.trace_smul,
      Matrix.trace_one,smul_eq_mul,htrC]
    ring
  have htrRZ : (R*Z).trace = 0 := by
    simp [R,Matrix.sub_mul,Matrix.trace_sub,
      Matrix.trace_smul,htrZ,htrCZ]
  have hRR : R*R=((x:ℂ)^2) • (1:Matrix X X ℂ) - (2*(x:ℂ)) • C + C*C := by
    simp only [R,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one]
    module
  have htrRR : (R*R).trace = (Fintype.card X:ℂ)*((3:ℂ)/2*((x:ℂ)*((x:ℂ)-1))) := by
    rw [hRR,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,
      Matrix.trace_one,htrC,htrCC]
    simp only [smul_eq_mul]
    ring
  have htrRRZ : ((R*R)*Z).trace = 0 := by
    simp [hRR,Matrix.add_mul,Matrix.sub_mul,
      Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,htrZ,htrCZ,htrCCZ]
  have ha₂ : ((a:ℂ)^2).re=(a:ℝ)^2 := by norm_cast
  have ht : H.trace.re=(a:ℝ)^2*(x-1) := by
    change (R*P).trace.re = _
    rw [htrPR,htrR,htrRZ,hc,sub_zero]
    push_cast
    simp [ha₂]; ring
  have hs : (H*H).trace.re=(a:ℝ)^2*((3:ℝ)/2*(x*(x-1))) := by
    rw [hHH,htrPR,htrRR,htrRRZ,hc,sub_zero]
    push_cast
    simp [ha₂]; ring
  exact mixedBlocks_le_rank_of_moments H hHh a b x ht hs hxb ha hpos

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
