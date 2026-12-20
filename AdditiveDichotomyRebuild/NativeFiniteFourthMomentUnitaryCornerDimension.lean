import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryJordanCompression

/-! A literal matrix corner has the square of the projecting rank as its
dimension, and the trace-zero corner has codimension one. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ

/-- The two-sided sandwich on the original matrix algebra. -/
def matrixSandwich (P Q : A) : A →ₗ[ℂ] A :=
  (LinearMap.mulRight ℂ Q).comp (LinearMap.mulLeft ℂ P)

@[simp] theorem matrixSandwich_apply (P Q M : A) : matrixSandwich P Q M=P*M*Q := rfl

private theorem matrixStd_repr (M : A) (i j : ι) :
    (Matrix.stdBasis ℂ ι ι).repr M (i,j)=M i j := by
  classical
  let b := Matrix.stdBasis ℂ ι ι
  have h := congrArg (fun N : A => N i j) (b.sum_repr M)
  change (∑ p : ι × ι, b.repr M p • b p) i j = M i j at h
  have hterm (p : ι × ι) : b p i j = if p=(i,j) then 1 else 0 := by
    rcases p with ⟨a,b'⟩
    simp only [b,Matrix.stdBasis_eq_single,Matrix.single_apply,Prod.mk.injEq]
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hterm,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h

/-- The trace of the two-sided sandwich is the product of the two
original matrix traces. -/
theorem matrixSandwich_trace (P Q : A) :
    LinearMap.trace ℂ A (matrixSandwich P Q)=P.trace*Q.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ ι ι)]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [matrixStd_repr,Matrix.stdBasis_eq_single,matrixSandwich_apply]
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and]

/-- Membership of an operator in a matrix corner is characterized by
the left and right projecting identities. -/
theorem matrixCorner_mem_iff (P M : A) (hP : P*P=P) :
    M ∈ (matrixSandwich P P).range ↔ P*M=M ∧ M*P=M := by
  constructor
  · rintro ⟨N,rfl⟩
    simp only [matrixSandwich_apply]
    constructor
    · rw [←Matrix.mul_assoc P (P*N) P,←Matrix.mul_assoc P P N,hP]
    · rw [Matrix.mul_assoc (P*N) P P,hP]
  · rintro ⟨hl,hr⟩
    exact ⟨M,by rw [matrixSandwich_apply,hl,hr]⟩

/-- The rank of the corner equals the square of its defining rank. -/
theorem matrixCorner_finrank (P : A) (hP : P*P=P) (b : ℕ) (htr : P.trace=(b:ℂ)) :
    finrank ℂ (matrixSandwich P P).range=b^2 := by
  let f := matrixSandwich P P
  have hf : IsIdempotentElem f := by
    change f ∘ₗ f=f
    apply LinearMap.ext
    intro M
    change P*(P*M*P)*P=P*M*P
    calc
      _ = (P*P)*M*(P*P) := by noncomm_ring
      _ = _ := by rw [hP]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem f).mpr hf).trace
  rw [show LinearMap.trace ℂ A f = P.trace*P.trace from matrixSandwich_trace P P,htr] at ht
  exact_mod_cast (show (b:ℂ)^2=(finrank ℂ f.range:ℂ) by simpa only [pow_two] using ht).symm

/-- The trace-zero part of a nontrivial matrix corner has dimension
one less than the square of the projecting rank. -/
theorem matrixCorner_traceZero_finrank (P : A) (hP : P*P=P) (b : ℕ) (hb : 0 < b)
    (htr : P.trace=(b:ℂ)) :
    finrank ℂ (↥((matrixSandwich P P).range ⊓ (Matrix.traceLinearMap ι ℂ ℂ).ker))=b^2-1 := by
  let C := (matrixSandwich P P).range
  let f := Matrix.traceLinearMap ι ℂ ℂ
  let g := f.comp C.subtype
  have hPm : P ∈ C := (matrixCorner_mem_iff P P hP).mpr ⟨hP,hP⟩
  have hg : Function.Surjective g := by
    intro a
    let w : C := ⟨P,hPm⟩
    refine ⟨(a/(b:ℂ)) • w,?_⟩
    rw [map_smul]
    change (a/(b:ℂ))*P.trace=a
    rw [htr,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne.symm)]
  let φ := C.subtype.comp g.ker.subtype
  have hφi : Function.Injective φ := Subtype.val_injective.comp Subtype.val_injective
  have hφ : φ.range=C ⊓ f.ker := by
    ext M
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u.val.property,u.property⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨⟨M,h₁⟩,h₂⟩,rfl⟩
  have hd := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg,finrank_top,finrank_self,
    show finrank ℂ C=b^2 from matrixCorner_finrank P hP b htr] at hd
  change finrank ℂ (↥(C ⊓ f.ker))=b^2-1
  rw [←hφ,LinearMap.finrank_range_of_inj hφi]
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
