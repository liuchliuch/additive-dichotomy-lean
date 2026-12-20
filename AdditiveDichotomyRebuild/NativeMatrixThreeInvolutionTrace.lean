import AdditiveDichotomyRebuild.NativeFiniteFourthMomentExtraspecialInvolutionSpace
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryOppositionComplement

/-! The trace of the common positive projector gives an integral
congruence for the product of three commuting involutions. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix Module

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem commute_axialPositiveProjector {A B : Matrix ι ι ℂ} (h : Commute A B) :
    Commute (axialPositiveProjector A) (axialPositiveProjector B) := by
  have h₁ : Commute (1+A) (1+B) :=
    (Commute.one_left (1+B)).add_left ((Commute.one_right A).add_right h)
  change ((1/2:ℂ) • (1+A))*((1/2:ℂ) • (1+B)) =
    ((1/2:ℂ) • (1+B))*((1/2:ℂ) • (1+A))
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  rw [h₁.eq]

private theorem trace_eq_int_of_matrix_involution (A : Matrix ι ι ℂ) (hA : A^2 = 1) :
    ∃ χ : ℤ, A.trace = (χ:ℂ) := by
  have hlin : A.toLin'^2 = 1 := by
    rw [pow_two]
    change A.toLin' ∘ₗ A.toLin' = 1
    rw [← Matrix.toLin'_mul, ← pow_two, hA, Matrix.toLin'_one,Module.End.one_eq_id]
  have ht := trace_sub_twice_finrank_negative hlin
  rw [Matrix.trace_toLin'_eq, Module.finrank_fintype_fun_eq_card] at ht
  let b := finrank ℂ (Module.End.eigenspace A.toLin' (-1))
  refine ⟨(Fintype.card ι:ℤ)-2*(b:ℤ), ?_⟩
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, b] using ht

/-- The common positive eigenspace has dimension (e). The seven
nonidentity traces and the original degree sum to (8e). -/
theorem three_commuting_involution_trace
    (A B C : Matrix ι ι ℂ)
    (hA : A^2=1) (hB : B^2=1) (hC : C^2=1)
    (hAB : Commute A B) (hAC : Commute A C) (hBC : Commute B C) :
    ∃ (χ : ℤ) (e : ℕ), (A*B*C).trace=(χ:ℂ) ∧
      (Fintype.card ι:ℂ)+A.trace+B.trace+C.trace+(A*B).trace+(A*C).trace+(B*C).trace
        +(χ:ℂ)=8*(e:ℂ) := by
  have hABC : (A*B*C)^2=1 := by
    rw [(hAC.mul_left hBC).mul_pow, hAB.mul_pow, hA, hB, hC, one_mul, one_mul]
  obtain ⟨χ, hχ⟩ := trace_eq_int_of_matrix_involution (A*B*C) hABC
  let P := axialPositiveProjector A * axialPositiveProjector B * axialPositiveProjector C
  have hPA : IsIdempotentElem (axialPositiveProjector A) :=
    axialPositiveProjector_idempotent A (by simpa only [pow_two] using hA)
  have hPB : IsIdempotentElem (axialPositiveProjector B) :=
    axialPositiveProjector_idempotent B (by simpa only [pow_two] using hB)
  have hPC : IsIdempotentElem (axialPositiveProjector C) :=
    axialPositiveProjector_idempotent C (by simpa only [pow_two] using hC)
  have hc := (commute_axialPositiveProjector hAC).mul_left (commute_axialPositiveProjector hBC)
  have hP : IsIdempotentElem P := IsIdempotentElem.mul_of_commute hc
    (IsIdempotentElem.mul_of_commute (commute_axialPositiveProjector hAB) hPA hPB) hPC
  have hlin : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hP.eq]
  let e := finrank ℂ (LinearMap.range P.toLin')
  have ht : P.trace = (e:ℂ) := by
    simpa only [Matrix.trace_toLin'_eq] using
      ((LinearMap.isProj_range_iff_isIdempotentElem P.toLin').mpr hlin).trace
  refine ⟨χ, e, hχ, ?_⟩
  have hp : P=(1/8:ℂ) • (1+A+B+C+A*B+A*C+B*C+A*B*C) := by
    calc
      P = (1/8:ℂ) • ((1+A)*(1+B)*(1+C)) := by
        dsimp only [P, axialPositiveProjector]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] <;> norm_num
      _ = _ := by
        congr 1
        noncomm_ring
  rw [hp] at ht
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, smul_eq_mul, hχ] at ht
  linear_combination 8*ht

/-- A residue of (2) or (6) modulo (8) distinguishes the two
possible signs of an integer of known square. -/
theorem int_eq_of_sq_eq_of_mod_eight_two_or_six {u v : ℤ}
    (hsq : u^2=v^2) (hmod : u%8=v%8) (hres : u%8=2 ∨ u%8=6) :
    u=v := by
  have hzero : (u-v)*(u+v)=0 := by nlinarith only [hsq]
  rcases mul_eq_zero.mp hzero with h | h
  · omega
  · rcases hres with h₂ | h₆ <;> omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
