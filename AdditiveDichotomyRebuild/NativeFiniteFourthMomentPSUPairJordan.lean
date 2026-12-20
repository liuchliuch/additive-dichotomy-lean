import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUWeilLocal

/-! The Jordan product of a nonorthogonal pair is determined by the
three transvections once their two trace values are fixed. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The six-term symmetrizer is an idempotent for the two-generator
involution presentation with cubic product. -/
theorem pair_symmetrizer_idempotent (T U : Matrix ι ι ℂ) (hT : T*T=1) (hU : U*U=1)
    (hC : (T*U)^3=1) :
    let S := (1:Matrix ι ι ℂ)+T+U+T*U+U*T+T*U*T
    let P := (1/6:ℂ) • S
    P*P=P := by
  let S := (1:Matrix ι ι ℂ)+T+U+T*U+U*T+T*U*T
  have hright : (T*U)*(U*T)=1 := by rw [Matrix.mul_assoc,←Matrix.mul_assoc U U T,hU,
    Matrix.one_mul,hT]
  have hsq : (T*U)^2=U*T := by
    calc
      (T*U)^2 = (T*U)^2*((T*U)*(U*T)) := by rw [hright,Matrix.mul_one]
      _ = ((T*U)^2*(T*U))*(U*T) := (Matrix.mul_assoc _ _ _).symm
      _ = (T*U)^3*(U*T) := by rw [← pow_succ]
      _ = U*T := by rw [hC,Matrix.one_mul]
  have hb : U*T*U = T*U*T := by
    have he := congrArg (fun M : Matrix ι ι ℂ => M*U) hsq
    simpa only [pow_two,Matrix.mul_assoc,hU,Matrix.mul_one] using he.symm
  have hlong : T*U*T*T=T*U := by
    rw [Matrix.mul_assoc (T*U),hT,Matrix.mul_one]
  have hTS : T*S=S := by
    simp only [S,Matrix.mul_add,Matrix.mul_one,←Matrix.mul_assoc,hT,Matrix.one_mul]
    abel
  have hUS : U*S=S := by
    simp only [S,Matrix.mul_add,Matrix.mul_one,←Matrix.mul_assoc,hU,Matrix.one_mul,hlong,hb]
    abel
  have hSS : S*S = (6:ℂ) • S := by
    change ((1:Matrix ι ι ℂ)+T+U+T*U+U*T+T*U*T)*S = _
    simp only [Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,hTS,hUS]
    module
  change ((1/6:ℂ) • S)*((1/6:ℂ) • S)=(1/6:ℂ) • S
  rw [Matrix.smul_mul,Matrix.mul_smul,hSS,smul_smul,smul_smul]
  congr 1
  norm_num

/-- The trace gives zero rank for the symmetrizer and therefore yields
the Jordan relation with the third transvection in the generated triple. -/
theorem unitary_pair_jordan_of_traces
    (T U : Matrix ι ι ℂ) (hT : T*T=1) (hU : U*U=1) (hC : (T*U)^3=1) (a : ℂ)
    (htrT : T.trace=(Fintype.card ι:ℂ)-2*a)
    (htrU : U.trace=(Fintype.card ι:ℂ)-2*a)
    (htrTU : (T*U).trace=3*a-2*(Fintype.card ι:ℂ)) :
    T*U+U*T = -(1:Matrix ι ι ℂ)-T-U-T*U*T := by
  let S := (1:Matrix ι ι ℂ)+T+U+T*U+U*T+T*U*T
  let P := (1/6:ℂ) • S
  have hb : (T*U*T).trace=U.trace := by
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,hT,Matrix.one_mul]
  have hS : S.trace=0 := by
    simp only [S,Matrix.trace_add,Matrix.trace_one,hb,Matrix.trace_mul_comm U T]
    linear_combination htrT + 2*htrU + 2*htrTU
  have hP : P.trace=0 := by rw [show P=(1/6:ℂ) • S from rfl,Matrix.trace_smul,hS,smul_zero]
  let Q := Matrix.toLin' P
  have hQ : IsIdempotentElem Q := by
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = Matrix.toLin' P
    rw [←Matrix.toLin'_mul]
    exact congrArg Matrix.toLin' (pair_symmetrizer_idempotent T U hT hU hC)
  have hdim := ((LinearMap.isProj_range_iff_isIdempotentElem Q).mpr hQ).trace
  rw [show LinearMap.trace ℂ (ι → ℂ) Q = P.trace from Matrix.trace_toLin'_eq P,hP] at hdim
  have hbot : LinearMap.range Q = ⊥ := Submodule.finrank_eq_zero.mp (by exact_mod_cast hdim.symm)
  have hz : P=0 := Matrix.toLin'.injective (by rw [map_zero]; exact LinearMap.range_eq_bot.mp hbot)
  have hS₀ : S=0 := (smul_eq_zero.mp (show (1/6:ℂ) • S=0 from hz)).resolve_left (by norm_num)
  change (1:Matrix ι ι ℂ)+T+U+T*U+U*T+T*U*T = 0 at hS₀
  linear_combination (norm := abel) hS₀

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
