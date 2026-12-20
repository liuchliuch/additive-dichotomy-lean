import AdditiveDichotomyRebuild.NativeFiniteUnaryAlgebraicPhysicalAxes
import AdditiveDichotomyRebuild.NativeCyclicWeilCanonicalCubic
import AdditiveDichotomyRebuild.NativeCyclicChargeNormalizerCollective

/-! The actual cyclic residual symmetry can be placed at the canonical
cubic Clifford by a single algebraic unary change of basis. -/
namespace AdditiveDichotomyRebuild.NativeFiniteUnaryAlgebraicCubicFrame

open GateSemantics CommonUnaryFrame UnarySymmetryGroups UnaryCharacterExactification
open ProjectiveTower hiding projectivize projectivize_eq_one_iff
open NativeFiniteUnaryAlgebraicPhysicalAxes NativeFiniteUnaryLift
open NativeAlgebraicCliffordFramePair NativeCyclicChargeNormalizer
open CollectiveConservation
open OneSitePauliAlgebra hiding UnaryMatrix matrix matrix_mul matrix_one
open NativeFrameTowerTransport TensorSquareReduction

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem trace_eq_neg_one_of_cubic {U : GateSemantics.UnaryMatrix}
    (hdet : U.det = 1) (h₃ : U^3 = 1)
    (hne : ∀ z : ℂ, U ≠ z • 1) : Matrix.trace U = -1 := by
  let t := Matrix.trace U
  have hCH : U^2 = t • U - 1 := by
    simpa only [hdet,one_smul,t] using unary_cayley_hamilton U
  have he : (t^2 - 1) • U = (1+t) • (1 : GateSemantics.UnaryMatrix) := by
    calc
      _ = U^3 + t • 1 := by
        rw [pow_succ U 2,hCH,sub_mul,smul_mul_assoc,one_mul,←pow_two U,hCH,
          smul_sub,smul_smul,sub_smul,one_smul,pow_two t]
        abel
      _ = _ := by rw [h₃,add_smul,one_smul]
  have hzero : t^2 - 1 = 0 := by
    by_contra hc
    apply hne ((t^2-1)⁻¹*(1+t))
    have h := congrArg (fun X : GateSemantics.UnaryMatrix => (t^2-1)⁻¹ • X) he
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using h
  have ht := (smul_left_injective ℂ (one_ne_zero : (1 : GateSemantics.UnaryMatrix) ≠ 0))
    (show (1+t) • (1 : GateSemantics.UnaryMatrix) = (0 : ℂ) • 1 by rw [← he,hzero,zero_smul,zero_smul])
  exact eq_neg_of_add_eq_zero_right ht

private def rootThreeI : ℂ := Complex.I * (Real.sqrt 3 : ℂ)

private theorem rootThreeI_square : rootThreeI * rootThreeI = -3 := by
  have hs : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  change (Complex.I * (Real.sqrt 3 : ℂ)) * (Complex.I * (Real.sqrt 3 : ℂ)) = -3
  rw [← pow_two,mul_pow,Complex.I_sq,hs]
  ring

private theorem rootThreeI_ne_zero : rootThreeI ≠ 0 := by
  intro h
  have hbad := rootThreeI_square
  rw [h,zero_mul] at hbad
  norm_num at hbad

private theorem star_rootThreeI : star rootThreeI = -rootThreeI := by
  simp [rootThreeI,Complex.star_def,Complex.conj_I]

private def cubicAxis (U : GateSemantics.UnaryMatrix) : GateSemantics.UnaryMatrix :=
  rootThreeI⁻¹ • ((2:ℂ) • U + 1)

private theorem cubicAxis_isUnaryAxis {U : GateSemantics.UnaryMatrix}
    (hu : IsUnitary U) (hdet : U.det = 1) (htr : Matrix.trace U = -1) : IsUnaryAxis (cubicAxis U) := by
  have hCH : U*U = -U-1 := by
    simpa only [pow_two,htr,hdet,neg_one_smul,one_smul] using unary_cayley_hamilton U
  have hUI : U * (-U-1) = 1 := by rw [mul_sub,mul_neg,mul_one,hCH]; abel
  have hAdj : U.conjTranspose = -U-1 := by
    calc
      _ = U.conjTranspose*(U*(-U-1)) := by rw [hUI,mul_one]
      _ = _ := by rw [← mul_assoc,hu.1,one_mul]
  let X := (2:ℂ) • U + 1
  have hXAdj : X.conjTranspose = -X := by
    dsimp [X]
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hAdj,Matrix.conjTranspose_one]
    simp only [star_ofNat,smul_sub,smul_neg,neg_add_rev,two_smul]
    abel
  have hXX : X*X = (-3:ℂ) • (1 : GateSemantics.UnaryMatrix) := by
    dsimp [X]
    rw [add_mul,mul_add,mul_add,smul_mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      mul_one,one_mul,one_mul,hCH, smul_sub,smul_neg]
    module
  refine ⟨?_,?_,?_⟩
  · change (rootThreeI⁻¹ • X).conjTranspose = rootThreeI⁻¹ • X
    rw [Matrix.conjTranspose_smul,star_inv₀,star_rootThreeI,inv_neg,hXAdj,neg_smul,smul_neg,neg_neg]
  · change Matrix.trace (rootThreeI⁻¹ • X) = 0
    rw [Matrix.trace_smul]
    have hX0 : Matrix.trace X = 0 := by simp [X,Matrix.trace_add,Matrix.trace_smul,htr,Bit]
    rw [hX0,smul_zero]
  · change (rootThreeI⁻¹ • X)*(rootThreeI⁻¹ • X) = 1
    have hc : rootThreeI⁻¹*rootThreeI⁻¹*(-3) = 1 := by
      rw [← rootThreeI_square]
      field_simp [rootThreeI_ne_zero]
    rw [smul_mul_smul_comm,hXX,smul_smul,hc,one_smul]

private theorem cubicAxis_algebraic {U : GateSemantics.UnaryMatrix} (hU : AlgebraicMatrix U) :
    AlgebraicMatrix (cubicAxis U) := by
  have h3 : IsAlgebraic ℚ (3:ℝ) := by
    simpa only [show ((1:ℝ)+1+1)=3 by norm_num] using
      ((isAlgebraic_one.add isAlgebraic_one).add isAlgebraic_one : IsAlgebraic ℚ ((1:ℝ)+1+1))
  have hS := (algebraic_ofReal_iff _).mpr (algebraic_sqrt h3 (by norm_num))
  have hL : IsAlgebraic ℚ rootThreeI := CollectiveConservation.algebraic_I.mul hS
  have h2 : IsAlgebraic ℚ (2:ℂ) := by
    simpa only [one_add_one_eq_two] using (isAlgebraic_one.add isAlgebraic_one : IsAlgebraic ℚ ((1:ℂ)+1))
  intro i j
  exact hL.inv.mul ((h2.mul (hU i j)).add
    (by by_cases he : i = j <;> simp [Matrix.one_apply,he,isAlgebraic_one,isAlgebraic_zero]))

private theorem canonicalCubicUnary_algebraic : AlgebraicMatrix canonicalCubicUnary := by
  intro i j
  have hi := CollectiveConservation.algebraic_I
  have h2 : IsAlgebraic ℚ (2:ℂ) := by
    simpa only [one_add_one_eq_two] using (isAlgebraic_one.add isAlgebraic_one : IsAlgebraic ℚ ((1:ℂ)+1))
  fin_cases i <;> fin_cases j
  · change IsAlgebraic ℚ ((-1-Complex.I)/2)
    simpa only [div_eq_mul_inv] using (isAlgebraic_one.neg.sub hi).mul h2.inv
  · change IsAlgebraic ℚ ((-1-Complex.I)/2)
    simpa only [div_eq_mul_inv] using (isAlgebraic_one.neg.sub hi).mul h2.inv
  · change IsAlgebraic ℚ ((1-Complex.I)/2)
    simpa only [div_eq_mul_inv] using (isAlgebraic_one.sub hi).mul h2.inv
  · change IsAlgebraic ℚ ((-1+Complex.I)/2)
    simpa only [div_eq_mul_inv] using (isAlgebraic_one.neg.add hi).mul h2.inv

/-- An algebraic determinant-one cubic of trace minus one is conjugate
to the canonical Pauli-cycle matrix by an algebraic ordinary frame. -/
theorem exists_algebraic_cubic_frame {U : GateSemantics.UnaryMatrix}
    (hU : IsUnitary U) (hdet : U.det = 1) (htr : Matrix.trace U = -1)
    (ha : AlgebraicMatrix U) :
    ∃ W : UnaryFrame, AlgebraicFrame W ∧ unaryConj W U = canonicalCubicUnary := by
  obtain ⟨X,hX,hx⟩ := exists_algebraic_axis_matrix_frame (cubicAxis_isUnaryAxis hU hdet htr)
    (cubicAxis_algebraic ha)
  obtain ⟨Y,hY,hy⟩ := exists_algebraic_axis_matrix_frame
    (cubicAxis_isUnaryAxis canonicalCubicUnary_unitary canonicalCubicUnary_det canonicalCubicUnary_trace)
    (cubicAxis_algebraic canonicalCubicUnary_algebraic)
  let Y' : UnaryFrame := ⟨Y.matrix.conjTranspose,TensorFrameReflection.conjTranspose_isUnitary Y.unitary⟩
  let W := composeFrame X Y'
  have hw : unaryConj W (cubicAxis U) = cubicAxis canonicalCubicUnary := by
    change (X.matrix*Y.matrix.conjTranspose).conjTranspose*cubicAxis U*
      (X.matrix*Y.matrix.conjTranspose) = _
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    have hp : Y.matrix*pauliZ*Y.matrix.conjTranspose = cubicAxis canonicalCubicUnary := by
      rw [← hy]
      change Y.matrix*(Y.matrix.conjTranspose*cubicAxis canonicalCubicUnary*Y.matrix)*
        Y.matrix.conjTranspose = _
      simp only [← mul_assoc,Y.unitary.2,one_mul]
      rw [mul_assoc,Y.unitary.2,mul_one]
    rw [← hp,← hx]
    simp only [unaryConj,Matrix.mul_assoc]
  have hY' : AlgebraicFrame Y' := by
    change AlgebraicMatrix Y.matrix.conjTranspose
    exact algebraic_conjTranspose hY
  refine ⟨W,algebraic_composeFrame hX hY',?_⟩
  have he : rootThreeI⁻¹ • ((2:ℂ) • unaryConj W U + 1) =
      rootThreeI⁻¹ • ((2:ℂ) • canonicalCubicUnary + 1) := by
    simpa only [cubicAxis,unaryConj_smul,unaryConj_add,unaryConj_one] using hw
  exact (smul_right_injective GateSemantics.UnaryMatrix (by norm_num : (2:ℂ) ≠ 0))
    (add_right_cancel ((smul_right_injective GateSemantics.UnaryMatrix
      (inv_ne_zero rootThreeI_ne_zero)) he))

def canonicalCubicFrame : UnaryFrame := ⟨canonicalCubicUnary,canonicalCubicUnary_unitary⟩

/-- Put the actual residual cyclic group at the canonical cubic Clifford
in one algebraic frame on the original library. -/
theorem exists_algebraic_physical_frame_of_residual_c3 (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (he : HasExactUnaryCharacters G) (e : K G ≃* Multiplicative (ZMod 3)) :
    ∃ W : UnaryFrame, AlgebraicFrame W ∧
      (K G).map (inUnaryFrameProjective W).toMonoidHom =
        Subgroup.closure ({projectivize (ofFrame canonicalCubicFrame)} : Set PU2) := by
  let a := e.symm (Multiplicative.ofAdd (1 : ZMod 3))
  have ha₃ : a^3 = 1 := by
    apply e.injective
    rw [map_pow,map_one,MulEquiv.apply_symm_apply]
    decide
  have ha : a.val ≠ 1 := by
    intro h
    have hA : a = 1 := Subtype.ext h
    have he' := congrArg e hA
    have hea : e a = Multiplicative.ofAdd (1 : ZMod 3) := e.apply_symm_apply _
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1)
      (hea.symm.trans (he'.trans e.map_one))
  obtain ⟨b,hb⟩ := actual_lift_of_K he a
  have hb₃ : projectivize (b.val^3) = 1 := by
    rw [map_pow,hb]
    exact congrArg Subtype.val ha₃
  obtain ⟨z,hz⟩ := (projectivize_eq_one_iff _).mp hb₃
  have hPow : matrix (b.val^3) = (matrix b.val)^3 := by simp [pow_succ,matrix_mul,matrix_one]
  have hdet : (matrix b.val).det = 1 := b.property.1
  have hsign : z*z = 1 := by
    have h := congrArg Matrix.det (hPow.symm.trans hz)
    simpa only [Matrix.det_pow,Matrix.det_smul, Matrix.det_one, hdet, one_pow,mul_one,
      show Fintype.card Bit = 2 by decide,pow_two] using h.symm
  have hz₀ : z ≠ 0 := fun h => by simp [h] at hsign
  let U := z • matrix b.val
  have hUdet : U.det = 1 := by
    rw [Matrix.det_smul,show Fintype.card Bit = 2 by decide,pow_two,hsign,hdet,one_mul]
  have hUcube : U^3 = 1 := by
    rw [smul_pow,hPow.symm.trans hz,smul_smul,← pow_succ,show (3:ℕ)+1=2*2 by decide,pow_mul,
      pow_two z,hsign,one_pow,one_smul]
  have hUnsc (c : ℂ) (h : U = c • 1) : False := by
    have h' := congrArg (fun M : GateSemantics.UnaryMatrix => z⁻¹ • M) h
    simp only [U,smul_smul,inv_mul_cancel₀ hz₀,one_smul] at h'
    apply ha
    rw [← hb]
    exact (projectivize_eq_one_iff _).mpr ⟨_,h'⟩
  have hSign := mul_self_eq_one_iff.mp hsign
  have hU : IsUnitary U := by
    rcases hSign with rfl | rfl
    · simpa only [U,one_smul] using matrix_unitary b.val
    · constructor <;> simp only [U,neg_one_smul,Matrix.conjTranspose_neg,neg_mul_neg]
      · exact (matrix_unitary b.val).1
      · exact (matrix_unitary b.val).2
  have hzAlg : IsAlgebraic ℚ z := by
    rcases hSign with rfl | rfl
    · exact isAlgebraic_one
    · exact isAlgebraic_one.neg
  have hAlg : AlgebraicMatrix U := fun i j => hzAlg.mul (NativeFiniteUnaryLift.lift_entries_algebraic hf hm he b i j)
  obtain ⟨W,hW,hw⟩ := exists_algebraic_cubic_frame hU hUdet
    (trace_eq_neg_one_of_cubic hUdet hUcube hUnsc) hAlg
  let f := (inUnaryFrameProjective W).toMonoidHom
  let D := projectivize (ofFrame canonicalCubicFrame)
  have hD : f a.val = D := by
    rw [← hb]
    exact inUnaryFrameProjective_smul hz₀ hw
  have hgen (x : K G) : x = 1 ∨ x = a ∨ x = a^2 := by
    have hx : ∀ y : Multiplicative (ZMod 3), y = 1 ∨ y = Multiplicative.ofAdd 1 ∨
        y = (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3))^2 := by decide
    rcases hx (e x) with h | h | h
    · exact Or.inl (e.injective (h.trans e.map_one.symm))
    · exact Or.inr (Or.inl (e.injective (h.trans (e.apply_symm_apply _).symm)))
    · exact Or.inr (Or.inr (e.injective (by rw [map_pow,e.apply_symm_apply]; exact h)))
  refine ⟨W,hW,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rcases hgen ⟨x,hx⟩ with h | h | h
    · rw [show x = 1 from congrArg Subtype.val h,map_one]
      exact Subgroup.one_mem _
    · rw [show x = a.val from congrArg Subtype.val h,hD]
      exact Subgroup.subset_closure (Set.mem_singleton _)
    · rw [show x = a.val^2 from congrArg Subtype.val h,map_pow,hD]
      exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) 2
  · apply (Subgroup.closure_le _).mpr
    intro y hy
    obtain rfl : y = D := Set.mem_singleton_iff.mp hy
    exact ⟨a.val,a.property,hD⟩

/-- The physical cubic matrix has the two nontrivial cubic eigenvalues
in an actual unary frame. -/
theorem exists_canonicalCubic_charge_frame :
    ∃ (V : UnaryFrame) (a : ℂ), a ≠ 0 ∧ IsPrimitiveRoot a 3 ∧
      unaryConj V canonicalCubicUnary = unaryCharge a a := by
  let z := rootThreeI
  let a : ℂ := (z-1)/2
  have hz : z^2 = -3 := by simpa only [pow_two] using rootThreeI_square
  have hpoly : a^2+a+1 = 0 := by dsimp [a]; linear_combination hz/4
  have ha₃ : a^3 = 1 := by linear_combination (a-1)*hpoly
  have ha₀ : a ≠ 0 := fun h => by rw [h] at ha₃; norm_num at ha₃
  have ha₁ : a ≠ 1 := fun h => by rw [h] at hpoly; norm_num at hpoly
  have ha₂ : a^2 ≠ 1 := by
    intro h
    have he : a^3 = a := by rw [pow_succ,h,one_mul]
    exact ha₁ (he.symm.trans ha₃)
  have hprim : IsPrimitiveRoot a 3 := by
    apply IsPrimitiveRoot.mk_of_lt a (by decide) ha₃
    intro l hl hl3
    interval_cases l
    · simpa only [pow_one] using ha₁
    · exact ha₂
  obtain ⟨V,_,hV⟩ := exists_algebraic_axis_matrix_frame
    (cubicAxis_isUnaryAxis canonicalCubicUnary_unitary canonicalCubicUnary_det canonicalCubicUnary_trace)
    (cubicAxis_algebraic canonicalCubicUnary_algebraic)
  have hTwice : (2:ℂ) • unaryConj V canonicalCubicUnary + 1 = z • pauliZ := by
    have he : z⁻¹ • ((2:ℂ) • unaryConj V canonicalCubicUnary + 1) = pauliZ := by
      simpa only [cubicAxis,z,unaryConj_smul,unaryConj_add,unaryConj_one] using hV
    have he' := congrArg (fun X : GateSemantics.UnaryMatrix => z • X) he
    simpa only [smul_smul,mul_inv_cancel₀ (show z ≠ 0 from rootThreeI_ne_zero),one_smul] using he'
  refine ⟨V,a,ha₀,hprim,?_⟩
  apply (smul_right_injective GateSemantics.UnaryMatrix (by norm_num : (2:ℂ) ≠ 0))
  apply add_right_cancel (b := (1 : UnaryMatrix))
  rw [hTwice]
  have haNeg : a^2 = (-z-1)/2 := by dsimp [a] at hpoly ⊢; linear_combination hpoly
  have haMul : a*a = (-z-1)/2 := by simpa only [pow_two] using haNeg
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unaryCharge,pauliZ,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,haMul] <;>
    (try dsimp [a]) <;> ring

end
end AdditiveDichotomyRebuild.NativeFiniteUnaryAlgebraicCubicFrame
