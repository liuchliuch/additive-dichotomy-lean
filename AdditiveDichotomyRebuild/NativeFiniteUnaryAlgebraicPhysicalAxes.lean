import AdditiveDichotomyRebuild.NativeAlgebraicCliffordFramePair
import AdditiveDichotomyRebuild.NativeFiniteUnaryLift
import AdditiveDichotomyRebuild.NativeFiniteUnaryLiftAlgebraic
import AdditiveDichotomyRebuild.NativeParityCrossSource
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The actual special-unitary lifts of unary projective involutions
give physical Pauli axes in a single algebraic frame. -/
namespace AdditiveDichotomyRebuild.NativeFiniteUnaryAlgebraicPhysicalAxes

open GateSemantics UnarySymmetryGroups UnaryCharacterExactification CommonUnaryFrame TensorSquareReduction
open NativeFiniteUnaryLift NativeAlgebraicCliffordFramePair NativeFrameTowerTransport
open OneSitePauliAlgebra hiding UnaryMatrix matrix matrix_mul
open NativePauliEvenToUnary (physicalZFrame)
open CollectiveConservation (AlgebraicMatrix)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem unary_cayley_hamilton (A : UnaryMatrix) :
    A ^ 2 = Matrix.trace A • A - A.det • 1 := by
  have h := Matrix.aeval_self_charpoly A
  rw [Matrix.charpoly_fin_two] at h
  simp only [map_add,map_sub,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] at h
  have he := eq_neg_of_add_eq_zero_left h
  calc
    A^2 = (A^2-Matrix.trace A • A)+Matrix.trace A • A := (sub_add_cancel _ _).symm
    _ = Matrix.trace A • A-A.det • 1 := by rw [he]; abel

private theorem unary_su2_trace_zero_and_square (A : U2) (hDet : (matrix A).det = 1)
    (h₀ : projectivize A ≠ 1) (h₂ : (projectivize A)^2 = 1) :
    Matrix.trace (matrix A) = 0 ∧ (matrix A)^2 = -1 := by
  have hscalar : projectivize (A^2) = 1 := by rwa [map_pow]
  obtain ⟨z,hz⟩ := (projectivize_eq_one_iff (A^2)).mp hscalar
  have hz' : (matrix A)^2 = z • (1 : UnaryMatrix) := by
    simpa only [pow_two,matrix_mul] using hz
  have hCH := unary_cayley_hamilton (matrix A)
  rw [hDet,one_smul] at hCH
  have ht : Matrix.trace (matrix A) = 0 := by
    by_contra ht
    have he : Matrix.trace (matrix A) • matrix A = (z+1) • (1 : UnaryMatrix) := by
      have hh := hCH
      rw [hz'] at hh
      rw [add_smul,one_smul]
      exact (eq_sub_iff_add_eq.mp hh).symm
    apply h₀
    apply (projectivize_eq_one_iff A).mpr
    refine ⟨(Matrix.trace (matrix A))⁻¹*(z+1),?_⟩
    have h := congrArg (fun T : UnaryMatrix => (Matrix.trace (matrix A))⁻¹ • T) he
    simpa only [smul_smul,inv_mul_cancel₀ ht,one_smul] using h
  exact ⟨ht,by simpa only [ht,zero_smul,zero_sub] using hCH⟩

/-- Multiplication by i identifies a nonscalar determinant-one lift of
a projective involution with its actual traceless Hermitian axis. -/
theorem isUnaryAxis_of_su2_projective_involution (A : U2) (hDet : (matrix A).det = 1)
    (h₀ : projectivize A ≠ 1) (h₂ : (projectivize A)^2 = 1) :
    IsUnaryAxis (Complex.I • matrix A) := by
  obtain ⟨ht,hSq⟩ := unary_su2_trace_zero_and_square A hDet h₀ h₂
  have hAdj : (matrix A).conjTranspose = -matrix A := by
    have hProd : matrix A * (-matrix A) = 1 := by
      rw [mul_neg,← pow_two,hSq,neg_neg]
    calc
      (matrix A).conjTranspose = (matrix A).conjTranspose*1 := (mul_one _).symm
      _ = (matrix A).conjTranspose*(matrix A*(-matrix A)) := by rw [hProd]
      _ = -matrix A := by rw [← mul_assoc,(matrix_unitary A).1,one_mul]
  refine ⟨?_,?_,?_⟩
  · change (Complex.I • matrix A).conjTranspose = _
    rw [Matrix.conjTranspose_smul,hAdj]
    simp [Complex.star_def,Complex.conj_I]
  · rw [Matrix.trace_smul,ht,smul_zero]
  · rw [smul_mul_smul_comm,Complex.I_mul_I,← pow_two,hSq,neg_one_smul,neg_neg]

private theorem algebraic_iAxis (A : U2) (h : AlgebraicMatrix (matrix A)) :
    AlgebraicMatrix (Complex.I • matrix A) :=
  fun i j => CollectiveConservation.algebraic_I.mul (h i j)

/-- Physical Pauli X as a literal unary unitary. -/
def physicalXFrame : UnaryFrame where
  matrix := pauliX
  unitary := by
    have hAdj : pauliX.conjTranspose = pauliX :=
      PauliSamplingCoordinates.unaryPauli_hermitian (1 : Fin 4)
    have hSq : pauliX * pauliX = 1 :=
      PauliSamplingCoordinates.unaryPauli_square (1 : Fin 4)
    exact ⟨by rw [hAdj,hSq],by rw [hAdj,hSq]⟩

/-- On the actual ambient unary quotient, frame transport is inner
conjugation by the inverse projective frame. -/
def inUnaryFrameProjective (V : UnaryFrame) : MulAut PU2 :=
  MulAut.conj ((projectivize (ofFrame V))⁻¹)

/-- Membership in the literal physical Z subgroup, in the form used by
the one-axis block argument. -/
theorem mem_physicalZ_closure_iff (q : PU2) :
    q ∈ Subgroup.closure ({projectivize (ofFrame physicalZFrame)} : Set PU2) ↔
      q = 1 ∨ q = projectivize (ofFrame physicalZFrame) := by
  let z := projectivize (ofFrame physicalZFrame)
  have hU : ofFrame physicalZFrame * ofFrame physicalZFrame = 1 := by
    apply U2.ext
    rw [matrix_mul,matrix_ofFrame,UnarySymmetryGroups.matrix_one]
    exact PauliSamplingCoordinates.unaryPauli_square 3
  have hz : z*z=1 := by
    change projectivize (ofFrame physicalZFrame)*projectivize (ofFrame physicalZFrame)=1
    rw [← map_mul,hU,map_one]
  have hzInv : z⁻¹=z := by
    calc
      z⁻¹ = z⁻¹*(z*z) := by rw [hz,mul_one]
      _ = z := by group
  let S : Subgroup PU2 :=
    { carrier := {a | a=1 ∨ a=z}
      one_mem' := Or.inl rfl
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hz]
      inv_mem' := by rintro a (rfl | rfl) <;> simp [hzInv] }
  constructor
  · intro h
    apply ((Subgroup.closure_le S).mpr ?_ : Subgroup.closure ({z} : Set PU2) ≤ S) h
    intro a ha
    exact Or.inr (Set.mem_singleton_iff.mp ha)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_singleton _)

theorem inUnaryFrameProjective_smul {V W : UnaryFrame} {A : U2} {c : ℂ} (hc : c ≠ 0)
    (h : unaryConj V (c • matrix A) = W.matrix) :
    inUnaryFrameProjective V (projectivize A) = projectivize (ofFrame W) := by
  let B : U2 := (ofFrame V)⁻¹*A*ofFrame V
  have hB : matrix B = unaryConj V (matrix A) := by
    change matrix ((ofFrame V)⁻¹*A*ofFrame V) = _
    rw [matrix_mul,matrix_mul,matrix_inv,matrix_ofFrame,unaryConj]
  have he : projectivize B = projectivize (ofFrame W) := by
    apply (projectivize_eq_iff B (ofFrame W)).mpr
    refine ⟨c,hc,?_⟩
    rw [matrix_ofFrame,hB,← unaryConj_smul]
    exact h.symm
  simp only [inUnaryFrameProjective, MulAut.conj_apply, inv_inv]
  simpa only [B, map_mul, map_inv] using he

private theorem inUnaryFrameProjective_axis {V W : UnaryFrame} {A : U2}
    (h : unaryConj V (Complex.I • matrix A) = W.matrix) :
    inUnaryFrameProjective V (projectivize A) = projectivize (ofFrame W) :=
  inUnaryFrameProjective_smul Complex.I_ne_zero h

theorem actual_lift_of_K {G : GateLibrary} (hexact : HasExactUnaryCharacters G)
    (a : K G) : ∃ A : lift G, projectivize A.val = a.val := by
  have ha : a.val ∈ (lift G).map projectivize :=
    (lift_projective_image_K hexact).ge a.property
  obtain ⟨A,hA,h⟩ := Subgroup.mem_map.mp ha
  exact ⟨⟨A,hA⟩,h⟩

private theorem same_projective_axis_of_eq_or_neg (A B : U2)
    (h : Complex.I • matrix B = Complex.I • matrix A ∨
      Complex.I • matrix B = -(Complex.I • matrix A)) : projectivize A = projectivize B := by
  apply (projectivize_eq_iff A B).mpr
  rcases h with h | h
  · refine ⟨1,one_ne_zero,?_⟩
    have he := congrArg (fun T : UnaryMatrix => Complex.I⁻¹ • T) h
    simpa only [smul_smul,inv_mul_cancel₀ Complex.I_ne_zero,one_smul] using he
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
    have he := congrArg (fun T : UnaryMatrix => Complex.I⁻¹ • T) h
    simpa only [smul_neg,smul_smul,inv_mul_cancel₀ Complex.I_ne_zero,one_smul,neg_one_smul] using he

private theorem distinct_projective_involution_axes_anticommute (A B : U2)
    (hda : (matrix A).det = 1) (hdb : (matrix B).det = 1)
    (hA : IsUnaryAxis (Complex.I • matrix A)) (hB : IsUnaryAxis (Complex.I • matrix B))
    (hne : projectivize A ≠ projectivize B)
    (hComm : Commute (projectivize A) (projectivize B)) :
    (Complex.I • matrix A)*(Complex.I • matrix B) +
      (Complex.I • matrix B)*(Complex.I • matrix A) = 0 := by
  have h : projectivize (A*B) = projectivize (B*A) := by simpa only [map_mul] using hComm.eq
  obtain ⟨z,_,hz⟩ := (projectivize_eq_iff (A*B) (B*A)).mp h
  have hz2 : z^2 = 1 := by
    have he := congrArg Matrix.det hz
    simp only [matrix_mul,Matrix.det_smul,Matrix.det_mul,hda,hdb,one_mul,mul_one,
      Bit,Fintype.card_fin] at he
    exact he.symm
  rcases sq_eq_one_iff.mp hz2 with h1 | h1
  · rw [h1,one_smul,matrix_mul,matrix_mul] at hz
    have hAB : (Complex.I • matrix A)*(Complex.I • matrix B) =
        (Complex.I • matrix B)*(Complex.I • matrix A) := by
      simp only [smul_mul_smul_comm,hz]
    exact (hne (same_projective_axis_of_eq_or_neg A B (commuting_unary_axes_eq_or_neg hA hB hAB))).elim
  · rw [h1,neg_one_smul,matrix_mul,matrix_mul] at hz
    simp only [smul_mul_smul_comm,hz,smul_neg,add_neg_cancel]

/-- The actual cyclic order-two unary subgroup becomes exactly the
subgroup generated by physical Z in an algebraic common frame. -/
theorem exists_algebraic_physical_frame_of_actual_c2 (G : GateLibrary)
    (hexact : HasExactUnaryCharacters G) (e : K G ≃* Multiplicative (ZMod 2))
    (hAlg : ∀ A : lift G, AlgebraicMatrix (matrix A.val)) :
    ∃ V : UnaryFrame, AlgebraicFrame V ∧
      (K G).map (inUnaryFrameProjective V).toMonoidHom =
        Subgroup.closure ({projectivize (ofFrame physicalZFrame)} : Set PU2) := by
  let a := e.symm (Multiplicative.ofAdd (1 : ZMod 2))
  have ha0 : a.val ≠ (1 : PU2) := by
    intro h
    have he : a = 1 := Subtype.ext h
    have he' := congrArg e he
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)
      (by simpa only [a,MulEquiv.apply_symm_apply,map_one] using he')
  have ha2 : a.val^2 = 1 := by
    have h : a^2 = 1 := e.injective (by
      simp only [map_pow,map_one,a,MulEquiv.apply_symm_apply] <;> decide)
    exact congrArg Subtype.val h
  obtain ⟨A,hA⟩ := actual_lift_of_K hexact a
  have hAxis := isUnaryAxis_of_su2_projective_involution A.val A.property.1
    (by rw [hA]; exact ha0) (by rw [hA]; exact ha2)
  obtain ⟨V,hV,hZ⟩ := exists_algebraic_axis_matrix_frame hAxis (algebraic_iAxis _ (hAlg A))
  have haZ : inUnaryFrameProjective V a.val = projectivize (ofFrame physicalZFrame) := by
    rw [← hA]
    exact inUnaryFrameProjective_axis (W := physicalZFrame) hZ
  have hEnum (q : K G) : q = 1 ∨ q = a := by
    rcases (show ∀ t : Multiplicative (ZMod 2), t=1 ∨ t=Multiplicative.ofAdd (1 : ZMod 2)
      by decide) (e q) with h | h
    · exact Or.inl (e.injective (by simpa using h))
    · exact Or.inr (e.injective (by simpa only [a,MulEquiv.apply_symm_apply] using h))
  refine ⟨V,hV,le_antisymm ?_ ((Subgroup.closure_le _).2 ?_)⟩
  · rintro _ ⟨r,hr,rfl⟩
    rcases hEnum ⟨r,hr⟩ with he | he
    · rw [show r = 1 from congrArg Subtype.val he,map_one]
      exact Subgroup.one_mem _
    · rw [show r = a.val from congrArg Subtype.val he]
      exact Subgroup.subset_closure (Set.mem_singleton_iff.mpr haZ)
  · intro r hr
    rw [Set.mem_singleton_iff] at hr
    exact ⟨a.val,a.property,haZ.trans hr.symm⟩

/-- Distinct commuting projective involutions in the actual unary
group admit a common algebraic physical Pauli frame. -/
theorem exists_algebraic_physical_frame_of_actual_involutions (G : GateLibrary)
    (hexact : HasExactUnaryCharacters G)
    (hAlg : ∀ A : lift G, AlgebraicMatrix (matrix A.val))
    (a b : K G) (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (ha₂ : a^2 = 1) (hb₂ : b^2 = 1) (hComm : Commute a b) :
    ∃ V : UnaryFrame, AlgebraicFrame V ∧
      inUnaryFrameProjective V a.val = projectivize (ofFrame physicalZFrame) ∧
      inUnaryFrameProjective V b.val = projectivize (ofFrame physicalXFrame) := by
  obtain ⟨A,hA⟩ := actual_lift_of_K hexact a
  obtain ⟨B,hB⟩ := actual_lift_of_K hexact b
  have hAxisA := isUnaryAxis_of_su2_projective_involution A.val A.property.1
    (by rw [hA]; exact fun h => ha (Subtype.ext h))
    (by rw [hA]; exact congrArg Subtype.val ha₂)
  have hAxisB := isUnaryAxis_of_su2_projective_involution B.val B.property.1
    (by rw [hB]; exact fun h => hb (Subtype.ext h))
    (by rw [hB]; exact congrArg Subtype.val hb₂)
  have hAnti := distinct_projective_involution_axes_anticommute A.val B.val
    A.property.1 B.property.1 hAxisA hAxisB
    (by rw [hA,hB]; exact fun h => hab (Subtype.ext h))
    (by rw [hA,hB]; exact congrArg Subtype.val hComm.eq)
  obtain ⟨V,hV,hZ,hX⟩ := exists_algebraic_pair_frame hAxisA hAxisB
    (algebraic_iAxis _ (hAlg A)) (algebraic_iAxis _ (hAlg B)) hAnti
  refine ⟨V,hV,?_,?_⟩
  · rw [← hA]
    exact inUnaryFrameProjective_axis (W := physicalZFrame) hZ
  · rw [← hB]
    exact inUnaryFrameProjective_axis (W := physicalXFrame) hX

/-- The actual Klein four unary subgroup becomes exactly the subgroup
generated by the two physical Pauli axes in an algebraic common frame. -/
theorem exists_algebraic_physical_frame_of_actual_v4 (G : GateLibrary)
    (hexact : HasExactUnaryCharacters G)
    (e : K G ≃* Multiplicative (ZMod 2 × ZMod 2))
    (hAlg : ∀ A : lift G, AlgebraicMatrix (matrix A.val)) :
    ∃ V : UnaryFrame, AlgebraicFrame V ∧
      (K G).map (inUnaryFrameProjective V).toMonoidHom =
        Subgroup.closure ({projectivize (ofFrame physicalZFrame),
          projectivize (ofFrame physicalXFrame)} : Set PU2) := by
  let s : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1,0)
  let t : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0,1)
  let a := e.symm s
  let b := e.symm t
  have hs0 : s ≠ 1 := by
    change Multiplicative.ofAdd ((1,0) : ZMod 2 × ZMod 2) ≠ 1
    decide
  have ht0 : t ≠ 1 := by
    change Multiplicative.ofAdd ((0,1) : ZMod 2 × ZMod 2) ≠ 1
    decide
  have hst : s ≠ t := by
    change Multiplicative.ofAdd ((1,0) : ZMod 2 × ZMod 2) ≠ Multiplicative.ofAdd (0,1)
    decide
  have hnz {r : Multiplicative (ZMod 2 × ZMod 2)} (hr : r ≠ 1) : e.symm r ≠ 1 :=
    fun h => hr (e.symm.injective (h.trans e.symm.map_one.symm))
  have hs2 (r : Multiplicative (ZMod 2 × ZMod 2)) : (e.symm r)^2=1 := by
    rw [← map_pow, (show ∀ r : Multiplicative (ZMod 2 × ZMod 2), r^2=1 by decide) r,map_one]
  have habComm : Commute a b := e.injective (by rw [map_mul,map_mul,mul_comm])
  obtain ⟨V,hV,hza,hxb⟩ := exists_algebraic_physical_frame_of_actual_involutions G hexact hAlg
    a b (hnz hs0) (hnz ht0) (e.symm.injective.ne hst) (hs2 s) (hs2 t) habComm
  let z := projectivize (ofFrame physicalZFrame)
  let x := projectivize (ofFrame physicalXFrame)
  have hEnum (q : K G) : q=1 ∨ q=a ∨ q=b ∨ q=a*b := by
    have hsmall : ∀ u : Multiplicative (ZMod 2 × ZMod 2),
        u=1 ∨ u=s ∨ u=t ∨ u=s*t := by
      dsimp only [s,t]
      decide
    rcases hsmall (e q) with h | h | h | h
    · exact Or.inl (e.injective (by simpa using h))
    · exact Or.inr (Or.inl (e.injective (by simpa only [a,MulEquiv.apply_symm_apply] using h)))
    · exact Or.inr (Or.inr (Or.inl (e.injective (by simpa only [b,MulEquiv.apply_symm_apply] using h))))
    · exact Or.inr (Or.inr (Or.inr (e.injective (by
        simpa only [map_mul,a,b,MulEquiv.apply_symm_apply] using h))))
  have hz : z ∈ Subgroup.closure ({z,x} : Set PU2) := Subgroup.subset_closure (by simp)
  have hx : x ∈ Subgroup.closure ({z,x} : Set PU2) := Subgroup.subset_closure (by simp)
  refine ⟨V,hV,le_antisymm ?_ ((Subgroup.closure_le _).2 ?_)⟩
  · rintro _ ⟨r,hr,rfl⟩
    change inUnaryFrameProjective V r ∈ Subgroup.closure ({z,x} : Set PU2)
    rcases hEnum ⟨r,hr⟩ with he | he | he | he
    · rw [show r=1 from congrArg Subtype.val he,map_one]
      exact Subgroup.one_mem _
    · rw [show r=a.val from congrArg Subtype.val he,hza]
      exact hz
    · rw [show r=b.val from congrArg Subtype.val he,hxb]
      exact hx
    · rw [show r=a.val*b.val from congrArg Subtype.val he,map_mul,hza,hxb]
      exact mul_mem hz hx
  · intro r hr
    change r ∈ ({z,x} : Set PU2) at hr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with h | h
    · exact ⟨a.val,a.property,hza.trans h.symm⟩
    · exact ⟨b.val,b.property,hxb.trans h.symm⟩

/-- The finite residual cyclic branch supplies the algebraic frame
directly from the original library and its actual unary projective group. -/
theorem exists_algebraic_physical_frame_of_residual_c2 (G : GateLibrary)
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (e : K G ≃* Multiplicative (ZMod 2)) :
    ∃ V : UnaryFrame, AlgebraicFrame V ∧
      (K G).map (inUnaryFrameProjective V).toMonoidHom =
        Subgroup.closure ({projectivize (ofFrame physicalZFrame)} : Set PU2) :=
  exists_algebraic_physical_frame_of_actual_c2 G hexact e (lift_entries_algebraic hf hm hexact)

/-- The finite residual Klein-four branch supplies both physical axes
from the actual group without algebraic lift hypotheses. -/
theorem exists_algebraic_physical_frame_of_residual_v4 (G : GateLibrary)
    (hf : ProjectiveTower.AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (e : K G ≃* Multiplicative (ZMod 2 × ZMod 2)) :
    ∃ V : UnaryFrame, AlgebraicFrame V ∧
      (K G).map (inUnaryFrameProjective V).toMonoidHom =
        Subgroup.closure ({projectivize (ofFrame physicalZFrame),
          projectivize (ofFrame physicalXFrame)} : Set PU2) :=
  exists_algebraic_physical_frame_of_actual_v4 G hexact e (lift_entries_algebraic hf hm hexact)

end
end AdditiveDichotomyRebuild.NativeFiniteUnaryAlgebraicPhysicalAxes
