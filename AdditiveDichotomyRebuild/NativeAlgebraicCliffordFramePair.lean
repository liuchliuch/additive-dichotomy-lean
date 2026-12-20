import AdditiveDichotomyRebuild.CollectiveAlgebraicFrame

/-! Algebraic common frames for actual anticommuting unary axes. The
existing explicit axis frame and phase correction are used together;
their algebraicity is proved from the given matrix entries. -/
namespace AdditiveDichotomyRebuild.NativeAlgebraicCliffordFramePair
open GateSemantics CommonUnaryFrame GlobalCommonDiagonal
open OneSitePauliAlgebra hiding UnaryMatrix
open CollectiveConservation NativeFrameTowerTransport
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem algebraic_vectorPart {P : UnaryMatrix} (hP : AlgebraicMatrix P) :
    AlgebraicCoordinates (vectorPart P) := by
  refine ⟨algebraic_re (hP 0 1),(algebraic_im (hP 0 1)).neg,?_⟩
  change IsAlgebraic ℚ (((P 0 0).re-(P 1 1).re)/2)
  rw [div_eq_mul_inv]
  have htwo : IsAlgebraic ℚ (2:ℝ) := by
    simpa only [one_add_one_eq_two] using
      (isAlgebraic_one.add isAlgebraic_one : IsAlgebraic ℚ ((1:ℝ)+1))
  exact ((algebraic_re (hP 0 0)).sub (algebraic_re (hP 1 1))).mul
    htwo.inv

theorem algebraic_conjTranspose {I J : Type*} {A : Matrix I J ℂ}
    (hA : AlgebraicMatrix A) : AlgebraicMatrix A.conjTranspose :=
  fun i j => CollectiveConservation.algebraic_star (hA j i)

theorem algebraic_unaryConj {V : UnaryFrame} (hV : AlgebraicFrame V)
    {P : UnaryMatrix} (hP : AlgebraicMatrix P) : AlgebraicMatrix (unaryConj V P) :=
  ((algebraic_conjTranspose hV).mul hP).mul hV

theorem algebraic_composeFrame {V W : UnaryFrame} (hV : AlgebraicFrame V)
    (hW : AlgebraicFrame W) : AlgebraicFrame (composeFrame V W) := by
  change AlgebraicMatrix (V.matrix*W.matrix)
  exact (show AlgebraicMatrix V.matrix from hV).mul hW

theorem algebraic_phaseFrame {c : ℂ} (hc : c*star c=1)
    (ha : IsAlgebraic ℚ c) : AlgebraicFrame (phaseFrame c hc) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact isAlgebraic_one
  · exact isAlgebraic_zero
  · exact isAlgebraic_zero
  · exact CollectiveConservation.algebraic_star ha

/-- Algebraic entries of an actual unary axis supply its actual algebraic
eigenframe; no spectral-basis data is an input. -/
theorem exists_algebraic_axis_matrix_frame {P : UnaryMatrix}
    (hP : IsUnaryAxis P) (ha : AlgebraicMatrix P) :
    ∃ V : UnaryFrame, AlgebraicFrame V ∧ unaryConj V P = pauliZ := by
  have hm : P = axis (vectorPart P) := (hermitian_trace_zero_iff hP.1).mp hP.2.1
  have hu : normSq (vectorPart P) = 1 := by
    apply (axis_square_eq_one_iff _).mp
    rw [← hm]
    exact hP.2.2
  obtain ⟨V,hV,hVP⟩ := exists_algebraic_axis_frame hu (algebraic_vectorPart ha)
  exact ⟨V,hV,by simpa only [← hm] using hVP⟩

/-- The same algebraic frame sends the ordered anticommuting pair to the
physical generators Z and X. The phase correction is derived from the
actual off-diagonal entry after the first eigenframe. -/
theorem exists_algebraic_pair_frame {P Q : UnaryMatrix}
    (hP : IsUnaryAxis P) (hQ : IsUnaryAxis Q)
    (haP : AlgebraicMatrix P) (haQ : AlgebraicMatrix Q)
    (hanti : P*Q+Q*P=0) :
    ∃ V : UnaryFrame, AlgebraicFrame V ∧
      unaryConj V P = pauliZ ∧ unaryConj V Q = pauliX := by
  obtain ⟨W,hWa,hWP⟩ := exists_algebraic_axis_matrix_frame hP haP
  let R := unaryConj W Q
  have hRa : AlgebraicMatrix R := algebraic_unaryConj hWa haQ
  have hRH : Hermitian R := unaryConj_hermitian W hQ.1
  have hR2 : R*R=1 := unaryConj_square_one W hQ.2.2
  have hRanti : pauliZ*R+R*pauliZ=0 := by
    have he := congrArg (unaryConj W) hanti
    simpa only [unaryConj_add,unaryConj_mul,unaryConj_zero,hWP] using he
  obtain ⟨h00,h11,h10,hc⟩ := off_diagonal_unit_phase hRH hR2 hRanti
  let D := phaseFrame (R 0 1) hc
  refine ⟨composeFrame W D,algebraic_composeFrame hWa (algebraic_phaseFrame hc (hRa 0 1)),?_,?_⟩
  · rw [unaryConj_compose,hWP]
    exact phaseFrame_fixes_Z _ _
  · rw [unaryConj_compose]
    apply unaryConj_eq_of_intertwines D
    exact phaseCorrection_intertwines h00 h11 h10 hc

/-- Coordinate form, with the source orientation preserved: the third
generator i P Q is carried to -Y by the same algebraic frame. -/
theorem exists_algebraic_coordinate_pair_frame {u v : Coordinates}
    (hu : normSq u=1) (hv : normSq v=1) (horth : dot u v=0)
    (hau : AlgebraicCoordinates u) (hav : AlgebraicCoordinates v) :
    ∃ V : UnaryFrame, AlgebraicFrame V ∧ unaryConj V (axis u)=pauliZ ∧
      unaryConj V (axis v)=pauliX ∧ unaryConj V (Complex.I • (axis u*axis v)) = -pauliY := by
  obtain ⟨V,hV,hP,hQ⟩ := exists_algebraic_pair_frame
    ((isUnaryAxis_iff _).mpr ⟨u,hu,rfl⟩) ((isUnaryAxis_iff _).mpr ⟨v,hv,rfl⟩)
    hau.axis hav.axis ((axis_anticommute_iff u v).mpr horth)
  exact ⟨V,hV,hP,hQ,unaryConj_third hP hQ⟩

end
end AdditiveDichotomyRebuild.NativeAlgebraicCliffordFramePair
