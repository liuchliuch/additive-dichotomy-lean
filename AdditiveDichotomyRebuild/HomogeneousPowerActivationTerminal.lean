import AdditiveDichotomyRebuild.HomogeneousPowerActivationRecipe

/-! Actual unary or dual-rail endpoints of the homogeneous-power recipe. -/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics TensorMonomialReflection PauliSamplingCoordinates
open OneSitePauliAlgebra hiding UnaryMatrix
open ComputationalSlicing
open scoped BigOperators Matrix Kronecker
noncomputable section

def ActivationEndpoint (G : GateLibrary) (m : ℕ) : Prop :=
  (∃ A : QubitMatrix 1, ¬ IsScalar A ∧ Nonempty (FiniteControlRecipe G m A)) ∨
    Nonempty (FiniteControlRecipe G m DualRailHopping.hopping)

theorem axisPower_zero_apply (V : UnaryMatrix) (y x : Bits 1) :
    axisPower 0 V y x = V (y 0) (x 0) := by
  simp [axisPower, reindex, axisPowerCoordinates, bitsBlockEquiv,
    headOneEquiv, splitBits, leftIndex, xPower, tensor]

theorem axisPower_one_eq_pair (V : UnaryMatrix) :
    axisPower 1 V = DualRailHopping.pair V pauliX := by
  ext y x
  simp [axisPower, reindex, axisPowerCoordinates, bitsBlockEquiv,
    headOneEquiv, splitBits, leftIndex, rightIndex, xPower, tensor,
    DualRailHopping.pair, Fin.prod_univ_succ]

theorem yz_unary_nonscalar (a b : ℝ) (hV : yzAxis a b ≠ 0) :
    ¬ IsScalar (axisPower 0 (yzAxis a b)) := by
  rintro ⟨c, hc⟩
  have h00 := congrArg (fun A : QubitMatrix 1 => A (fun _ => 0) (fun _ => 0)) hc
  have h11 := congrArg (fun A : QubitMatrix 1 => A (fun _ => 1) (fun _ => 1)) hc
  have h01 := congrArg (fun A : QubitMatrix 1 => A (fun _ => 0) (fun _ => 1)) hc
  have hn : (fun _ : Fin 1 => (0 : Bit)) ≠ (fun _ : Fin 1 => 1) := by
    intro he
    have he0 := congrFun he 0
    exact (by decide : (0 : Bit) ≠ 1) he0
  simp [axisPower_zero_apply, yzAxis, pauliY, pauliZ, Matrix.one_apply, hn] at h00 h11 h01
  have ha : a = 0 := h01
  have hb : b = 0 := by
    have hr0 := congrArg Complex.re h00
    have hr1 := congrArg Complex.re h11
    simp only [Complex.ofReal_re, Complex.neg_re] at hr0 hr1
    linarith
  exact hV (by simp [yzAxis, ha, hb])

theorem X_unary_nonscalar : ¬ IsScalar (axisPower 0 pauliX) := by
  rintro ⟨c, hc⟩
  have h := congrArg (fun A : QubitMatrix 1 => A (fun _ => 0) (fun _ => 1)) hc
  have hn : (fun _ : Fin 1 => (0 : Bit)) ≠ (fun _ : Fin 1 => 1) := by
    intro he
    exact (by decide : (0 : Bit) ≠ 1) (congrFun he 0)
  simpa [axisPower_zero_apply, pauliX, Matrix.one_apply, hn] using h

def terminalSwap : Placement 2 2 := ⟨![1,0], by decide⟩

theorem terminal_swap_pair (A B : UnaryMatrix) :
    place terminalSwap (DualRailHopping.pair A B) = DualRailHopping.pair B A := by
  ext y x
  simp [place, terminalSwap, AgreeOff, restrict, DualRailHopping.pair, tensor,
    Fin.forall_fin_succ, Fin.prod_univ_succ]
  ring

def terminalXPort : Placement 1 2 := ⟨fun _ => 1, by intro i j h; exact Subsingleton.elim _ _⟩

theorem terminal_pin_completion (y : Bits 1) :
    fillPlacement terminalXPort (fun _ => 0) y = ![0,y 0] := by
  apply eq_of_restrict_eq_of_agreeOff
  · rw [restrict_fillPlacement]
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  · exact (fillPlacement_agreeOff terminalXPort (fun _ => 0) y).trans (by
      intro w hw
      fin_cases w
      · rfl
      · exact False.elim (hw ⟨0, rfl⟩))

theorem terminal_pin_axisPower (a b : ℝ) :
    orderedCompression terminalXPort (fun _ => 0) (axisPower 1 (yzAxis a b)) =
      (b : ℂ) • axisPower 0 pauliX := by
  ext y x
  simp [orderedCompression, terminal_pin_completion, axisPower_one_eq_pair,
    DualRailHopping.pair, tensor, Fin.prod_univ_succ, yzAxis, pauliY, pauliZ,
    axisPower_zero_apply]

/-- The two-site endpoint is either a genuine nonscalar unary compression or
an explicit swapped-port difference, rescaled to the hopping Hamiltonian. -/
theorem terminal_axisPower_recipe {G : GateLibrary} {m : ℕ} (a b : ℝ)
    (hV : yzAxis a b ≠ 0) (r : FiniteControlRecipe G m (axisPower 1 (yzAxis a b))) :
    ActivationEndpoint G m := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by simpa [hb] using (yzAxis_ne_zero_iff a b).mp hV
    right
    have r₁ : FiniteControlRecipe G m (DualRailHopping.pair (yzAxis a b) pauliX) :=
      r.cast (axisPower_one_eq_pair _)
    have r₂ : FiniteControlRecipe G m (DualRailHopping.pair pauliX (yzAxis a b)) :=
      (r₁.place terminalSwap).cast (terminal_swap_pair _ _)
    refine ⟨(FiniteControlRecipe.scale a⁻¹ (r₂.sub r₁)).cast ?_⟩
    have ht := yz_terminal_extracts_unary_or_hopping a b hV
    rcases ht with ⟨hb',_⟩ | ⟨_,he⟩
    · exact False.elim (hb' hb)
    · simpa using he
  · left
    refine ⟨axisPower 0 pauliX, X_unary_nonscalar, ?_⟩
    refine ⟨(FiniteControlRecipe.scale b⁻¹
      ((r.orderedCompress terminalXPort (fun _ => 0)).cast
        (terminal_pin_axisPower a b))).cast ?_⟩
    change (↑(b⁻¹) : ℂ) • ((b : ℂ) • axisPower 0 pauliX) = _
    rw [smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hb), one_smul]

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
