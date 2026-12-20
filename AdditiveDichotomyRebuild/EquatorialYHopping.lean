import AdditiveDichotomyRebuild.EquatorialYTerminal
import AdditiveDichotomyRebuild.EquatorialRealProjectors
import AdditiveDichotomyRebuild.SeededControlCalculus
import AdditiveDichotomyRebuild.SeededUnaryGeneration

namespace AdditiveDichotomyRebuild.EquatorialYHopping
open GateSemantics GlobalCommonDiagonal PauliSamplingCoordinates
open OneSitePauliAlgebra hiding UnaryMatrix
open EquatorialYRecipes EquatorialYTerminal
open TransverseControlReduction
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem xyWord_transverse {n : ℕ} (p : Bits n) : ComputationalSlicing.IsTransverse (xyWord p) := by
  rintro y x ⟨i,hi⟩
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  change xyPauli (p i) (y i) (x i) = 0
  rw [hi]
  generalize p i = a
  generalize x i = b
  fin_cases a <;> fin_cases b <;> simp [xyPauli, pauliX, pauliY]

def labelVector (b : Bit) : Bit → ℝ := fun a => if a = b then 1 else 0

theorem labelVector_ne_zero (b : Bit) : labelVector b ≠ 0 := by
  intro h
  have hh := congrFun h b
  simp [labelVector] at hh

theorem equatorialVector_labelVector (b : Bit) : equatorialVector (labelVector b) = xyPauli b := by
  fin_cases b <;> simp [equatorialVector_formula, labelVector, xyPauli]

theorem labelVector_det {a b : Bit} (h : a ≠ b) :
    binaryDet (labelVector a) (labelVector b) ≠ 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [binaryDet, labelVector]

/-- The actual heterogeneous XY word generates hopping through the proved
port-exchange and nonsimple transverse construction. The nonzero minor is
computed from its two different Pauli factors. -/
theorem xyWord_nonconstant_hopping {n : ℕ} (hn : 2 ≤ n) (p : Bits n)
    (i j : Fin n) (hij : p i ≠ p j) :
    TransverseMatrixRecipe (xyWord p) DualRailHopping.hopping := by
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · omega
  let v : Fin (n+2) → Bit → ℝ := fun k => labelVector (p k)
  have hv : ∀ k, v k ≠ 0 := fun k => labelVector_ne_zero (p k)
  have hfac : xyWord p = (1 : ℂ) • tensor (fun k => equatorialVector (v k)) := by
    simp only [one_smul, v, equatorialVector_labelVector]
    rfl
  have hT := xyWord_transverse p
  have hH := xyWord_hermitian p
  apply nonsimple_transverse_recipe (B := xyWord p + exchangePorts (xyWord p) i j)
    (add_transverse hT (exchangePorts_transverse hT i j))
    (by simp only [Matrix.conjTranspose_add, hH, exchangePorts_hermitian hH])
  · rw [hfac]
    have he := realXYCoefficient_swap_sum (n := n+2) (1 : ℝ) v i j
    norm_num only [Complex.ofReal_one] at he
    rw [he]
    exact heterogeneous_swap_sum_not_simple (by norm_num : (1 : ℝ) ≠ 0) v hv i j
      (labelVector_det hij)
  · exact TransverseMatrixRecipe.exchangeAdd i j TransverseMatrixRecipe.initial

theorem xYTensor_transverse_hopping (t : ℕ) (ht : 1 ≤ t) :
    TransverseMatrixRecipe (xYTensor t) DualRailHopping.hopping := by
  let p : Bits (1+t) := fun i => if i = 0 then 0 else 1
  have hp : xYTensor t = xyWord p := by
    unfold xYTensor xyWord
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [p, hi, xyPauli]
  rw [hp]
  refine xyWord_nonconstant_hopping (by omega) p 0 ⟨1,by omega⟩ ?_
  have h10 : (⟨1,by omega⟩ : Fin (1+t)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
  simp [p, h10]

@[simp] theorem xYTensor_zero : xYTensor 0 = unaryQubitMatrix pauliX := by
  ext y x
  simp [xYTensor, tensor, unaryQubitMatrix, Fin.prod_univ_one]

/-- The complete matrix-recipe equatorial-Y alternative. The first branch
supplies the actual nonparallel X unary control; the second ends at the
original, fixed hopping matrix. -/
theorem native_Y_unary_or_hopping (G : GateLibrary) (hm : ¬ SatisfiesMonomialCondition G) :
    Nonempty (YRecipe G (unaryQubitMatrix pauliX)) ∨
      Nonempty (YRecipe G DualRailHopping.hopping) := by
  obtain ⟨t,⟨r⟩⟩ := native_Y_extracts_X_Y_tensor G hm
  by_cases ht : t = 0
  · subst t
    exact Or.inl ⟨r.cast xYTensor_zero⟩
  · exact Or.inr ⟨SeededControlRecipe.ofTransverse r
      (xYTensor_transverse_hopping t (by omega))⟩

/-- From the Y equatorial branch one obtains all actual Hermitian unary
controls or the actual hopping matrix, with finite recipes in both cases. -/
theorem native_Y_full_unary_or_hopping (G : GateLibrary) (hm : ¬ SatisfiesMonomialCondition G) :
    (∀ C : QubitMatrix 1, C.conjTranspose = C → Nonempty (YRecipe G C)) ∨
      Nonempty (YRecipe G DualRailHopping.hopping) := by
  rcases native_Y_unary_or_hopping G hm with hXrecipe | hD
  · obtain ⟨rX⟩ := hXrecipe
    left
    intro C hC
    have hX : (unaryQubitMatrix pauliX).conjTranspose = unaryQubitMatrix pauliX := by
      ext y x
      simp [unaryQubitMatrix, Matrix.conjTranspose_apply]
      exact congrFun (congrFun HomogeneousPowerActivation.pauliX_isUnaryAxis.1 (y 0)) (x 0)
    have hY : (unaryQubitMatrix pauliY).conjTranspose = unaryQubitMatrix pauliY := by
      ext y x
      exact congrFun (congrFun EquatorialYExtraction.pauliY_isUnaryAxis.1 (y 0)) (x 0)
    have hcomm : unaryQubitMatrix pauliX * unaryQubitMatrix pauliY ≠
        unaryQubitMatrix pauliY * unaryQubitMatrix pauliX := by
      intro h
      change NoncommutingUnaryNativeControl.unaryMatrixEquiv pauliX *
        NoncommutingUnaryNativeControl.unaryMatrixEquiv pauliY =
        NoncommutingUnaryNativeControl.unaryMatrixEquiv pauliY *
        NoncommutingUnaryNativeControl.unaryMatrixEquiv pauliX at h
      rw [← map_mul, ← map_mul] at h
      have he := NoncommutingUnaryNativeControl.unaryMatrixEquiv.injective h
      have hh := congrArg (fun M : UnaryMatrix => (M 0 0).im) he
      norm_num [DualRailHopping.XY, DualRailHopping.YX, pauliZ] at hh
    exact ⟨SeededControlRecipe.noncommuting_unary_generate hX hY hcomm rX
      SeededControlRecipe.seed C hC⟩
  · exact Or.inr hD


/-- Compose the equatorial branch with any previously constructed actual Y
control, keeping the original initial control and native library unchanged. -/
theorem from_Y_control_full_unary_or_hopping {G : GateLibrary} {s : ℕ}
    {S : QubitMatrix s} (hm : ¬ SatisfiesMonomialCondition G)
    (rY : SeededControlRecipe G S (unaryQubitMatrix pauliY)) :
    (∀ C : QubitMatrix 1, C.conjTranspose = C → Nonempty (SeededControlRecipe G S C)) ∨
      Nonempty (SeededControlRecipe G S DualRailHopping.hopping) := by
  rcases native_Y_full_unary_or_hopping G hm with hU | hD
  · left
    intro C hC
    obtain ⟨rC⟩ := hU C hC
    exact ⟨SeededControlRecipe.bind rY rC⟩
  · obtain ⟨rD⟩ := hD
    exact Or.inr ⟨SeededControlRecipe.bind rY rD⟩

end
end AdditiveDichotomyRebuild.EquatorialYHopping
