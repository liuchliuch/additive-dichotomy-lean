import AdditiveDichotomyRebuild.EquatorialYRecipes

namespace AdditiveDichotomyRebuild.EquatorialYTerminal
open GateSemantics CommonUnaryFrame GlobalCommonDiagonal PortTensorFactorization
open OneSitePauliAlgebra hiding UnaryMatrix
open PauliSamplingCoordinates HomogeneousPowerActivation
open EquatorialYCoordinates EquatorialYExtraction EquatorialYRecipes
open TransverseControlReduction (hermitianBracket)
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem yPattern_apply {n : ℕ} (q : Fin n → Fin 3) (j : Fin n) (V : UnaryMatrix)
    (y x : Bits n) : yPatternTensor q j V y x =
      (∏ i ∈ Finset.univ.erase j, (if q i = 1 then pauliY else 1) (y i) (x i)) * V (y j) (x j) := by
  rw [yPatternTensor, tensor_split_entries _ j]
  simp only [ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [(Finset.mem_erase.mp hi).1]

def patternLinear {n : ℕ} (q : Fin n → Fin 3) (j : Fin n) :
    UnaryMatrix →ₗ[ℂ] QubitMatrix n where
  toFun := yPatternTensor q j
  map_add' A B := by ext y x; simp [yPattern_apply, mul_add]
  map_smul' c A := by ext y x; simp [yPattern_apply, mul_comm, mul_left_comm, mul_assoc]

theorem siteY_mul_pattern {n : ℕ} (q : Fin n → Fin 3) (j : Fin n) (V : UnaryMatrix) :
    siteOperator j pauliY * yPatternTensor q j V = yPatternTensor q j (pauliY * V) := by
  change tensorFactors (siteFactors j pauliY) * tensorFactors _ = _
  rw [← tensorFactors_mul]
  congr 1
  funext i
  by_cases h : i = j
  · subst i; simp [siteFactors]
  · simp [siteFactors, h]

theorem pattern_mul_siteY {n : ℕ} (q : Fin n → Fin 3) (j : Fin n) (V : UnaryMatrix) :
    yPatternTensor q j V * siteOperator j pauliY = yPatternTensor q j (V * pauliY) := by
  change tensorFactors _ * tensorFactors (siteFactors j pauliY) = _
  rw [← tensorFactors_mul]
  congr 1
  funext i
  by_cases h : i = j
  · subst i; simp [siteFactors]
  · simp [siteFactors, h]

theorem bracket_siteY_pattern {n : ℕ} (q : Fin n → Fin 3) (j : Fin n) (V : UnaryMatrix) :
    hermitianBracket (siteOperator j pauliY) (yPatternTensor q j V) =
      yPatternTensor q j (hermitianBracket pauliY V) := by
  simp only [hermitianBracket, siteY_mul_pattern, pattern_mul_siteY]
  change _ = patternLinear q j (Complex.I • (pauliY * V - V * pauliY))
  rw [map_smul, map_sub]
  rfl

theorem local_xz_extraction (a b : ℝ) :
    (a : ℂ) • xzAxis a b - ((b / 2 : ℝ) : ℂ) • hermitianBracket pauliY (xzAxis a b) =
      ((a^2+b^2 : ℝ) : ℂ) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xzAxis, hermitianBracket, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_div] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem pattern_xz_extraction {n : ℕ} (q : Fin n → Fin 3) (j : Fin n) (a b : ℝ) :
    (a : ℂ) • yPatternTensor q j (xzAxis a b) - ((b/2 : ℝ) : ℂ) •
      hermitianBracket (siteOperator j pauliY) (yPatternTensor q j (xzAxis a b)) =
      ((a^2+b^2 : ℝ) : ℂ) • yPatternTensor q j pauliX := by
  rw [bracket_siteY_pattern]
  have h := congrArg (patternLinear q j) (local_xz_extraction a b)
  simpa only [map_smul, map_sub, patternLinear, LinearMap.coe_mk, AddHom.coe_mk] using h

/-- The retained X/Z axis is made exactly X using only the already supplied
local Y, one bracket, real linear combinations and one nonzero rescaling. -/
def extractXRecipe {G : GateLibrary} {n : ℕ} (q : Fin n → Fin 3) (j : Fin n)
    (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (r : YRecipe G (yPatternTensor q j (xzAxis a b))) :
    YRecipe G (yPatternTensor q j pauliX) := by
  have hs : a^2+b^2 ≠ 0 := by
    rcases hab with ha | hb
    · nlinarith [sq_nonneg b, sq_pos_of_ne_zero ha]
    · nlinarith [sq_nonneg a, sq_pos_of_ne_zero hb]
  have hsC : ((a^2+b^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  refine (SeededControlRecipe.scale (a^2+b^2)⁻¹
    ((SeededControlRecipe.scale a r).sub
      (SeededControlRecipe.scale (b/2) ((siteYRecipe G j).bracket r)))).cast ?_
  rw [pattern_xz_extraction, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hsC, one_smul]

/-- The ordered terminal tensor has an X head and exactly t physical Y
factors. The definition retains the actual finite qubit indices. -/
def xYTensor (t : ℕ) : QubitMatrix (1+t) :=
  tensor (fun i : Fin (1+t) => if i = 0 then pauliX else pauliY)

theorem compress_yPatternX {n : ℕ} (q : Fin n → Fin 3) (j : Fin n) :
    orderedCompression (axisXPorts q j) (fun _ => 0) (yPatternTensor q j pauliX) =
      xYTensor (axisXSet q j).card := by
  rw [yPatternTensor, orderedCompression_tensor]
  · unfold xYTensor
    congr 1
    funext i
    by_cases hi : i = 0
    · subst i
      have hh : axisXPorts q j (0 : Fin (1+(axisXSet q j).card)) = j := axisXPorts_head q j
      rw [hh]
      simp
    · have hp : axisXPorts q j i ≠ j := by
        intro he
        exact hi ((axisXPorts q j).injective (he.trans (axisXPorts_head q j).symm))
      have hmem := (axisXPorts_range q j (axisXPorts q j i)).mp ⟨i,rfl⟩
      have hq : q (axisXPorts q j i) = 1 :=
        (Finset.mem_filter.mp (hmem.resolve_left hp)).2.1
      simp [hi, hp, hq]
  · intro w hw
    have hw' := (axisXPorts_range q j w).not.mp hw
    have hwj : w ≠ j := fun h => hw' (Or.inl h)
    have hwq : q w ≠ 1 := by
      intro h
      exact hw' (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hwj⟩))
    simp [hwj, hwq]

/-- The native equatorial obstruction has an actual finite matrix recipe
ending at a second unary axis (t=0) or a heterogeneous transverse word
(t>0). The support and all nonzero slices are selected internally. -/
theorem native_Y_extracts_X_Y_tensor (G : GateLibrary)
    (hm : ¬ SatisfiesMonomialCondition G) :
    ∃ t : ℕ, Nonempty (YRecipe G (xYTensor t)) := by
  obtain ⟨n,q,j,a,b,hab,⟨r⟩⟩ := native_Y_pattern_recipe G hm
  have rX := extractXRecipe q j a b hab r
  exact ⟨(axisXSet q j).card,
    ⟨(rX.orderedCompress (axisXPorts q j) (fun _ => 0)).cast (compress_yPatternX q j)⟩⟩

end
end AdditiveDichotomyRebuild.EquatorialYTerminal
