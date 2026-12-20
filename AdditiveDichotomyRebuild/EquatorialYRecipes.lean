import AdditiveDichotomyRebuild.EquatorialYExtraction

/-! Actual finite Y-seeded recipes for all support projections and all
internally selected nonzero real slices. The diagonal analysis frame is
eliminated by explicit pin and bracket identities. -/
namespace AdditiveDichotomyRebuild.EquatorialYRecipes
open GateSemantics CommonUnaryFrame GlobalCommonDiagonal PortTensorFactorization
open OneSitePauliAlgebra hiding UnaryMatrix
open HomogeneousPowerActivation EquatorialYCoordinates EquatorialYExtraction
open TransverseControlReduction (hermitianBracket)
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

abbrev YRecipe (G : GateLibrary) {n : ℕ} (A : QubitMatrix n) :=
  SeededControlRecipe G (unaryQubitMatrix pauliY) A

def siteYRecipe (G : GateLibrary) {n : ℕ} (i : Fin n) : YRecipe G (siteOperator i pauliY) :=
  (SeededControlRecipe.seed.place (singlePort i)).cast (siteOperator_eq_place i pauliY).symm

theorem siteY_square {n : ℕ} (i : Fin n) :
    siteOperator i pauliY * siteOperator i pauliY = 1 := by
  change tensorFactors (siteFactors i pauliY) * tensorFactors (siteFactors i pauliY) = _
  rw [← tensorFactors_mul]
  calc
    _ = tensorFactors (fun _ : Fin n => (1 : UnaryMatrix)) := by
      congr 1
      funext j
      by_cases h : j = i
      · simpa [siteFactors, h] using pauliY_isUnaryAxis.2.2
      · simp [siteFactors, h]
    _ = 1 := tensorFactors_identity n

def pinRecipe {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s} {A : QubitMatrix n}
    (r : SeededControlRecipe G S A) (i : Fin n) (b : Bit) :
    SeededControlRecipe G S (wirePin i b A) :=
  ((r.compress (allButWire i) (fun _ => b)).place
    (ComputationalSlicing.slicePlacement (allButWire i))).cast (wirePin_eq_place_compression i b A).symm

def meanRecipe {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s} {A : QubitMatrix n}
    (r : SeededControlRecipe G S A) (i : Fin n) :
    SeededControlRecipe G S (wireProjectI i A) :=
  (SeededControlRecipe.scale (1 / 2) ((pinRecipe r i 0).add (pinRecipe r i 1))).cast
    (by simpa using (wireProjectI_eq_pins i A).symm)

def adYRecipe {G : GateLibrary} {n : ℕ} {A : QubitMatrix n}
    (r : YRecipe G A) (i : Fin n) :
    YRecipe G (siteOperator i pauliY * A * siteOperator i pauliY) :=
  (r.add (SeededControlRecipe.scale (1 / 2)
    ((siteYRecipe G i).bracket ((siteYRecipe G i).bracket r)))).cast (by
      rw [involution_double_bracket _ _ (siteY_square i), smul_smul]
      norm_num)

theorem phase_wireAdX {n : ℕ} (i : Fin n) (A : QubitMatrix n) :
    inFrame phaseToY (wireAdX i A) =
      siteOperator i pauliY * inFrame phaseToY A * siteOperator i pauliY := by
  rw [wireAdX, inFrame_mul, inFrame_mul, inFrame_siteOperator, phaseToY_X]

def projectRecipe {G : GateLibrary} {n : ℕ} {A : QubitMatrix n}
    (r : YRecipe G (inFrame phaseToY A)) (i : Fin n) (k : Fin 3) :
    YRecipe G (inFrame phaseToY (wireProject i k A)) := by
  let rI := meanRecipe r i
  let rY := adYRecipe r i
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => Fin.cases ?_ (fun z => Fin.elim0 z) k) k) k
  · exact rI.cast (inFrame_phase_wireProjectI i A).symm
  · refine ((SeededControlRecipe.scale (1 / 2) (r.add rY)).sub rI).cast ?_
    change ((1/2 : ℝ) : ℂ) • (inFrame phaseToY A +
      siteOperator i pauliY * inFrame phaseToY A * siteOperator i pauliY) -
      wireProjectI i (inFrame phaseToY A) =
      inFrame phaseToY ((1/2 : ℂ) • (A + wireAdX i A) - wireProjectI i A)
    rw [inFrame_sub, inFrame_smul, inFrame_add, phase_wireAdX, inFrame_phase_wireProjectI]
    norm_num
  · refine (SeededControlRecipe.scale (1 / 2) (r.sub rY)).cast ?_
    change ((1/2 : ℝ) : ℂ) • (inFrame phaseToY A -
      siteOperator i pauliY * inFrame phaseToY A * siteOperator i pauliY) =
      inFrame phaseToY ((1/2 : ℂ) • (A - wireAdX i A))
    rw [inFrame_smul, inFrame_sub, phase_wireAdX]
    norm_num

def projectWiresRecipe {G : GateLibrary} {n : ℕ} {A : QubitMatrix n}
    (r : YRecipe G (inFrame phaseToY A)) (is : List (Fin n)) (k : Fin n → Fin 3) :
    YRecipe G (inFrame phaseToY (projectWires is k A)) := by
  induction is with
  | nil => exact r
  | cons i is ih => exact projectRecipe ih i (k i)

def sliceYRecipe {G : GateLibrary} {n : ℕ} {A : QubitMatrix n}
    (r : YRecipe G (inFrame phaseToY A)) (i : Fin n) :
    YRecipe G (inFrame phaseToY (wireSlice i 2 A)) :=
  (SeededControlRecipe.scale (1 / 2) (pinRecipe (r.bracket (siteYRecipe G i)) i 0)).cast
    (by simpa using (inFrame_phase_wireSliceY i A).symm)

def sliceZRecipe {G : GateLibrary} {n : ℕ} {A : QubitMatrix n}
    (r : YRecipe G (inFrame phaseToY A)) (i : Fin n) :
    YRecipe G (inFrame phaseToY (wireSlice i 3 A)) :=
  (SeededControlRecipe.scale (1 / 2) ((pinRecipe r i 0).sub (pinRecipe r i 1))).cast
    (by simpa using (inFrame_phase_wireSliceZ i A).symm)

def sliceChainRecipe {G : GateLibrary} {n : ℕ} {A B : QubitMatrix n}
    (chain : WireSliceChain A B) (r : YRecipe G (inFrame phaseToY A)) :
    YRecipe G (inFrame phaseToY B) := by
  induction chain with
  | refl A => exact r
  | y i A chain ih => exact ih (sliceYRecipe r i)
  | z i A chain ih => exact ih (sliceZRecipe r i)

def nativeYRecipe (G : GateLibrary) (g : Fin G.size) (i : Fin (G.arity g)) :
    YRecipe G (G.matrix g * siteOperator i pauliY * (G.matrix g).conjTranspose) :=
  ((siteYRecipe G i).nativeConjugate ⟨g,Function.Embedding.refl _⟩).cast (by
    simp [GateApplication.matrix])

/-- Complete finite projection/slicing extraction from the actual native
nonmonomiality witness. The output has one nonzero real X/Z factor and
only I/Y on the other original wires. -/
theorem native_Y_pattern_recipe (G : GateLibrary) (hm : ¬ SatisfiesMonomialCondition G) :
    ∃ (n : ℕ) (q : Fin n → Fin 3) (j : Fin n) (a b : ℝ),
      (a ≠ 0 ∨ b ≠ 0) ∧ Nonempty (YRecipe G (yPatternTensor q j (xzAxis a b))) := by
  obtain ⟨g,i,k,j,B,q,a,b,⟨chain⟩,hB,hBH,hqj,hqr,hab,he⟩ :=
    native_Y_normalized_slicing_data G hm
  have rN := (nativeYRecipe G g i).cast
    (inFrame_phase_inverse (G.matrix g * siteOperator i pauliY * (G.matrix g).conjTranspose)).symm
  have rP := projectWiresRecipe rN (List.ofFn (fun l : Fin (G.arity g) => l)) k
  have rB := sliceChainRecipe chain rP
  rw [he, phase_two_words] at rB
  exact ⟨G.arity g,q,j,-a,b,by simpa using hab,⟨rB⟩⟩

end
end AdditiveDichotomyRebuild.EquatorialYRecipes
