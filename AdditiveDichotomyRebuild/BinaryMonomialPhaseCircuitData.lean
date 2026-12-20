import AdditiveDichotomyRebuild.BinaryFiniteLocalPermutationCircuitBits
import AdditiveDichotomyRebuild.BinaryAlgebraicComplexFixedPrecision
import AdditiveDichotomyRebuild.ProductSimulationErrorProduct
import AdditiveDichotomyRebuild.NativeFrameTowerTransport
import AdditiveDichotomyRebuild.BinaryProductStateSize

/-! Fixed algebraic phases and the stable rounded chronological phase
product of an actual native monomial circuit. -/
namespace AdditiveDichotomyRebuild.BinaryMonomialPhaseCircuit

open ComputationalBitModel GateSemantics MonomialCircuitEstimator NativeFrameTowerTransport
open BinaryComplexFixedPrecision (Numerator pairCodec value multiply)
open BinaryComplexFixedPrecisionIteration (roundList)
open BinaryAlgebraicComplexFixedPrecision (diskNumerator diskNumerator_safe)
open BinaryFiniteLocalPermutationCircuit (nativePerms step propagate)
open ProductSimulationError (oneNumerator oneNumerator_value)
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem nativePhase_algebraic (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryMonomialIn G V) (hV : AlgebraicFrame V) (g : Fin G.size)
    (x : Bits (G.arity g)) : IsAlgebraic ℚ ((nativeTable G V h g).phase x) :=
  inFrame_algebraic hV (G.matrix g) (G.algebraic g) _ _

def phaseNumerator (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) (g : Fin G.size) (x : Bits (G.arity g)) : Numerator :=
  diskNumerator ((nativeTable G V h g).phase x) (nativePhase_algebraic G V h hV g x) clock.length

theorem phaseNumerator_safe (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) (g : Fin G.size) (x : Bits (G.arity g)) :
    ‖value (phaseNumerator G V h hV clock g x) (clock.length+4)‖ ≤ 1 ∧
      ‖value (phaseNumerator G V h hV clock g x) (clock.length+4)-
        (nativeTable G V h g).phase x‖ ≤ (2:ℝ)^(-(clock.length:ℤ)) :=
  diskNumerator_safe _ _ (le_of_eq ((nativeTable G V h g).phase_norm x)) clock

def factorData (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ} :
    Circuit G n → Bits n → List (ℂ × Numerator)
  | [], _ => []
  | a :: c, v =>
      ((nativeTable G V h a.gate).phase (restrict a.placement v),
        phaseNumerator G V h hV clock a.gate (restrict a.placement v)) ::
        factorData G V h hV clock c (step (nativePerms G V h) a v)

@[simp] theorem factorData_length (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ} (c : Circuit G n) (v : Bits n) :
    (factorData G V h hV clock c v).length = c.length := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih => simp only [factorData,List.length_cons,ih]

theorem factorData_safe (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ} (c : Circuit G n) (v : Bits n)
    (z : ℂ × Numerator) (hz : z ∈ factorData G V h hV clock c v) :
    ‖z.1‖ ≤ 1 ∧ ‖value z.2 (clock.length+4)‖ ≤ 1 ∧
      ‖value z.2 (clock.length+4)-z.1‖ ≤ (2:ℝ)^(-(clock.length:ℤ)) := by
  induction c generalizing v with
  | nil => simp [factorData] at hz
  | cons a c ih =>
    rcases List.mem_cons.mp hz with he | ht
    · cases he
      exact ⟨le_of_eq ((nativeTable G V h a.gate).phase_norm _),
        phaseNumerator_safe G V h hV clock a.gate _⟩
    · exact ih _ ht

theorem factorData_phaseProduct (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ} (c : Circuit G n) (v : Bits n) :
    ((factorData G V h hV clock c v).map Prod.fst).prod = (circuitTable V h c).phase v := by
  induction c generalizing v with
  | nil => rfl
  | cons a c ih =>
    rw [factorData,List.map_cons,List.prod_cons,ih]
    rw [BinaryFiniteLocalPermutationCircuit.step_eq_placedPerm]
    exact mul_comm _ _

def roundPhase (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ}
    (c : Circuit G n) (v : Bits n) (initial : Numerator) : Numerator :=
  roundList (clock.length+4) ((factorData G V h hV clock c v).map Prod.snd) initial

theorem roundPhase_norm_le (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ} (c : Circuit G n) (v : Bits n)
    (initial : Numerator) :
    ‖value (roundPhase G V h hV clock c v initial) (clock.length+4)‖ ≤
      ‖value initial (clock.length+4)‖ := by
  apply BinaryComplexFixedPrecisionIteration.roundList_norm_le
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  exact (factorData_safe G V h hV clock c v z hz).2.1

theorem roundPhase_error (G : GateLibrary) (V : UnaryFrame) (h : LibraryMonomialIn G V)
    (hV : AlgebraicFrame V) (clock : Binary) {n : ℕ} (c : Circuit G n) (v : Bits n) :
    ‖value (roundPhase G V h hV clock c v (oneNumerator (clock.length+4))) (clock.length+4) -
      (circuitTable V h c).phase v‖ ≤
        (c.length:ℝ)*((2:ℝ)^(-(clock.length:ℤ))+2/(2:ℝ)^(clock.length+4)) := by
  let data := factorData G V h hV clock c v
  let a : Fin data.length → Numerator := fun j => (data.get j).2
  let z : Fin data.length → ℂ := fun j => (data.get j).1
  have hs (j : Fin data.length) := factorData_safe G V h hV clock c v (data.get j) (List.get_mem _ _)
  have hr := (ProductSimulationError.roundedProduct_error a z (clock.length+4)
    ((2:ℝ)^(-(clock.length:ℤ))) (fun j => (hs j).2.1) (fun j => (hs j).1)
      (fun j => (hs j).2.2)).2
  have ha : List.ofFn a = data.map Prod.snd := by
    simpa only [a,List.map_ofFn,Function.comp_def] using congrArg (List.map Prod.snd) (List.ofFn_get data)
  have hz : (∏ j, z j) = (data.map Prod.fst).prod := by
    rw [← List.prod_ofFn]
    simpa only [z,List.map_ofFn,Function.comp_def] using congrArg (fun l => (l.map Prod.fst).prod) (List.ofFn_get data)
  unfold ProductSimulationError.roundedProduct at hr
  rw [ha,hz] at hr
  simpa only [data,roundPhase,
    factorData_length,factorData_phaseProduct] using hr

theorem pairCodec_length_of_disk (a : Numerator) (M : ℕ) (ha : ‖value a M‖ ≤ 1) :
    (pairCodec.put a).length ≤ 4*M+16 := by
  have hr := BinaryProductStateSize.natAbs_le_scaled_two (z := a.1) M
    (by simpa only [BinaryComplexFixedPrecision.value_re] using
      (Complex.abs_re_le_norm (value a M)).trans (ha.trans (by norm_num : (1:ℝ) ≤ 2)))
  have hi := BinaryProductStateSize.natAbs_le_scaled_two (z := a.2) M
    (by simpa only [BinaryComplexFixedPrecision.value_im] using
      (Complex.abs_im_le_norm (value a M)).trans (ha.trans (by norm_num : (1:ℝ) ≤ 2)))
  have hrl := BinaryProductStateSize.integerCodec_length_of_natAbs_le_scaled_two M hr
  have hil := BinaryProductStateSize.integerCodec_length_of_natAbs_le_scaled_two M hi
  simp only [pairCodec,Codec.pair,List.length_append]
  omega

end
end AdditiveDichotomyRebuild.BinaryMonomialPhaseCircuit
