import AdditiveDichotomyRebuild.BinaryAlgebraicPauliSamplingTable
import AdditiveDichotomyRebuild.BinaryMonomialMixtureSamplerLaw

/-! The three physical Bernoulli draws give exactly the displayed four
Pauli probabilities before finite precision; variation errors add under
the deterministic binary-tree projection. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicPauliSampling
open GateSemantics CommonUnaryFrame NativeFrameTowerTransport
open ComputationalBitModel BinaryAlgebraicBernoulli BinaryProductBernoulliSampler
open DyadicSamplingApproximation
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private theorem cons_two (a : Bool) (f : Fin 2 → Bool) :
    (Fin.cons a f : Fin 3 → Bool) 2 = f 1 := rfl

theorem tree_mass (r : Fin 3 → FixedProbability) (j : Fin 4) :
    ((FiniteLaw.pi (fun k => bernoulliLaw (r k))).map treeLabel).mass j =
      ![(1-(r 0).value)*(1-(r 1).value),(1-(r 0).value)*(r 1).value,
        (r 0).value*(1-(r 2).value),(r 0).value*(r 2).value] j := by
  fin_cases j <;>
    simp [FiniteLaw.map,FiniteLaw.pi,sum_headTail,
      treeLabel,Fin.prod_univ_succ,bernoulliLaw,cons_two,Fin.cons_one] <;> ring

theorem conditional_mass_right (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p+q)*(q/(p+q)) = q := by
  by_cases h : p+q = 0
  · have hz : q = 0 := by linarith
    simp [hz]
  · simpa only [mul_comm] using mul_div_cancel₀ q h

theorem conditional_mass_left (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p+q)*(1-q/(p+q)) = p := by
  rw [mul_sub,mul_one,conditional_mass_right p q hp hq]
  ring

theorem treeLaw_eq_pauliLaw (V : UnaryFrame) (hV : AlgebraicFrame V) (b : Bit) :
    treeLaw V hV b = pauliLaw V b := by
  apply FiniteLaw.ext
  intro j
  rw [treeLaw,tree_mass]
  have hs : 1-(pauliMass V b 2+pauliMass V b 3) = pauliMass V b 0+pauliMass V b 1 := by
    have hh := pauliMass_sum_four V b
    linarith
  fin_cases j <;>
    simp only [parameter,conditionalProbability,pauliLaw] <;>
    (try rw [hs]) <;>
    first
    | exact conditional_mass_left _ _ (pauliMass_nonneg V b _) (pauliMass_nonneg V b _)
    | exact conditional_mass_right _ _ (pauliMass_nonneg V b _) (pauliMass_nonneg V b _)

def singleWireSample (V : UnaryFrame) (hV : AlgebraicFrame V) (b : Bit) (clock : Binary)
    (seed : Seed (3*(clock.length+1))) : Fin 4 :=
  treeLabel (fun j => sampleBit (parameter V hV b j).value
    (parameter V hV b j).algebraic clock (seedBits (blockEquiv 3 (clock.length+1) seed j)))

theorem singleWireSample_tv_le (V : UnaryFrame) (hV : AlgebraicFrame V) (b : Bit)
    (clock : Binary) :
    (outputLaw (3*(clock.length+1)) (singleWireSample V hV b clock)).tv (pauliLaw V b) ≤
      3*(2:ℝ)^(-(clock.length:ℤ)) := by
  let f (j : Fin 3) (seed : Seed (clock.length+1)) : Bool :=
    sampleBit (parameter V hV b j).value (parameter V hV b j).algebraic clock (seedBits seed)
  have hh := outputLaw_blocks_tv_le_mul 3 (clock.length+1) f
    (fun j => bernoulliLaw (parameter V hV b j)) ((2:ℝ)^(-(clock.length:ℤ)))
    (fun j => bernoulli_outputLaw_tv_le (parameter V hV b j) clock)
  have hm := FiniteLaw.tv_map_le
    (outputLaw (3*(clock.length+1)) (fun seed j => f j (blockEquiv 3 (clock.length+1) seed j)))
    (FiniteLaw.pi (fun j => bernoulliLaw (parameter V hV b j))) treeLabel
  rw [← treeLaw_eq_pauliLaw V hV b]
  change (outputLaw (3*(clock.length+1)) (fun seed => treeLabel
    (fun j => f j (blockEquiv 3 (clock.length+1) seed j)))).tv _ ≤ _
  rw [BinaryMonomialMixtureSampler.outputLaw_postprocess]
  exact hm.trans hh

end
end AdditiveDichotomyRebuild.BinaryAlgebraicPauliSampling
