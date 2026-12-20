import AdditiveDichotomyRebuild.BinaryMonomialMixtureSamplerLaw
import AdditiveDichotomyRebuild.BinaryFiniteLocalPauliCircuitBits
import AdditiveDichotomyRebuild.FiniteLocalPauliCircuitSemantics

/-! Squared Pauli-coordinate endpoint laws and their exact fair mixture.
The physical two-bit label decoder uses the same framed array operations
as the actual local Clifford circuit machine. -/
namespace AdditiveDichotomyRebuild.BinaryCliffordMixtureSampler

open GateSemantics ComputationalBitModel PauliSamplingCoordinates Computability
open CliffordCircuitEstimator DyadicSamplingApproximation MixtureEstimator
open BinaryProductBernoulliSampler BinaryFiniteLocalPauliCircuit
open BinaryFramedArray BinaryNaturalPower
open BinaryMonomialMixtureSampler (averageLaw averageLaw_tv_le flagSeedEquiv
  seedBits_flag outputLaw_flag outputLaw_postprocess)
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

def decodeLocal (bits : Binary) : Fin 4 :=
  if bits = [false,false] then 0 else if bits = [false,true] then 1
    else if bits = [true,false] then 2 else 3

@[simp] theorem decodeLocal_localCode (j : Fin 4) : decodeLocal (localCode j) = j := by
  fin_cases j <;> simp [decodeLocal,localCode]

def outputConfiguration {n : ℕ} (bits : Binary) : Label n :=
  fun i => decodeLocal (readStream (pack (frameConfiguration bits) (encodeNat i.val)))

@[simp] theorem outputConfiguration_tupleCode {n : ℕ} (p : Label n) :
    outputConfiguration (tupleCode p) = p := by
  funext i
  rw [outputConfiguration,frameConfiguration_tupleCode,readStream_arrayCode,
    decodeLocal_localCode]

def endpointLaw (V : UnaryFrame) {n : ℕ} (x : Bits n) : FiniteLaw (Label n) :=
  squaredCoordinateLaw (endpointCoordinates V x) (endpointCoordinates_unit V x)

@[simp] theorem endpointLaw_mass (V : UnaryFrame) {n : ℕ} (x : Bits n) (p : Label n) :
    (endpointLaw V x).mass p = ‖endpointCoordinates V x p‖^2 := rfl

def targetLaw (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (i : Instance (nativeSignature G)) : FiniteLaw (Label i.width) :=
  averageLaw (endpointLaw V i.input)
    ((endpointLaw V i.output).map (circuitPermutation V h i.circuit).symm)

theorem targetLaw_mass (G : GateLibrary) (V : UnaryFrame) (h : LibraryCliffordIn G V)
    (i : Instance (nativeSignature G)) (p : Label i.width) :
    (targetLaw G V h i).mass p = mixtureMass (endpointCoordinates V i.input)
      (endpointCoordinates V i.output) (circuitPermutation V h i.circuit) p := by
  change ((endpointLaw V i.input).mass p +
    ((endpointLaw V i.output).map (circuitPermutation V h i.circuit).symm).mass p)/2 = _
  rw [FiniteLaw.map_equiv_mass,endpointLaw_mass,endpointLaw_mass]
  rfl

theorem targetLaw_eq_mixtureLaw (G : GateLibrary) (V : UnaryFrame)
    (h : LibraryCliffordIn G V) (i : Instance (nativeSignature G)) :
    targetLaw G V h i = mixtureLaw (endpointCoordinates V i.input)
      (endpointCoordinates V i.output) (circuitPermutation V h i.circuit)
      (endpointCoordinates_unit V i.input) (endpointCoordinates_unit V i.output) := by
  apply FiniteLaw.ext
  exact targetLaw_mass G V h i

end
end AdditiveDichotomyRebuild.BinaryCliffordMixtureSampler
