import AdditiveDichotomyRebuild.SeededControlRecipe
import AdditiveDichotomyRebuild.HomogeneousPowerActivationRecipeConjugation
import AdditiveDichotomyRebuild.HomogeneousPowerActivationFreshPlacement
import AdditiveDichotomyRebuild.NativeTransversePolynomialSoundness

namespace AdditiveDichotomyRebuild.SeededControlRecipe
open GateSemantics ComputationalSlicing HomogeneousPowerActivation
open TransverseControlReduction NativeTransversePlacementCoordinates
open NativeTransversePolynomialSoundness NativeFreshAncillaComposition
open TensorMonomialReflection WeakCompressionBounds PauliNormalForm
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s}

def involutionConjugate {P A : QubitMatrix n} (rP : SeededControlRecipe G S P)
    (rA : SeededControlRecipe G S A) (hP : P*P=1) : SeededControlRecipe G S (P*A*P) :=
  cast (by rw [involution_double_bracket P A hP, smul_smul]; norm_num)
    (add rA (scale (1/2) (bracket rP (bracket rP rA))))

def antiInvariantPart {P A : QubitMatrix n} (rP : SeededControlRecipe G S P)
    (rA : SeededControlRecipe G S A) (hP : P*P=1) :
    SeededControlRecipe G S ((1/2 : ℂ) • (A-P*A*P)) :=
  cast (by rw [involution_double_bracket P A hP, smul_smul]; norm_num; module)
    (scale (-1/4) (bracket rP (bracket rP rA)))

theorem blockCompression_eq_ordered {n q : ℕ} (A : QubitMatrix (n+q)) (a : Bits q) :
    computationalBlock (splitMatrix A) a = orderedCompression
      (originalBlockPlacement n q) (joinBits ((fun _ => 0),a)) A := by
  ext y x
  simp only [orderedCompression, Matrix.submatrix_apply, originalBlock_completion,
    rightBlock_join]
  have hj (v : Bits n) : Fin.append v a = joinBits (v,a) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (joinBits_leftIndex (v,a) i).symm
    · simp only [Fin.append_right]
      exact (joinBits_rightIndex (v,a) j).symm
  change A (Fin.append y a) (Fin.append x a) = A (joinBits (y,a)) (joinBits (x,a))
  rw [hj, hj]

def computationalBlock {q : ℕ} {A : QubitMatrix (n+q)}
    (r : SeededControlRecipe G S A) (a : Bits q) :
    SeededControlRecipe G S (WeakCompressionBounds.computationalBlock (splitMatrix A) a) :=
  cast (blockCompression_eq_ordered A a).symm
    (r.orderedCompress (originalBlockPlacement n q) (joinBits ((fun _ => 0),a)))

def exchangeAdd {A : QubitMatrix n} (r : SeededControlRecipe G S A) (i j : Fin n) :
    SeededControlRecipe G S (A+exchangePorts A i j) :=
  add r ((r.place (Equiv.swap i j).toEmbedding).cast (exchangePorts_eq_place A i j).symm)

def commonTail {k : ℕ} {A : QubitMatrix (k+1)}
    (r : SeededControlRecipe G S A) (i : Fin (k+1)) (a : Bits k) :
    SeededControlRecipe G S (pinTail (hermitianBracket (firstOverlap A i) (secondOverlap A i)) a) := by
  rw [pinTail_coordinates, reindex_hermitianBracket,
    firstOverlap_coordinates, secondOverlap_coordinates]
  exact ((r.place (firstPorts i)).bracket (r.place (secondPorts i))).computationalBlock a

def commonHead {k : ℕ} {A : QubitMatrix (k+1)}
    (r : SeededControlRecipe G S A) (i : Fin (k+1)) (b : Bit) :
    SeededControlRecipe G S
      (pinHeadQubits (hermitianBracket (firstTailOverlap A i) (secondTailOverlap A i)) b) := by
  rw [pinHeadQubits_coordinates, reindex_hermitianBracket,
    firstTailOverlap_coordinates, secondTailOverlap_coordinates]
  exact ((r.place (firstTailPorts i)).bracket (r.place (secondTailPorts i))).orderedCompress
    (headRetainedPorts k) (fun _ => b)

/-- The transverse construction uses only the shared actual operations. -/
def ofTransverse {m k : ℕ} {A : QubitMatrix m} {B : QubitMatrix k}
    (rA : SeededControlRecipe G S A) (r : TransverseMatrixRecipe A B) :
    SeededControlRecipe G S B := by
  apply Classical.choice
  induction r with
  | initial => exact ⟨rA⟩
  | scale c _ ih => exact ⟨scale c ih.some⟩
  | exchangeAdd i j _ ih => exact ⟨ih.some.exchangeAdd i j⟩
  | commonTail i a _ ih => exact ⟨ih.some.commonTail i a⟩
  | commonHead i _ ih => exact ⟨ih.some.commonHead i 0⟩

end
end AdditiveDichotomyRebuild.SeededControlRecipe
