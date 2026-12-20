import AdditiveDichotomyRebuild.HomogeneousPowerActivationQubits
import AdditiveDichotomyRebuild.PlacementUnitary

/-!
# Finite matrix construction recipes for homogeneous-power activation

This syntax records only actual real linear combinations, Hermitian
brackets, ordered qubit placements, native conjugations, and complete
computational endpoint compressions. It is a finite mathematical recipe,
not a claim of a certified bit-time compiler for its constants.
-/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics
open ComputationalSlicing
open TransverseControlReduction (hermitianBracket)
noncomputable section

/-- Ordered principal compression with every unused physical bit fixed. -/
def orderedCompression {k n : ℕ} (p : Placement k n) (z : Bits n)
    (A : QubitMatrix n) : QubitMatrix k :=
  A.submatrix (fillPlacement p z) (fillPlacement p z)

/-- Every constructor is one of the source's actual finite control
operations. There is no constructor for desired outcomes or support facts. -/
inductive FiniteControlRecipe (G : GateLibrary) (m : ℕ) :
    {n : ℕ} → QubitMatrix n → Type
  | power : FiniteControlRecipe G m (xPower m)
  | add {n : ℕ} {A B : QubitMatrix n} :
      FiniteControlRecipe G m A → FiniteControlRecipe G m B →
      FiniteControlRecipe G m (A + B)
  | scale {n : ℕ} {A : QubitMatrix n} (c : ℝ) :
      FiniteControlRecipe G m A → FiniteControlRecipe G m ((c : ℂ) • A)
  | bracket {n : ℕ} {A B : QubitMatrix n} :
      FiniteControlRecipe G m A → FiniteControlRecipe G m B →
      FiniteControlRecipe G m (hermitianBracket A B)
  | place {k n : ℕ} {A : QubitMatrix k} (p : Placement k n) :
      FiniteControlRecipe G m A → FiniteControlRecipe G m (GateSemantics.place p A)
  | nativeConjugate {n : ℕ} {A : QubitMatrix n} (a : GateApplication G n) :
      FiniteControlRecipe G m A →
      FiniteControlRecipe G m (a.matrix * A * a.matrix.conjTranspose)
  | compress {n : ℕ} {A : QubitMatrix n} (s : Finset (Fin n)) (z : Bits n) :
      FiniteControlRecipe G m A → FiniteControlRecipe G m (computationalSlice A s z)
  | orderedCompress {k n : ℕ} {A : QubitMatrix n} (p : Placement k n) (z : Bits n) :
      FiniteControlRecipe G m A → FiniteControlRecipe G m (orderedCompression p z A)

namespace FiniteControlRecipe

def cast {G : GateLibrary} {m n : ℕ} {A B : QubitMatrix n}
    (h : A = B) (r : FiniteControlRecipe G m A) : FiniteControlRecipe G m B := h ▸ r

def sub {G : GateLibrary} {m n : ℕ} {A B : QubitMatrix n}
    (rA : FiniteControlRecipe G m A) (rB : FiniteControlRecipe G m B) :
    FiniteControlRecipe G m (A - B) :=
  cast (by simp [sub_eq_add_neg]) (add rA (scale (-1) rB))

/-- A literal finite node count, independent of any analytic interpretation. -/
def size {G : GateLibrary} {m : ℕ} :
    {n : ℕ} → {A : QubitMatrix n} → FiniteControlRecipe G m A → ℕ
  | _, _, .power => 1
  | _, _, .add r s => size r + size s + 1
  | _, _, .scale _ r => size r + 1
  | _, _, .bracket r s => size r + size s + 1
  | _, _, .place _ r => size r + 1
  | _, _, .nativeConjugate _ r => size r + 1
  | _, _, .compress _ _ r => size r + 1
  | _, _, .orderedCompress _ _ r => size r + 1

end FiniteControlRecipe
end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
