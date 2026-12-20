import AdditiveDichotomyRebuild.HomogeneousPowerActivationRecipe
import AdditiveDichotomyRebuild.TransverseControlReductionAssembly

/-! A shared finite matrix syntax for unary and power-control arguments.
Identity is a scalar Hamiltonian and has an exact empty-native-word
implementation up to its common comparison phase. All other constructors
are actual real linear, bracket, placement, native conjugation or complete
computational compression operations. -/
namespace AdditiveDichotomyRebuild
open GateSemantics ComputationalSlicing HomogeneousPowerActivation
open TransverseControlReduction (hermitianBracket)
noncomputable section

inductive SeededControlRecipe (G : GateLibrary) {s : ℕ} (S : QubitMatrix s) :
    {n : ℕ} → QubitMatrix n → Type
  | seed : SeededControlRecipe G S S
  | identity (n : ℕ) : SeededControlRecipe G S (1 : QubitMatrix n)
  | add {n : ℕ} {A B : QubitMatrix n} :
      SeededControlRecipe G S A → SeededControlRecipe G S B → SeededControlRecipe G S (A+B)
  | scale {n : ℕ} {A : QubitMatrix n} (c : ℝ) :
      SeededControlRecipe G S A → SeededControlRecipe G S ((c : ℂ) • A)
  | bracket {n : ℕ} {A B : QubitMatrix n} :
      SeededControlRecipe G S A → SeededControlRecipe G S B →
        SeededControlRecipe G S (hermitianBracket A B)
  | place {k n : ℕ} {A : QubitMatrix k} (p : Placement k n) :
      SeededControlRecipe G S A → SeededControlRecipe G S (GateSemantics.place p A)
  | nativeConjugate {n : ℕ} {A : QubitMatrix n} (a : GateApplication G n) :
      SeededControlRecipe G S A → SeededControlRecipe G S (a.matrix*A*a.matrix.conjTranspose)
  | compress {n : ℕ} {A : QubitMatrix n} (t : Finset (Fin n)) (z : Bits n) :
      SeededControlRecipe G S A → SeededControlRecipe G S (computationalSlice A t z)
  | orderedCompress {k n : ℕ} {A : QubitMatrix n} (p : Placement k n) (z : Bits n) :
      SeededControlRecipe G S A → SeededControlRecipe G S (orderedCompression p z A)

namespace SeededControlRecipe
variable {G : GateLibrary} {s t n : ℕ} {S : QubitMatrix s} {T : QubitMatrix t}

def cast {A B : QubitMatrix n} (h : A=B) (r : SeededControlRecipe G S A) :
    SeededControlRecipe G S B := h ▸ r

def sub {A B : QubitMatrix n} (rA : SeededControlRecipe G S A)
    (rB : SeededControlRecipe G S B) : SeededControlRecipe G S (A-B) :=
  cast (by simp [sub_eq_add_neg]) (add rA (scale (-1) rB))

/-- Replace every initial control occurrence by its actual finite recipe. -/
def bind (rS : SeededControlRecipe G T S) :
    {n : ℕ} → {A : QubitMatrix n} → SeededControlRecipe G S A → SeededControlRecipe G T A
  | _, _, .seed => rS
  | _, _, .identity n => .identity n
  | _, _, .add r q => .add (bind rS r) (bind rS q)
  | _, _, .scale c r => .scale c (bind rS r)
  | _, _, .bracket r q => .bracket (bind rS r) (bind rS q)
  | _, _, .place p r => .place p (bind rS r)
  | _, _, .nativeConjugate a r => .nativeConjugate a (bind rS r)
  | _, _, .compress u z r => .compress u z (bind rS r)
  | _, _, .orderedCompress p z r => .orderedCompress p z (bind rS r)

def ofHomogeneous {m : ℕ} : {n : ℕ} → {A : QubitMatrix n} →
    FiniteControlRecipe G m A → SeededControlRecipe G (xPower m) A
  | _, _, .power => .seed
  | _, _, .add r q => .add (ofHomogeneous r) (ofHomogeneous q)
  | _, _, .scale c r => .scale c (ofHomogeneous r)
  | _, _, .bracket r q => .bracket (ofHomogeneous r) (ofHomogeneous q)
  | _, _, .place p r => .place p (ofHomogeneous r)
  | _, _, .nativeConjugate a r => .nativeConjugate a (ofHomogeneous r)
  | _, _, .compress u z r => .compress u z (ofHomogeneous r)
  | _, _, .orderedCompress p z r => .orderedCompress p z (ofHomogeneous r)

end SeededControlRecipe

def SeededUnaryOrHopping (G : GateLibrary) {s : ℕ} (S : QubitMatrix s) : Prop :=
  (∃ A : QubitMatrix 1, A.conjTranspose=A ∧ ¬ IsScalar A ∧
    Nonempty (SeededControlRecipe G S A)) ∨
    Nonempty (SeededControlRecipe G S DualRailHopping.hopping)

end
end AdditiveDichotomyRebuild
