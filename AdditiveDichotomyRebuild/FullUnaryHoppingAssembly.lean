import AdditiveDichotomyRebuild.FullUnaryNonlocalWitness
import AdditiveDichotomyRebuild.FullUnaryPauliHopping
import AdditiveDichotomyRebuild.NativeSeededControlSoundness

/-!
# Full unary control gives product preservation or actual hopping

Failure of the original product condition selects a native conjugate with a
nonlocal Pauli coefficient. Actual finite character projections isolate that
word. Unary brackets, complete computational pins and an ordered swap then
give the literal hopping matrix. No nonlocal term or hopping recipe is an
input to the theorem.
-/
namespace AdditiveDichotomyRebuild.FullUnaryHoppingAssembly

open GateSemantics GlobalCommonDiagonal PauliSamplingCoordinates
open FullUnaryNonlocalWitness FullUnaryPauliRecipes FullUnaryPauliHopping
open NativePolynomialCleanControl EncodedNativeLieControls NativeSeededControlSoundness

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G : GateLibrary} {s : ℕ} {S : QubitMatrix s}

/-- The original native matrix is itself an actual full-width ordered
application, so its conjugation is a constructor of the seeded recipe. -/
def nativeSitePauliRecipe (hFull : HasFullUnaryRecipe G S)
    (g : Fin G.size) (i : Fin (G.arity g)) (a : Fin 4) :
    SeededControlRecipe G S
      (G.matrix g * siteOperator i (unaryPauli a) * (G.matrix g).conjTranspose) := by
  let u : GateApplication G (G.arity g) := ⟨g, Function.Embedding.refl _⟩
  have hu : u.matrix = G.matrix g := by simp [u, GateApplication.matrix]
  exact ((siteRecipe hFull i (unaryPauli a) (unaryPauli_hermitian a)).nativeConjugate u).cast
    (by rw [hu])

/-- Full unary control and an actual native product obstruction produce a
finite hopping recipe, with every projection and coordinate chosen internally. -/
theorem full_unary_hopping_of_not_product (hFull : HasFullUnaryRecipe G S)
    (hP : ¬ SatisfiesProductCondition G) :
    Nonempty (SeededControlRecipe G S DualRailHopping.hopping) := by
  obtain ⟨g, i, a, _ha, p, hp, j, l, hjl, hpj, hpl⟩ :=
    native_nonlocal_pauli_witness G hP
  have rA := nativeSitePauliRecipe hFull g i a
  have rP := pauliRecipe hFull (conjugated_site_pauli_hermitian (G.matrix g) i a) rA p hp
  exact pauli_hopping_recipe hFull rP j l hjl hpj hpl

/-- Source unary-classification branch from full unary controls, for any
initial seeded control and the original product-preservation condition. -/
theorem full_unary_product_or_hopping (G : GateLibrary) {s : ℕ} {S : QubitMatrix s}
    (hFull : HasFullUnaryRecipe G S) :
    SatisfiesProductCondition G ∨ Nonempty (SeededControlRecipe G S DualRailHopping.hopping) := by
  classical
  by_cases hP : SatisfiesProductCondition G
  · exact Or.inl hP
  · exact Or.inr (full_unary_hopping_of_not_product hFull hP)

/-- The finite recipe endpoint inherits the actual positive native
polynomial family from the given seed, with no added synthesis premise. -/
theorem full_unary_native_product_or_hopping
    (hS : PolynomialNativeCleanGenerator G (skewOperator S))
    (hFull : HasFullUnaryRecipe G S) :
    SatisfiesProductCondition G ∨
      PolynomialNativeCleanGenerator G (skewOperator DualRailHopping.hopping) := by
  rcases full_unary_product_or_hopping G hFull with hP | hR
  · exact Or.inl hP
  · obtain ⟨r⟩ := hR
    exact Or.inr (seededControlRecipe_sound hS r)

end
end AdditiveDichotomyRebuild.FullUnaryHoppingAssembly
