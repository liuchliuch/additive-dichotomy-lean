import AdditiveDichotomyRebuild.ComputationalAxisTransverse
import AdditiveDichotomyRebuild.SeededControlRecipe
import AdditiveDichotomyRebuild.HomogeneousPowerActivationRecipeConjugation

namespace AdditiveDichotomyRebuild.ComputationalAxisControl
open GateSemantics OneSitePauliAlgebra GlobalCommonDiagonal
open ComputationalSlicing HomogeneousPowerActivation TransverseControlReduction
noncomputable section

variable {G : GateLibrary} {s : ℕ} {S : QubitMatrix s}

def recipe_siteZ {n : ℕ} (rZ : SeededControlRecipe G S (unaryQubitMatrix pauliZ))
    (i : Fin n) : SeededControlRecipe G S (zPauli i) :=
  (rZ.place (singlePort i)).cast (by rw [← siteOperator_eq_place, siteOperator_pauliZ])

def recipe_zOdd {n : ℕ} (rZ : SeededControlRecipe G S (unaryQubitMatrix pauliZ))
    {A : QubitMatrix n} (rA : SeededControlRecipe G S A) (i : Fin n) :
    SeededControlRecipe G S (zOdd i A) := by
  let rP := recipe_siteZ rZ i
  exact (SeededControlRecipe.scale (-1 / 4) (rP.bracket (rP.bracket rA))).cast (by
    rw [involution_double_bracket _ _ (zPauli_mul_self i)]
    unfold zOdd
    ext y x
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
    norm_num
    ring)

def recipe_native_siteZ (rZ : SeededControlRecipe G S (unaryQubitMatrix pauliZ))
    (g : Fin G.size) (i : Fin (G.arity g)) :
    SeededControlRecipe G S (G.matrix g * siteOperator i pauliZ * (G.matrix g).conjTranspose) := by
  let a : GateApplication G (G.arity g) := ⟨g,Function.Embedding.refl _⟩
  have r := (recipe_siteZ rZ i).nativeConjugate a
  apply r.cast
  simp [a,GateApplication.matrix,siteOperator_pauliZ]

theorem fill_singlePort {n : ℕ} (i : Fin n) (z : Bits n) (y : Bits 1) :
    fillPlacement (singlePort i) z y = Function.update z i (y 0) := by
  have hr : restrict (singlePort i) (Function.update z i (y 0)) = y := by
    funext a
    have ha : a=0 := Subsingleton.elim _ _
    subst a
    change Function.update z i (y 0) i = y 0
    exact Function.update_self i (y 0) z
  have ho : AgreeOff (singlePort i) (Function.update z i (y 0)) z := by
    intro w hw
    have hwi : w≠i := by
      intro he
      exact hw ⟨0,by change i=w; exact he.symm⟩
    simp [Function.update_of_ne hwi]
  simpa only [hr] using fillPlacement_restrict (singlePort i) z
    (Function.update z i (y 0)) ho

theorem unarySlice_orderedCompression {n : ℕ} (A : QubitMatrix n)
    (i : Fin n) (z : Bits n) :
    orderedCompression (singlePort i) z A = unaryQubitMatrix (unarySlice A i z) := by
  ext y x
  simp only [orderedCompression,Matrix.submatrix_apply,fill_singlePort,
    unaryQubitMatrix,unarySlice]

def recipe_unarySlice {n : ℕ} {A : QubitMatrix n}
    (rA : SeededControlRecipe G S A) (i : Fin n) (z : Bits n) :
    SeededControlRecipe G S (unaryQubitMatrix (unarySlice A i z)) :=
  (rA.orderedCompress (singlePort i) z).cast (unarySlice_orderedCompression A i z)

theorem equatorial_noncommuting {P : GateSemantics.UnaryMatrix}
    (hP : P≠0) (a b : ℝ) (he : P=(a:ℂ)•pauliX+(b:ℂ)•pauliY) :
    pauliZ*P ≠ P*pauliZ := by
  let v : Bit→ℝ := ![a,b]
  have hev : P=equatorialVector v := by rw [equatorialVector_formula]; exact he
  have hv : v≠0 := by
    intro hz
    apply hP
    rw [hev,equatorialVector_formula]
    simp [hz]
  intro hc
  have hb : hermitianBracket pauliZ P = 0 := by simp [hermitianBracket,hc]
  rw [hev,zBracket_equatorial] at hb
  exact equatorialVector_nonzero (zBracketVector_nonzero hv) hb

end
end AdditiveDichotomyRebuild.ComputationalAxisControl
