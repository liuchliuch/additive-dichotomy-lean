import AdditiveDichotomyRebuild.SeededControlRecipe
import AdditiveDichotomyRebuild.NoncommutingUnaryNativeControl

namespace AdditiveDichotomyRebuild.SeededControlRecipe
open GateSemantics OneSitePauliAlgebra NoncommutingUnaryNativeControl
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The common seeded syntax implements the full physical unary algebra
from two actual noncommuting Hermitian unary recipes. -/
def noncommuting_unary_generate {G : GateLibrary} {s : ℕ} {S : QubitMatrix s}
    {A B : QubitMatrix 1} (hA : A.conjTranspose=A) (hB : B.conjTranspose=B)
    (hcomm : A*B ≠ B*A) (rA : SeededControlRecipe G S A)
    (rB : SeededControlRecipe G S B) (C : QubitMatrix 1) (hC : C.conjTranspose=C) :
    SeededControlRecipe G S C := by
  apply Classical.choice
  have hpre (M : QubitMatrix 1) (hM : M.conjTranspose=M) :
      Hermitian (unaryMatrixEquiv.symm M) := by
    change star (unaryMatrixEquiv.symm M) = unaryMatrixEquiv.symm M
    rw [← map_star]
    exact congrArg unaryMatrixEquiv.symm hM
  have hne : unaryMatrixEquiv.symm A * unaryMatrixEquiv.symm B ≠
      unaryMatrixEquiv.symm B * unaryMatrixEquiv.symm A := by
    intro h
    apply hcomm
    simpa only [map_mul, StarAlgEquiv.apply_symm_apply] using congrArg unaryMatrixEquiv h
  obtain ⟨s₀,a,b,c,h⟩ := NoncommutingUnaryGeneration.noncommuting_hermitian_generate
    (hpre A hA) (hpre B hB) hne (unaryMatrixEquiv.symm C) (hpre C hC)
  have hm := congrArg unaryMatrixEquiv h
  simp only [map_add, map_smul, map_one, unaryMatrixEquiv_bracket,
    StarAlgEquiv.apply_symm_apply] at hm
  exact ⟨cast hm.symm (add (add (add (scale s₀ (identity 1)) (scale a rA))
    (scale b rB)) (scale c (bracket rA rB)))⟩

end
end AdditiveDichotomyRebuild.SeededControlRecipe
