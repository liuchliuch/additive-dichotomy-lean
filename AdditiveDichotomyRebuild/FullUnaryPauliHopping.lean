import AdditiveDichotomyRebuild.FullUnaryPauliRecipes
import AdditiveDichotomyRebuild.ComputationalAxisTransverse
import AdditiveDichotomyRebuild.FullUnaryPauliPin

namespace AdditiveDichotomyRebuild.FullUnaryPauliHopping
open GateSemantics OneSitePauliAlgebra GlobalCommonDiagonal PauliSamplingCoordinates
open FullUnaryPauliRecipes ComputationalAxisControl TransverseControlReduction
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s}

def pauliBridge (a b : Fin 4) : GateSemantics.UnaryMatrix :=
  (-Complex.I / 2) • (unaryPauli b * unaryPauli a)

theorem pauliBridge_hermitian (a b : Fin 4) (ha : a≠0) (hb : b≠0) (hab : a≠b) :
    (pauliBridge a b).conjTranspose=pauliBridge a b := by
  fin_cases a <;> fin_cases b <;> try contradiction
  all_goals ext y x
  all_goals fin_cases y <;> fin_cases x <;> apply Complex.ext <;>
    norm_num [pauliBridge,unaryPauli,pauliX,pauliY,pauliZ,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.conjTranspose_apply]

theorem pauliBridge_bracket (a b : Fin 4) (ha : a≠0) (hb : b≠0) (hab : a≠b) :
    hermitianBracket (pauliBridge a b) (unaryPauli a)=unaryPauli b := by
  fin_cases a <;> fin_cases b <;> try contradiction
  all_goals ext y x
  all_goals fin_cases y <;> fin_cases x <;> apply Complex.ext <;>
    norm_num [hermitianBracket,pauliBridge,unaryPauli,pauliX,pauliY,pauliZ,
      Matrix.mul_apply,Fin.sum_univ_succ]

theorem pauli_update_recipe (hFull : HasFullUnaryRecipe G S) {p : Label n}
    (rP : SeededControlRecipe G S (pauli p)) (i : Fin n) (b : Fin 4)
    (ha : p i≠0) (hb : b≠0) :
    Nonempty (SeededControlRecipe G S (pauli (Function.update p i b))) := by
  classical
  by_cases hab : p i=b
  · have he : Function.update p i b=p := by
      rw [← hab]
      exact Function.update_eq_self i p
    exact ⟨rP.cast (congrArg pauli he.symm)⟩
  · have rR := siteRecipe hFull i (pauliBridge (p i) b) (pauliBridge_hermitian _ _ ha hb hab)
    refine ⟨(rR.bracket rP).cast ?_⟩
    change hermitianBracket (siteOperator i _) (tensor _) = _
    rw [bracket_site_tensor,pauliBridge_bracket _ _ ha hb hab]
    change tensor _=tensor _
    congr 1
    funext j
    by_cases h : j=i <;> simp [h]

theorem pauli_relabel_on_recipe (hFull : HasFullUnaryRecipe G S) {p : Label n}
    (rP : SeededControlRecipe G S (pauli p)) (q : Label n)
    (hq : ∀i, p i=0 ↔ q i=0) (t : Finset (Fin n)) :
    Nonempty (SeededControlRecipe G S (pauli (fun i => if i∈t then q i else p i))) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (show Nonempty (SeededControlRecipe G S (pauli p)) from ⟨rP⟩)
  | @insert i t hi ih =>
    let p' : Label n := fun j => if j∈t then q j else p j
    have he : Function.update p' i (q i) =
        (fun j => if j∈insert i t then q j else p j) := by
      funext j
      by_cases hj : j=i <;> simp [p',hj]
    by_cases hqi : q i=0
    · have hpi : p i=0 := (hq i).mpr hqi
      have hp' : p' i=q i := by simp [p',hi,hpi,hqi]
      have hu : Function.update p' i (q i)=p' := by rw [←hp']; exact Function.update_eq_self i p'
      rw [←he,hu]
      exact ih
    · have hpi : p i≠0 := fun h => hqi ((hq i).mp h)
      have hp' : p' i≠0 := by simpa [p',hi] using hpi
      obtain ⟨r⟩ := pauli_update_recipe hFull ih.some i (q i) hp' hqi
      exact ⟨r.cast (congrArg pauli he)⟩

theorem pauli_relabel_recipe (hFull : HasFullUnaryRecipe G S) {p : Label n}
    (rP : SeededControlRecipe G S (pauli p)) (q : Label n)
    (hq : ∀i, p i=0 ↔ q i=0) : Nonempty (SeededControlRecipe G S (pauli q)) := by
  simpa using pauli_relabel_on_recipe hFull rP q hq Finset.univ

/-- Two chosen nonidentity ports become X and Y. Every other factor is
I or Z and therefore has computational-zero diagonal entry one. -/
def hoppingLabel (p : Label n) (i j : Fin n) : Label n :=
  fun k => if k=i then 1 else if k=j then 2 else if p k=0 then 0 else 3

theorem hoppingLabel_support (p : Label n) (i j : Fin n)
    (hpi : p i≠0) (hpj : p j≠0) : ∀k, p k=0 ↔ hoppingLabel p i j k=0 := by
  intro k
  by_cases hi : k=i
  · subst k
    simp [hoppingLabel,hpi]
  · by_cases hj : k=j
    · subst k
      simp [hoppingLabel,hi,hpj]
    · simp [hoppingLabel,hi,hj]

/-- A genuine nonlocal Pauli word and full unary control give the exact
hopping matrix by local brackets, a complete zero compression, and an
ordered two-wire exchange. -/
theorem pauli_hopping_recipe (hFull : HasFullUnaryRecipe G S) {p : Label n}
    (rP : SeededControlRecipe G S (pauli p)) (i j : Fin n) (hij : i≠j)
    (hpi : p i≠0) (hpj : p j≠0) :
    Nonempty (SeededControlRecipe G S DualRailHopping.hopping) := by
  classical
  obtain ⟨rQ⟩ := pauli_relabel_recipe hFull rP (hoppingLabel p i j)
    (hoppingLabel_support p i j hpi hpj)
  let ports := FullUnaryPauliPin.twoPorts i j hij
  have hoff (w : Fin n) (hw : w∉Set.range ports) :
      unaryPauli (hoppingLabel p i j w) 0 0 = 1 := by
    have hwi : w≠i := by
      intro he
      apply hw
      refine ⟨0, ?_⟩
      simpa [ports] using he.symm
    have hwj : w≠j := by
      intro he
      apply hw
      refine ⟨1, ?_⟩
      simpa [ports] using he.symm
    simp only [hoppingLabel,ite_eq_right hwi,ite_eq_right hwj]
    split_ifs <;> simp [unaryPauli,pauliZ]
  have hcomp := FullUnaryPauliPin.orderedCompression_tensor_pair ports
    (fun k => unaryPauli (hoppingLabel p i j k)) hoff
  have hcomp' : HomogeneousPowerActivation.orderedCompression ports (fun _=>0)
      (pauli (hoppingLabel p i j)) = DualRailHopping.pair pauliX pauliY := by
    simpa [ports,hoppingLabel,hij.symm,unaryPauli,pauli] using hcomp
  have rXY := (rQ.orderedCompress ports (fun _=>0)).cast hcomp'
  have rYX := (rXY.place (Equiv.swap (0:Fin 2) 1).toEmbedding).cast
    (FullUnaryPauliPin.swap_pair pauliX pauliY)
  exact ⟨rXY.sub rYX⟩

end
end AdditiveDichotomyRebuild.FullUnaryPauliHopping
