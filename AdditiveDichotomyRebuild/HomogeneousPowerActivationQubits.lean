import AdditiveDichotomyRebuild.HomogeneousPowerActivationProjections
import AdditiveDichotomyRebuild.TensorFrameReflection

/-! Explicit Bits coordinates for the pair-removal construction. Only a
qubit-register relabeling is used; all deleted outputs are computational. -/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics TensorMonomialReflection TensorFrameReflection
open TransverseControlReduction (hermitianBracket)
open scoped BigOperators Matrix Kronecker
noncomputable section

def headThreeEquiv : Bits 3 ≃ ((Bit × Bit) × Bit) where
  toFun x := ((x 0, x 1), x 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨a,b⟩,c⟩; rfl

def headOneEquiv : Bits 1 ≃ Bit where
  toFun x := x 0
  invFun b := fun _ => b
  left_inv x := by funext i; have hi : i = 0 := Subsingleton.elim _ _; subst i; rfl
  right_inv b := rfl

/-- Physical order: j,u,v,remaining original X sites,fresh X sites. -/
def pairRemovalCoordinates (a r : ℕ) :
    Bits (3 + (a + r)) ≃ ((Bit × Bit) × Bit) × (Bits a × Bits r) :=
  (bitsBlockEquiv 3 (a + r)).trans (Equiv.prodCongr headThreeEquiv (bitsBlockEquiv a r))

def axisPowerCoordinates (a : ℕ) : Bits (1 + a) ≃ Bit × Bits a :=
  (bitsBlockEquiv 1 a).trans (Equiv.prodCongr headOneEquiv (Equiv.refl _))

def axisPower (a : ℕ) (V : Matrix Bit Bit ℂ) : QubitMatrix (1 + a) :=
  reindex (axisPowerCoordinates a) (axisPowerCoordinates a) (V ⊗ₖ xPower a)

def qubitRemovalFirst (a m : ℕ) : QubitMatrix (3 + (a + (m - 2))) :=
  reindex (pairRemovalCoordinates a (m - 2)) (pairRemovalCoordinates a (m - 2))
    (removePairFirst (α := Bits a) (xPower (m - 2)))

def qubitRemovalSecond (a m : ℕ) : QubitMatrix (3 + (a + (m - 2))) :=
  reindex (pairRemovalCoordinates a (m - 2)) (pairRemovalCoordinates a (m - 2))
    (removePairSecond (α := Bits a) (xPower (m - 2)))

def qubitRemovalSource (a m : ℕ) (V : Matrix Bit Bit ℂ) :
    QubitMatrix (3 + (a + (m - 2))) :=
  reindex (pairRemovalCoordinates a (m - 2)) (pairRemovalCoordinates a (m - 2))
    (removePairSource (β := Bits (m - 2)) V (xPower a))

/-- Every removed wire has an explicit common input/output bit. -/
def pinQubitRemoval (a r : ℕ) (M : QubitMatrix (3 + (a + r)))
    (u v : Bit) (z : Bits r) : QubitMatrix (1 + a) :=
  fun y x =>
    let ey := axisPowerCoordinates a y
    let ex := axisPowerCoordinates a x
    M ((pairRemovalCoordinates a r).symm (((ey.1,u),v),(ey.2,z)))
      ((pairRemovalCoordinates a r).symm (((ex.1,u),v),(ex.2,z)))

theorem reindex_bracket {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    hermitianBracket (reindex e e A) (reindex e e B) =
      reindex e e (hermitianBracket A B) := by
  unfold hermitianBracket
  rw [← reindex_mul, ← reindex_mul]
  rfl

/-- The literal original formula, now entirely on qubit matrices and
complete computational endpoints; its two X removals are proved internally. -/
theorem qubit_pair_removal (a m : ℕ) (α β : ℝ) (u v : Bit) (z : Bits (m - 2)) :
    (-1 / 4 : ℂ) • pinQubitRemoval a (m - 2)
      (hermitianBracket (qubitRemovalSecond a m)
        (hermitianBracket (qubitRemovalFirst a m) (qubitRemovalSource a m (yzAxis α β))))
      u v z = axisPower a (yzAxis α β) := by
  simp only [qubitRemovalFirst, qubitRemovalSecond, qubitRemovalSource, reindex_bracket]
  ext y x
  have h := congrArg (fun M : Matrix (Bit × Bits a) (Bit × Bits a) ℂ =>
      M (axisPowerCoordinates a y) (axisPowerCoordinates a x))
    (homogeneous_pair_removal_pin α β (xPower a) m u v z)
  simpa only [pinQubitRemoval, reindex, Equiv.apply_symm_apply, axisPower,
    Matrix.smul_apply, pinRemovedPair] using h

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
