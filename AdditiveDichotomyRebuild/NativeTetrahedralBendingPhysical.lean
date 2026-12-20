import AdditiveDichotomyRebuild.NativeTetrahedralPlacement
import AdditiveDichotomyRebuild.NativeTetrahedralCubicGram
import AdditiveDichotomyRebuild.NativeTetrahedralSingletBending

/-! The singlet bending identity for literal ordered prefixes and the
actual transposition of the last two physical wires. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics PauliSamplingCoordinates ProjectiveTower
open NativeFreshAncillaComposition
open scoped BigOperators Matrix Kronecker

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private def oneBitEquiv : Bits 1 ≃ Bit where
  toFun x := x 0
  invFun b _ := b
  left_inv x := by
    funext i
    fin_cases i
    rfl
  right_inv _ := rfl

def splitLast (n : ℕ) : Bits (n + 1) ≃ Bits n × Bit :=
  (bitsEquiv n 1).trans (Equiv.prodCongr (Equiv.refl _) oneBitEquiv)

def splitLastTwo (n : ℕ) : Bits (n + 2) ≃ (Bits n × Bit) × Bit :=
  (splitLast (n + 1)).trans (Equiv.prodCongr (splitLast n) (Equiv.refl _))

@[simp] private theorem splitLast_inverse (n : ℕ) (x : Bits n) (b : Bit) :
    (splitLast n).symm (x,b) = Fin.append x (fun _ : Fin 1 => b) := rfl

@[simp] private theorem splitLastTwo_inverse (n : ℕ) (x : Bits n) (b c : Bit) :
    (splitLastTwo n).symm ((x,b),c) =
      Fin.append (Fin.append x (fun _ : Fin 1 => b)) (fun _ : Fin 1 => c) := rfl

def leadingLast (n : ℕ) : Fin (n + 1) := Fin.natAdd n (0 : Fin 1)

def leadingPenultimate (n : ℕ) : Fin (n + 2) := Fin.castAdd 1 (leadingLast n)

private def splitOneMatrix (n : ℕ) :=
  Matrix.reindexAlgEquiv ℂ ℂ (splitLast n)

private def splitTwoMatrix (n : ℕ) :=
  Matrix.reindexAlgEquiv ℂ ℂ (splitLastTwo n)

private theorem splitOne_tensor (n : ℕ) (U : UnaryMatrix) :
    splitOneMatrix n (tensorPower U (n + 1)) = tensorPower U n ⊗ₖ U := by
  ext ⟨y,b⟩ ⟨x,c⟩
  change (∏ i : Fin (n + 1),
    U ((Fin.append y (fun _ : Fin 1 => b)) i) ((Fin.append x (fun _ : Fin 1 => c)) i)) =
    (∏ i : Fin n, U (y i) (x i)) * U b c
  simp [Fin.prod_univ_add]

private theorem splitTwo_tensor (n : ℕ) (U : UnaryMatrix) :
    splitTwoMatrix n (tensorPower U (n + 2)) = tensorPower U n ⊗ₖ U ⊗ₖ U := by
  ext ⟨⟨y,b⟩,c⟩ ⟨⟨x,d⟩,e⟩
  change (∏ i : Fin ((n + 1) + 1),
    U ((Fin.append (Fin.append y (fun _ : Fin 1 => b)) (fun _ : Fin 1 => c)) i)
      ((Fin.append (Fin.append x (fun _ : Fin 1 => d)) (fun _ : Fin 1 => e)) i)) =
    ((∏ i : Fin n, U (y i) (x i)) * U b d) * U c e
  simp [Fin.prod_univ_add]

private theorem splitTwo_place (n : ℕ) (A : QubitMatrix (n + 1)) :
    splitTwoMatrix n (place (leadingPlacement (n + 1) 1) A) =
      splitOneMatrix n A ⊗ₖ (1 : UnaryMatrix) := by
  classical
  ext ⟨⟨y,b⟩,c⟩ ⟨⟨x,d⟩,e⟩
  have h (f g : Fin 1 → Bit) : f 0 = g 0 ↔ f = g := by
    constructor
    · intro hh
      funext i
      fin_cases i
      exact hh
    · intro hh
      rw [hh]
  change place (firstWires n 1 1) A
      (Fin.append (Fin.append y (fun _ : Fin 1 => b)) (fun _ : Fin 1 => c))
      (Fin.append (Fin.append x (fun _ : Fin 1 => d)) (fun _ : Fin 1 => e)) =
    A (Fin.append y (fun _ : Fin 1 => b)) (Fin.append x (fun _ : Fin 1 => d)) *
      (1 : UnaryMatrix) c e
  simp only [place, agreeOff_firstWires, restrict_firstWires, Matrix.one_apply]
  simp only [← h]
  by_cases hce : c = e <;> simp [hce]

private theorem wireAction_swapLast (n : ℕ) (x : Bits n) (b c : Bit) :
    wireAction (Equiv.swap (leadingPenultimate n) (leadingLast (n+1)))
      ((splitLastTwo n).symm ((x,b),c)) = (splitLastTwo n).symm ((x,c),b) := by
  funext i
  simp only [wireAction_apply, Equiv.symm_swap, splitLastTwo_inverse]
  induction i using Fin.addCases (m := n + 1) (n := 1) with
  | left i =>
    induction i using Fin.addCases (m := n) (n := 1) with
    | left j =>
      have h0 : Fin.castAdd 1 (Fin.castAdd 1 j) ≠ leadingPenultimate n := by
        intro h
        have hz := congrArg Fin.val h
        simp [leadingPenultimate, leadingLast] at hz
        omega
      have h1 : Fin.castAdd 1 (Fin.castAdd 1 j) ≠ leadingLast (n+1) := by
        intro h
        have hz := congrArg Fin.val h
        simp [leadingLast] at hz
        omega
      rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      simp
    | right j =>
      have hz : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      change (Fin.append (Fin.append x (fun _ : Fin 1 => b)) (fun _ : Fin 1 => c))
        (Equiv.swap (leadingPenultimate n) (leadingLast (n+1)) (leadingPenultimate n)) = _
      rw [Equiv.swap_apply_left]
      simp [leadingLast]
  | right j =>
    have hz : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    change (Fin.append (Fin.append x (fun _ : Fin 1 => b)) (fun _ : Fin 1 => c))
      (Equiv.swap (leadingPenultimate n) (leadingLast (n+1)) (leadingLast (n+1))) = _
    rw [Equiv.swap_apply_right]
    simp [leadingPenultimate, leadingLast]

private theorem splitTwo_defect (n : ℕ) :
    splitTwoMatrix n (symmetryDefect (leadingLast (n+1)) (leadingPenultimate n)) =
      1 - swapTailMatrix := by
  classical
  rw [symmetryDefect, map_sub, map_one]
  congr 1
  ext ⟨⟨y,b⟩,c⟩ ⟨⟨x,d⟩,e⟩
  change (if (splitLastTwo n).symm ((y,b),c) =
      wireAction (Equiv.swap (leadingPenultimate n) (leadingLast (n+1)))
        ((splitLastTwo n).symm ((x,d),e)) then (1 : ℂ) else 0) =
    (if ((y,b),c) = ((x,e),d) then 1 else 0)
  rw [wireAction_swapLast n x d e]
  simp only [Equiv.apply_eq_iff_eq]

private theorem unaryPauli_isUnit (a : Fin 4) : IsUnit (unaryPauli a) :=
  ⟨⟨unaryPauli a, unaryPauli a, unaryPauli_square a, unaryPauli_square a⟩, rfl⟩

private theorem rotation_isUnit : IsUnit rotation :=
  ⟨⟨rotation, rotation.conjTranspose, rotation_mul_adjoint,
    mul_eq_one_comm.mp rotation_mul_adjoint⟩, rfl⟩

/-- The exact last-two-wire basic construction at the level of one
intertwiner. Both input operators are collective fixed operators. -/
theorem lastTwo_defect_factorization (n : ℕ) (X : QubitMatrix (n + 2))
    (A : QubitMatrix (n + 1)) (hX : Fixed X) (hA : Fixed A) :
    ∃ B : QubitMatrix (n + 1), Fixed B ∧
      X * place (leadingPlacement (n + 1) 1) A *
          symmetryDefect (leadingLast (n+1)) (leadingPenultimate n) =
        place (leadingPlacement (n + 1) 1) B *
          symmetryDefect (leadingLast (n+1)) (leadingPenultimate n) := by
  let X' := splitTwoMatrix n X
  let A' := splitOneMatrix n A
  let B' := unbend (X' * bend A')
  let B := (splitOneMatrix n).symm B'
  have hb : splitOneMatrix n B = B' := (splitOneMatrix n).apply_symm_apply B'
  have hfixed (U : UnaryMatrix) (hU : IsUnit U)
      (hXU : Commute (tensorPower U (n + 2)) X)
      (hAU : Commute (tensorPower U (n + 1)) A) :
      Commute (tensorPower U (n + 1)) B := by
    have hx := hXU.map (splitTwoMatrix n)
    have ha := hAU.map (splitOneMatrix n)
    rw [splitTwo_tensor] at hx
    rw [splitOne_tensor] at ha
    apply (splitOneMatrix n).injective
    rw [map_mul, map_mul, splitOne_tensor, hb]
    exact (unbend_mul_bend_commute (tensorPower U n) U hU X' A' hx ha).eq
  refine ⟨B, ⟨hfixed (unaryPauli 1) (unaryPauli_isUnit 1) hX.1 hA.1,
    hfixed (unaryPauli 3) (unaryPauli_isUnit 3) hX.2.1 hA.2.1,
    hfixed rotation rotation_isUnit hX.2.2 hA.2.2⟩, ?_⟩
  apply (splitTwoMatrix n).injective
  rw [map_mul, map_mul, map_mul, splitTwo_place, splitTwo_place, splitTwo_defect, hb]
  exact unbend_mul_bend_on_defect X' A'

end
end AdditiveDichotomyRebuild.NativeTetrahedral
