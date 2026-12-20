import AdditiveDichotomyRebuild.DualRailHopping

/-! Exact computational code restrictions of the whole-space hopping bracket.
The intermediate commutator evolutions need not preserve the code. These are
identities of the final controls, and do not assert an encoded compiler. -/
namespace AdditiveDichotomyRebuild.DualRailEncodedControls
open GateSemantics PauliSamplingCoordinates DualRailHopping
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators Matrix
noncomputable section

/-- Physical rails (target0, control0, target1, control1), with logical
coordinates ordered (control,target). All endpoints are computational. -/
def twoCode (x : Bits 2) : Bits 4 :=
  ![code (x 1) 0, code (x 0) 0, code (x 1) 1, code (x 0) 1]

def controlledHopping : QubitMatrix 4 :=
  tensor ![pauliX, pauliZ, pauliY, 1] - tensor ![pauliY, pauliZ, pauliX, 1]

def firstThree : Placement 3 4 := ⟨![0, 1, 2], by decide⟩

theorem place_smul {k n : ℕ} (p : Placement k n) (r : ℂ) (A : QubitMatrix k) :
    place p (r • A) = r • place p A := by
  classical
  ext y x
  by_cases h : AgreeOff p y x <;> simp [place, h]

theorem place_controlled :
    place firstThree (triple 1 pauliZ 1 * D13) = controlledHopping := by
  simp only [D13, mul_sub, triple_mul, one_mul, mul_one]
  ext y x
  simp [place, firstThree, AgreeOff, restrict, controlledHopping, triple, tensor, Fin.forall_fin_succ,
    Fin.prod_univ_succ, Matrix.one_apply]
  split_ifs <;> ring

/-- Exact bridge from the ordered physical hopping placements to the
four-rail Hamiltonian inducing logical ZY. -/
theorem placed_bracket_controlled :
    place firstThree (bracket (place port12 hopping) (place port23 hopping)) =
      (2 : ℂ) • controlledHopping := by
  rw [place12_hopping, place23_hopping, hopping_bracket, place_smul, place_controlled]

theorem twoCode_injective : Function.Injective twoCode := by
  intro x y h
  have h0 := congrFun h 1
  have h1 := congrFun h 0
  have hfirst (b : Bit) : code b 0 = b := by fin_cases b <;> rfl
  simp only [twoCode, Matrix.cons_val_zero, Matrix.cons_val_one, hfirst] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- The final whole-space control induces -2 Z⊗Y in the ordered logical
coordinates (control,target). -/
theorem controlled_on_code (y x : Bits 2) :
    controlledHopping (twoCode y) (twoCode x) =
      ((-2 : ℂ) • pair pauliZ pauliY) y x := by
  simp only [controlledHopping, twoCode, tensor, Fin.prod_univ_succ,
    pair, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  generalize hya : y 0 = a
  generalize hyb : y 1 = b
  generalize hxc : x 0 = c
  generalize hxd : x 1 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [code, pauliX, pauliY, pauliZ, hya, hyb, hxc, hxd] <;> ring

theorem controlled_no_leakage (y : Bits 4) (x : Bits 2)
    (hy : y ∉ Set.range twoCode) : controlledHopping y (twoCode x) = 0 := by
  have hy' : y ≠ twoCode ![y 1, y 0] := by
    intro h
    exact hy ⟨![y 1, y 0], h.symm⟩
  have he : y = ![y 0, y 1, y 2, y 3] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hy' ⊢
  simp only [controlledHopping, twoCode, tensor, Fin.prod_univ_succ,
    Matrix.sub_apply] at *
  generalize y 0 = a at *
  generalize y 1 = b at *
  generalize y 2 = c at *
  generalize y 3 = d at *
  generalize x 0 = e at *
  generalize x 1 = f at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases e <;> fin_cases f <;> simp_all [code, pauliX, pauliY, pauliZ]

theorem pair_mul (A B C D : UnaryMatrix) :
    pair A B * pair C D = pair (A * C) (B * D) := by
  rw [pair, pair, ← tensor_mul]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem YZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem ZY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Local logical Y and ordered ZY supply ordered XY by an actual bracket. -/
theorem logical_XY_bracket :
    bracket (pair pauliY 1) (pair pauliZ pauliY) =
      (-2 : ℂ) • pair pauliX pauliY := by
  simp only [bracket, pair_mul, YZ, ZY, one_mul, mul_one]
  ext y x
  simp [pair, tensor, Fin.prod_univ_succ]
  ring_nf
  simp

end
end AdditiveDichotomyRebuild.DualRailEncodedControls
