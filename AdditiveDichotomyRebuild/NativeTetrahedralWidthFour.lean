import AdditiveDichotomyRebuild.NativeTetrahedralFourProducts

/-! The seven full-support four-wire Pauli orbits follow from the
checked multiplication table and the placed three-wire orbits. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000

private theorem vanishing_from_productRules {M : Type*} [AddCommGroup M] [Module ℂ M]
    (q : Fin 22 → M) (low : ∀ k : Fin 22, k.val < 15 → q k = 0)
    (equations : ∀ k : Fin 7,
      (∑ j, GaussianInt.toComplex ((fourProductRule k).terms j).1 • q ((fourProductRule k).terms j).2) = 0)
    (i : Fin 22) : q i = 0 := by
  have h15 : q 15 = 0 := by
    simpa [fourProductRule, Fin.sum_univ_succ, low 11 (by decide), low 14 (by decide), fourProduct_i_map] using
      equations 0
  have hsum : q 16 + q 17 = 0 := by
    simpa [fourProductRule, Fin.sum_univ_succ, h15] using equations 1
  have eqOfDiff (x y : M)
      (h : (-Complex.I) • x + Complex.I • y = 0) : x = y := by
    have he : Complex.I • (y - x) = 0 := by
      calc
        _ = (-Complex.I) • x + Complex.I • y := by module
        _ = _ := h
    exact (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left Complex.I_ne_zero)).symm
  have h1819 : q 18 = q 19 := by
    apply eqOfDiff
    simpa [fourProductRule, Fin.sum_univ_succ, low 12 (by decide), fourProduct_i_map] using equations 2
  have h1619 : q 16 = q 19 := by
    apply eqOfDiff
    simpa [fourProductRule, Fin.sum_univ_succ, low 14 (by decide), fourProduct_i_map] using equations 3
  have h1620 : q 16 = q 20 := by
    apply eqOfDiff
    simpa [fourProductRule, Fin.sum_univ_succ, low 12 (by decide), fourProduct_i_map] using equations 4
  have h2017 : q 20 = q 17 := by
    apply eqOfDiff
    simpa [fourProductRule, Fin.sum_univ_succ, low 11 (by decide), fourProduct_i_map] using equations 5
  have h2120 : q 21 = q 20 := by
    apply eqOfDiff
    simpa [fourProductRule, Fin.sum_univ_succ, low 14 (by decide), fourProduct_i_map] using equations 6
  have h1617 := h1620.trans h2017
  have h16 : q 16 = 0 := by
    have h : (2 : ℂ) • q 16 = 0 := by
      rw [two_smul]
      simpa only [← h1617] using hsum
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have h17 : q 17 = 0 := h1617.symm.trans h16
  have h18 : q 18 = 0 := h1819.trans (h1619.symm.trans h16)
  have h19 : q 19 = 0 := h1619.symm.trans h16
  have h20 : q 20 = 0 := h1620.symm.trans h16
  have h21 : q 21 = 0 := h2120.trans h20
  by_cases hi : i.val < 15
  · exact low i hi
  have he : i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem fourOrbit_mem_generatedOn (p : Placement 3 4) (i : Fin 22) :
    fourOrbitMatrix i ∈ generatedOn p := by
  let A := generatedOn p
  let Q := A.toSubmodule.mkQ
  let q (k : Fin 22) := Q (fourOrbitMatrix k)
  have low (k : Fin 22) (hk : k.val < 15) : q k = 0 :=
    (Submodule.Quotient.mk_eq_zero A.toSubmodule).mpr (lower_fourOrbit_mem p k hk)
  have equations (k : Fin 7) :
      (∑ j, GaussianInt.toComplex ((fourProductRule k).terms j).1 • q ((fourProductRule k).terms j).2) = 0 := by
    have hl : ∀ l : Fin 7, (fourProductRule l).left.val < 15 := by decide
    have hr : ∀ l : Fin 7, (fourProductRule l).right.val < 15 := by decide
    have hmem := A.mul_mem (lower_fourOrbit_mem p _ (hl k)) (lower_fourOrbit_mem p _ (hr k))
    have h : Q (fourOrbitMatrix (fourProductRule k).left * fourOrbitMatrix (fourProductRule k).right) = 0 :=
      (Submodule.Quotient.mk_eq_zero A.toSubmodule).mpr hmem
    rw [fourProductRule_complex] at h
    simpa only [map_sum, map_smul, q] using h
  exact (Submodule.Quotient.mk_eq_zero A.toSubmodule).mp
    (vanishing_from_productRules q low equations i)

theorem generatedOn_four_eq_fixed (p : Placement 3 4) : generatedOn p = fixedAlgebra 4 := by
  apply le_antisymm (generatedOn_le_fixedAlgebra p)
  intro A hA
  change Fixed A at hA
  rw [fixed_four_expansion A hA]
  exact (generatedOn p).sum_mem (fun i _ =>
    (generatedOn p).smul_mem (fourOrbit_mem_generatedOn p i) _)

end
end AdditiveDichotomyRebuild.NativeTetrahedral
