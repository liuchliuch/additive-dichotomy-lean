import CFSG.GroupTheory.GLnTwoSplitting.FirstCohomology
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! The binary linear and dual cocycle calculation for the hyperbolic Levi.
The vanishing theorem is the existing CFSG formalization in dimension at least four. -/
namespace AdditiveDichotomyRebuild.NativeBinaryGLCocycle

open Matrix
open CFSG.GroupTheory.GLnTwoSplitting (exists_eq_of_isCocycle two_sub two_add_self)

noncomputable section

abbrev BinarySpace (d : ℕ) := Fin d → ZMod 2
abbrev BinaryGL (d : ℕ) := GL (Fin d) (ZMod 2)

/-- The natural action on column vectors. -/
def natural (d : ℕ) : BinaryGL d ≃* (BinarySpace d ≃ₗ[ZMod 2] BinarySpace d) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

@[simp] theorem natural_apply {d : ℕ} (g : BinaryGL d) (v : BinarySpace d) :
    natural d g v = (g : Matrix (Fin d) (Fin d) (ZMod 2)).mulVec v := rfl

theorem natural_cocycle_coboundary {d : ℕ} (hd : 4 ≤ d)
    (c : BinaryGL d → BinarySpace d)
    (hc : ∀ g h, c (g * h) = c g + natural d g (c h)) :
    ∃ z : BinarySpace d, ∀ g, c g = natural d g z - z := by
  have hc1 : c 1 = 0 := by
    have h := hc 1 1
    simp only [one_mul, map_one] at h
    change c 1 = c 1 + c 1 at h
    exact (add_left_cancel (show c 1 + c 1 = c 1 + 0 by simpa using h.symm))
  obtain ⟨z,hz⟩ := exists_eq_of_isCocycle
    (E := BinarySpace d) (by simpa using hd)
    (natural d).toMonoidHom (fun f v h => (natural d).surjective (LinearEquiv.transvection h))
    c hc (fun g hg => (show g = 1 from (natural d).injective (hg.trans (map_one _).symm)) ▸ hc1)
  exact ⟨z, fun g => (hz g).trans (two_sub _ _).symm⟩

/-- The elementary matrix (I+E_{ij}) in the binary general linear group. -/
abbrev elementary {d : ℕ} (i j : Fin d) (hij : i ≠ j) : BinaryGL d :=
  Matrix.GeneralLinearGroup.transvection i j hij 1

theorem elementary_apply {d : ℕ} (i j : Fin d) (hij : i ≠ j) (v : BinarySpace d) :
    natural d (elementary i j hij) v = v + Pi.single i (v j) := by
  rw [natural_apply]
  change (Matrix.transvection i j (1 : ZMod 2)).mulVec v = _
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq, one_mul]
  congr 1
  ext k
  by_cases hk : k = i <;> simp [hk, smul_eq_mul]

theorem elementary_cocycle_coboundary {d : ℕ} (hd : 4 ≤ d)
    (c : BinaryGL d → BinarySpace d)
    (hc : ∀ g h, c (g * h) = c g + natural d g (c h)) :
    ∃ z : BinarySpace d, ∀ (i j : Fin d) (hij : i ≠ j), c (elementary i j hij) = Pi.single i (z j) := by
  obtain ⟨z,hz⟩ := natural_cocycle_coboundary hd c hc
  refine ⟨z, fun i j hij => ?_⟩
  rw [hz, elementary_apply, add_comm z, add_sub_cancel_right]

private def inverseTransposeUnit {d : ℕ} (g : BinaryGL d) : BinaryGL d where
  val := (g⁻¹ : BinaryGL d).val.transpose
  inv := g.val.transpose
  val_inv := by rw [← Matrix.transpose_mul, g.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, g.inv_mul, Matrix.transpose_one]

/-- The inverse-transpose automorphism used for the dual coordinates. -/
def inverseTranspose (d : ℕ) : BinaryGL d ≃* BinaryGL d where
  toFun := inverseTransposeUnit
  invFun := inverseTransposeUnit
  left_inv g := Units.ext (Matrix.transpose_transpose g.val)
  right_inv g := Units.ext (Matrix.transpose_transpose g.val)
  map_mul' g h := Units.ext (by simp [inverseTransposeUnit, _root_.mul_inv_rev, Matrix.transpose_mul])

@[simp] theorem inverseTranspose_matrix {d : ℕ} (g : BinaryGL d) :
    (inverseTranspose d g).val = (g⁻¹ : BinaryGL d).val.transpose := rfl

/-- The dual action in the dual coordinates of the standard column basis. -/
def dual (d : ℕ) : BinaryGL d ≃* (BinarySpace d ≃ₗ[ZMod 2] BinarySpace d) :=
  (inverseTranspose d).trans (natural d)

@[simp] theorem dual_apply {d : ℕ} (g : BinaryGL d) (v : BinarySpace d) :
    dual d g v = ((g⁻¹ : BinaryGL d).val.transpose).mulVec v := by
  change natural d (inverseTranspose d g) v = _
  rw [natural_apply, inverseTranspose_matrix]

theorem dual_cocycle_coboundary {d : ℕ} (hd : 4 ≤ d)
    (c : BinaryGL d → BinarySpace d)
    (hc : ∀ g h, c (g * h) = c g + dual d g (c h)) :
    ∃ z : BinarySpace d, ∀ g, c g = dual d g z - z := by
  let f := (inverseTranspose d).symm
  have hf (g : BinaryGL d) : dual d (f g) = natural d g := by
    change natural d (inverseTranspose d ((inverseTranspose d).symm g)) = _
    rw [MulEquiv.apply_symm_apply]
  obtain ⟨z,hz⟩ := natural_cocycle_coboundary hd (c ∘ f) (by
    intro g h
    simp only [Function.comp_apply, map_mul, hc, hf])
  refine ⟨z, fun g => ?_⟩
  have h := hz (inverseTranspose d g)
  simpa only [Function.comp_apply, f, MulEquiv.symm_apply_apply, dual, MulEquiv.trans_apply] using h

theorem levi_cocycle_coboundary {d : ℕ} (hd : 4 ≤ d)
    (c : BinaryGL d → BinarySpace d × BinarySpace d)
    (hc : ∀ g h, c (g * h) = c g +
      (natural d g (c h).1, dual d g (c h).2)) :
    ∃ z : BinarySpace d × BinarySpace d, ∀ g,
      c g = (natural d g z.1, dual d g z.2) - z := by
  obtain ⟨x,hx⟩ := natural_cocycle_coboundary hd (fun g => (c g).1)
    (fun g h => congrArg Prod.fst (hc g h))
  obtain ⟨y,hy⟩ := dual_cocycle_coboundary hd (fun g => (c g).2)
    (fun g h => congrArg Prod.snd (hc g h))
  exact ⟨(x,y), fun g => Prod.ext (hx g) (hy g)⟩


/-- The Levi action preserves the evaluation pairing of the hyperbolic form. -/
theorem levi_preserves_pairing {d : ℕ} (g : BinaryGL d) (x y : BinarySpace d) :
    dotProduct (natural d g x) (dual d g y) = dotProduct x y := by
  rw [natural_apply, dual_apply, Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]
  rw [g.inv_mul, Matrix.one_mulVec, dotProduct_comm]

theorem natural_fixed_eq_zero {d : ℕ} (hd : 2 ≤ d) (v : BinarySpace d)
    (hv : ∀ g, natural d g v = v) : v = 0 := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  funext j
  obtain ⟨i,hi⟩ := exists_ne j
  have he := congrFun (hv (elementary i j hi)) i
  rw [elementary_apply] at he
  have h : v i + v j = v i + 0 := by simpa using he
  exact add_left_cancel h

theorem dual_fixed_eq_zero {d : ℕ} (hd : 2 ≤ d) (v : BinarySpace d)
    (hv : ∀ g, dual d g v = v) : v = 0 := by
  apply natural_fixed_eq_zero hd
  intro g
  have h := hv ((inverseTranspose d).symm g)
  simpa only [dual, MulEquiv.trans_apply, MulEquiv.apply_symm_apply] using h

theorem levi_fixed_eq_zero {d : ℕ} (hd : 2 ≤ d) (v : BinarySpace d × BinarySpace d)
    (hv : ∀ g, (natural d g v.1, dual d g v.2) = v) : v = 0 :=
  Prod.ext (natural_fixed_eq_zero hd v.1 (fun g => congrArg Prod.fst (hv g)))
    (dual_fixed_eq_zero hd v.2 (fun g => congrArg Prod.snd (hv g)))

theorem levi_existsUnique_affine_fixed {d : ℕ} (hd : 4 ≤ d)
    (c : BinaryGL d → BinarySpace d × BinarySpace d)
    (hc : ∀ g h, c (g * h) = c g + (natural d g (c h).1, dual d g (c h).2)) :
    ∃! z : BinarySpace d × BinarySpace d, ∀ g, (natural d g z.1, dual d g z.2) + c g = z := by
  obtain ⟨z,hz⟩ := levi_cocycle_coboundary hd c hc
  have hfixed : ∀ g, (natural d g z.1, dual d g z.2) + c g = z := by
    intro g
    rw [hz g, two_sub, ← add_assoc, two_add_self, zero_add]
  refine ⟨z, hfixed, fun w hw => sub_eq_zero.mp (levi_fixed_eq_zero (by omega) (w-z) ?_)⟩
  intro g
  calc
    _ = (natural d g w.1, dual d g w.2) - (natural d g z.1, dual d g z.2) := by
      exact Prod.ext (map_sub (natural d g) _ _) (map_sub (dual d g) _ _)
    _ = ((natural d g w.1, dual d g w.2) + c g) - ((natural d g z.1, dual d g z.2) + c g) := by
      abel
    _ = w-z := by rw [hw, hfixed]

end
end AdditiveDichotomyRebuild.NativeBinaryGLCocycle
