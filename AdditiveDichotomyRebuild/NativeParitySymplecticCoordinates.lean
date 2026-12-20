import AdditiveDichotomyRebuild.NativeParitySymplecticPairing
import AdditiveDichotomyRebuild.NativeExtraspecialPauliFrameBilinear

/-! Standard split coordinates for the actual Pauli commutator pairing,
with the number of hyperbolic pairs derived from the physical dimension. -/
namespace AdditiveDichotomyRebuild.NativeParitySymplecticRefinements

open GateSemantics NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)]

private def labelEquivOfLinear {d : ℕ}
    (e : HyperbolicSpace d ≃ₗ[ZMod 2] Additive P) : Label d ≃* P where
  toFun x := (e x.toAdd).toMul
  invFun p := Multiplicative.ofAdd (e.symm (Additive.ofMul p))
  left_inv x := congrArg Multiplicative.ofAdd (e.symm_apply_apply x.toAdd)
  right_inv p := congrArg Additive.toMul (e.apply_symm_apply (Additive.ofMul p))
  map_mul' x y := congrArg Additive.toMul (e.map_add x.toAdd y.toAdd)

theorem exists_standard_pauli_coordinates {d : ℕ} (s : System P (Bits d)) :
    ∃ a : Label d ≃* P, ∀ x y : HyperbolicSpace d,
      binaryValue s (a (Multiplicative.ofAdd x)) (a (Multiplicative.ofAdd y)) =
        polar (hyperbolicForm d) x y := by
  classical
  obtain ⟨b,hll,hrr,hlr,hrl⟩ := physical_symplectic_basis s
  let e := b.equivFun.symm
  let c := Pi.basisFun (ZMod 2) (Fin d ⊕ Fin d)
  have hE (i : Fin d ⊕ Fin d) : e (c i) = b i := by
    apply b.equivFun.injective
    change b.equivFun (b.equivFun.symm (c i)) = b.equivFun (b i)
    rw [LinearEquiv.apply_symm_apply]
    ext j
    simp only [c,Pi.basisFun_apply,Basis.equivFun_self,Pi.single_apply]
    exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
  have hb : LinearMap.compl₁₂ (form s) e.toLinearMap e.toLinearMap =
      polarBilin (splitForm d) := by
    apply c.ext
    intro i
    apply c.ext
    intro j
    rw [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hE i, hE j, polarBilin_apply_apply]
    apply sign_injective
    simp only [form_apply,sign_binaryValue,c,Pi.basisFun_apply]
    rcases i with i | i <;> rcases j with j | j
    · rw [hll,polar_single_inl_quadPlus]
      simp
    · rw [hlr,polar_single_inl_quadPlus]
      by_cases h : i = j <;> simp [h]
    · rw [hrl,polar_single_inr_quadPlus]
      by_cases h : i = j <;> simp [h]
    · rw [hrr,polar_single_inr_quadPlus]
      simp
  let a := labelEquivOfLinear ((coordinateEquiv d).symm.trans e)
  refine ⟨a,fun x y => ?_⟩
  have h := congrArg (fun B : LinearMap.BilinForm (ZMod 2) (CoordinateSpace d) =>
    B ((coordinateEquiv d).symm x) ((coordinateEquiv d).symm y)) hb
  have hp : polar (hyperbolicForm d) x y =
      polar (splitForm d) ((coordinateEquiv d).symm x) ((coordinateEquiv d).symm y) := by
    simp only [polar,hyperbolicForm_apply,map_add]
  rw [hp]
  exact h

end
end AdditiveDichotomyRebuild.NativeParitySymplecticRefinements
