import AdditiveDichotomyRebuild.NativeBinaryGLCocycleSwap
import CFSG.ClassicalGroups.Orthogonal.Simple

/-! The hyperbolic coordinates identified with the split form of CFSG. -/
namespace AdditiveDichotomyRebuild.NativeBinaryGLCocycle

open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open scoped commutatorElement

noncomputable section

abbrev CoordinateSpace (d : ℕ) := (Fin d ⊕ Fin d) → ZMod 2
abbrev CoordinateLinear (d : ℕ) := CoordinateSpace d ≃ₗ[ZMod 2] CoordinateSpace d

def coordinateEquiv (d : ℕ) : CoordinateSpace d ≃ₗ[ZMod 2] HyperbolicSpace d :=
  LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin d) (ZMod 2) (ZMod 2)

def toCoordinates (d : ℕ) : HyperbolicLinear d ≃* CoordinateLinear d where
  toFun g := (coordinateEquiv d).trans (g.trans (coordinateEquiv d).symm)
  invFun g := (coordinateEquiv d).symm.trans (g.trans (coordinateEquiv d))
  left_inv _ := LinearEquiv.ext fun _ => by
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  right_inv _ := LinearEquiv.ext fun _ => by
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  map_mul' _ _ := LinearEquiv.ext fun _ => by
    simp only [LinearEquiv.trans_apply, LinearEquiv.mul_apply, LinearEquiv.apply_symm_apply]

@[simp] theorem toCoordinates_apply {d : ℕ} (g : HyperbolicLinear d) (v : CoordinateSpace d) :
    toCoordinates d g v = (coordinateEquiv d).symm (g (coordinateEquiv d v)) := rfl

def coordinateLevi (d : ℕ) : BinaryGL d →* CoordinateLinear d :=
  (toCoordinates d).toMonoidHom.comp (levi d)

def coordinateSwap {d : ℕ} (s : Finset (Fin d)) : CoordinateLinear d :=
  toCoordinates d (swapOn s)

abbrev coordinateDoubleSwap {d : ℕ} (a b : Fin d) : CoordinateLinear d := coordinateSwap {a,b}

abbrev splitForm (d : ℕ) : QuadraticForm (ZMod 2) (CoordinateSpace d) := quadPlus d (ZMod 2)

abbrev splitOmega (d : ℕ) : Subgroup (CoordinateLinear d) := elementaryGroup (splitForm d)

theorem splitOmega_eq_commutator {d : ℕ} (hd : 3 ≤ d) :
    splitOmega d =
      ⁅TauCeti.QuadraticMap.orthogonalGroup (splitForm d),
        TauCeti.QuadraticMap.orthogonalGroup (splitForm d)⁆ :=
  (commutator_orthogonalGroup_quadPlus hd).symm

abbrev basisE {d : ℕ} (i : Fin d) : CoordinateSpace d := Pi.single (Sum.inl i) 1
abbrev basisF {d : ℕ} (i : Fin d) : CoordinateSpace d := Pi.single (Sum.inr i) 1

@[simp] theorem coordinateLevi_inl {d : ℕ} (g : BinaryGL d) (v : CoordinateSpace d) (i : Fin d) :
    coordinateLevi d g v (Sum.inl i) = natural d g (fun j => v (Sum.inl j)) i := rfl

@[simp] theorem coordinateLevi_inr {d : ℕ} (g : BinaryGL d) (v : CoordinateSpace d) (i : Fin d) :
    coordinateLevi d g v (Sum.inr i) = dual d g (fun j => v (Sum.inr j)) i := rfl

@[simp] theorem coordinateSwap_inl {d : ℕ} (s : Finset (Fin d)) (v : CoordinateSpace d) (i : Fin d) :
    coordinateSwap s v (Sum.inl i) = if i ∈ s then v (Sum.inr i) else v (Sum.inl i) := rfl

@[simp] theorem coordinateSwap_inr {d : ℕ} (s : Finset (Fin d)) (v : CoordinateSpace d) (i : Fin d) :
    coordinateSwap s v (Sum.inr i) = if i ∈ s then v (Sum.inl i) else v (Sum.inr i) := rfl

theorem coordinateLevi_mem_orthogonal {d : ℕ} (g : BinaryGL d) :
    coordinateLevi d g ∈ TauCeti.QuadraticMap.orthogonalGroup (splitForm d) := by
  apply TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr
  intro v
  simpa only [coordinateLevi_inl, coordinateLevi_inr, quadPlus_apply, dotProduct] using
    levi_preserves_pairing g (fun i => v (Sum.inl i)) (fun i => v (Sum.inr i))

theorem coordinateSwap_mem_orthogonal {d : ℕ} (s : Finset (Fin d)) :
    coordinateSwap s ∈ TauCeti.QuadraticMap.orthogonalGroup (splitForm d) := by
  apply TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr
  intro v
  change dotProduct (swapOn s (coordinateEquiv d v)).1 (swapOn s (coordinateEquiv d v)).2 =
    dotProduct (coordinateEquiv d v).1 (coordinateEquiv d v).2
  exact swapOn_preserves_pairing s _

end
end AdditiveDichotomyRebuild.NativeBinaryGLCocycle
