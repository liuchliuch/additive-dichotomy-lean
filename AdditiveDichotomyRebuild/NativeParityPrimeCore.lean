import AdditiveDichotomyRebuild.NativeParitySectorWireAction
import AdditiveDichotomyRebuild.NativePauliSemilinearInvolution

/-! The field-semilinear alternative is incompatible with an actual
physical transposition on a tensor-Z parity sector. -/
namespace AdditiveDichotomyRebuild.NativeParityPrimeCore

open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace NativePauliSemilinearInvolution
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Module (ZMod 2) (Additive P)] [FiniteDimensional (ZMod 2) (Additive P)]
  {d : ℕ} {e : Bit}

abbrev SectorUnitary (d : ℕ) (e : Bit) :=
  Matrix.unitaryGroup (parityLabels (d+1) e) ℂ

private theorem pauli_finrank (s : System P (parityLabels (d+1) e)) :
    Module.finrank (ZMod 2) (Additive P) = 2*d := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive P)
  change Nat.card P = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) (Additive P) at h
  rw [Nat.card_eq_fintype_card, Nat.card_zmod, s.cardinality, card_parityLabels,
    ← pow_mul, Nat.mul_comm d 2] at h
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2) h).symm

variable (s : System P (parityLabels (d+1) e))
    (L : Subgroup (SectorUnitary d e))
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))

/-- The conjugation action of the original sector group on its represented
Pauli labels. Its image is the actual Pauli quotient action. -/
def pauliAction : L →* MulAut P :=
  let R := (labelProjective s).range
  let N := Subgroup.normalizer (R : Set _)
  let a : L →* N :=
    ((project.comp Unitary.toUnits).comp L.subtype).codRestrict N hN
  let m := MonoidHom.ofInjective (f := labelProjective s)
    (projective_representatives_injective s)
  (MulAut.congr m.symm).toMonoidHom.comp (R.normalizerMonoidHom.comp a)

abbrev PauliQuotient := (pauliAction s L hN).range

omit [Module (ZMod 2) (Additive P)] [FiniteDimensional (ZMod 2) (Additive P)] in
@[simp] theorem pauliAction_apply (g : L) :
    pauliAction s L hN g = labelActionOfNormalizer s (Unitary.toUnits g.val) (hN g) :=
  rfl

omit [Module (ZMod 2) (Additive P)] [FiniteDimensional (ZMod 2) (Additive P)] in
/-- The kernel consists exactly of elements whose projective matrices
lie in the represented Pauli subgroup. -/
theorem pauliAction_ker :
    (pauliAction s L hN).ker = (labelProjective s).range.comap
      ((project.comp Unitary.toUnits).comp L.subtype) := by
  let R := (labelProjective s).range
  have hR : R = projectivePauli s := by
    apply SetLike.coe_injective
    exact (projectivePauli_eq_range s).symm
  have hk : R.normalizerMonoidHom.ker =
      R.subgroupOf (Subgroup.normalizer (R : Set _)) := by
    rw [hR, normalizer_action_kernel]
  ext g
  let m := MonoidHom.ofInjective (f := labelProjective s)
    (projective_representatives_injective s)
  let u : Subgroup.normalizer (R : Set _) := ⟨project (Unitary.toUnits g.val), hN g⟩
  change MulAut.congr m.symm (R.normalizerMonoidHom u) = 1 ↔ u.val ∈ R
  rw [← map_one (MulAut.congr m.symm), (MulAut.congr m.symm).injective.eq_iff]
  change u ∈ R.normalizerMonoidHom.ker ↔ u.val ∈ R
  rw [hk]
  rfl

/-- The actual action image is isomorphic to the sector group modulo
the full preimage of its projective Pauli subgroup. -/
def pauliQuotientEquiv :
    L ⧸ (pauliAction s L hN).ker ≃* PauliQuotient s L hN :=
  QuotientGroup.quotientKerEquivRange (pauliAction s L hN)

variable (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation e σ ∈ L)
    (hd : 2 ≤ d)

def swapElement : L :=
  ⟨paritySwap e hd, hperm _⟩

theorem swapElement_sq : swapElement L hperm hd ^ 2 = 1 := by
  apply Subtype.ext
  exact paritySwap_sq e hd

/-- The actual label action of the physical transposition has displacement
rank two. The binary dimension and all trace data come from its sector. -/
theorem rank_pauliAction_swap :
    Module.finrank (ZMod 2)
      (binaryAction (pauliAction s L hN (swapElement L hperm hd)) - LinearMap.id).range = 2 := by
  let g := swapElement L hperm hd
  let U := Unitary.toUnits g.val
  have hU : FiniteFormExtension.IsUnitaryMatrix (U : Mat (parityLabels (d+1) e)) := by
    exact ⟨Matrix.mem_unitaryGroup_iff'.mp g.val.property,
      Matrix.mem_unitaryGroup_iff.mp g.val.property⟩
  have hr : 2 ≤ Module.finrank (ZMod 2) (Additive P) := by
    rw [pauli_finrank s]
    omega
  have ht : ‖Matrix.trace (U : Mat (parityLabels (d+1) e))‖^2 =
      (2:ℝ)^(Module.finrank (ZMod 2) (Additive P)-2) := by
    rw [pauli_finrank s]
    exact paritySwap_trace_sq e hd
  rw [pauliAction_apply]
  exact rank_labelActionOfNormalizer_sub_id_eq_two s U (hN g) hU hr ht

variable {F : Type*} [Field F] [CharP F 2] [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F] [Module F (Additive P)]
    [FiniteDimensional F (Additive P)] [IsScalarTower (ZMod 2) F (Additive P)]

include hperm in
/-- A Pauli quotient of a group containing the physical wire permutations
cannot have a normal field-linear subgroup of odd index on the extension
field of order `2^d`, for `d > 2`. The transposition and its nontrivial
involution on the quotient are constructed within the original group. -/
theorem no_odd_index_field_linear_core (hlarge : 2 < d) (hF : Nat.card F = 2^d)
    (K : Subgroup (PauliQuotient s L hN)) [K.Normal]
    (hodd : Odd (Nat.card (PauliQuotient s L hN ⧸ K)))
    (hlinear : ∀ g : K, ∃ u : Additive P ≃ₗ[F] Additive P,
      binaryAction g.val.val = u.toLinearMap.restrictScalars (ZMod 2)) : False := by
  have hd : 2 ≤ d := by omega
  let v := (pauliAction s L hN).rangeRestrict (swapElement L hperm hd)
  have hv : v^2 = 1 := by
    change ((pauliAction s L hN).rangeRestrict (swapElement L hperm hd)) ^ 2 = 1
    rw [← map_pow, swapElement_sq, map_one]
  have hmem : v ∈ K := involution_mem_of_odd_quotient K hodd v hv
  obtain ⟨u, hmodel⟩ := hlinear ⟨v, hmem⟩
  have hmodel' (x : Additive P) : binaryAction v.val x = u x :=
    congrArg (fun f : Additive P →ₗ[ZMod 2] Additive P => f x) hmodel
  have hu : u^2 = 1 := by
    have hv' := congrArg Subtype.val hv
    ext x
    have hx := congrArg (fun a : MulAut P => Additive.ofMul (a x.toMul)) hv'
    change Additive.ofMul (v.val (v.val x.toMul)) = x at hx
    change u (u x) = x
    rw [← hmodel' x, ← hmodel' (binaryAction v.val x)]
    exact hx
  have hr := rank_pauliAction_swap s L hN hperm hd
  change Module.finrank (ZMod 2) (binaryAction v.val - LinearMap.id).range = 2 at hr
  have hne : u ≠ 1 := by
    intro h
    have hzero : binaryAction v.val - LinearMap.id = 0 := by
      rw [hmodel, h]
      exact sub_self _
    rw [hzero, LinearMap.range_zero, finrank_bot] at hr
    omega
  have hfield : Module.finrank (ZMod 2) F = d := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [hF, Nat.card_zmod] at h
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2) h).symm
  have hV : Module.finrank F (Additive P) = 2 := by
    apply Nat.mul_left_cancel (show 0 < d by omega)
    rw [← hfield, Module.finrank_mul_finrank, pauli_finrank s, hfield, Nat.mul_comm]
  rw [hmodel, binary_displacement_rank u hV hu hne hF] at hr
  omega

end
end AdditiveDichotomyRebuild.NativeParityPrimeCore
