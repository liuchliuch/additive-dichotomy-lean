import AdditiveDichotomyRebuild.NativeParityTranspositionTrace
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Wire permutations on the original computational parity sectors. -/
namespace AdditiveDichotomyRebuild.NativeParitySectorWireAction

open GateSemantics ProjectiveTower NumberConservingTower NativeParityTranspositionTrace
noncomputable section
set_option backward.isDefEq.respectTransparency false

private def parityHead {d : ℕ} (e : Bit) (x : Bits d) : Bit :=
  ⟨(e.val + weight x) % 2, Nat.mod_lt _ (by decide)⟩

private theorem weight_cons {d : ℕ} (b : Bit) (x : Bits d) :
    weight (Fin.cons b x) = b.val + weight x := by
  simp [weight, Fin.sum_univ_succ]

/-- The omitted first bit is uniquely determined by the parity and the tail. -/
def parityLabelsEquivBits (d : ℕ) (e : Bit) : parityLabels (d+1) e ≃ Bits d where
  toFun x := Fin.tail x.val
  invFun x := ⟨Fin.cons (parityHead e x) x, by
    rw [weight_cons]
    have he := e.isLt
    change ((e.val + weight x) % 2 + weight x) % 2 = e.val
    omega⟩
  left_inv x := by
    apply Subtype.ext
    have hx : weight x.val % 2 = e.val := x.property
    have hw : weight x.val = (x.val 0).val + weight (Fin.tail x.val) := by
      conv_lhs => rw [← Fin.cons_self_tail x.val]
      exact weight_cons _ _
    rw [hw] at hx
    have he := e.isLt
    have hb := (x.val 0).isLt
    have h : parityHead e (Fin.tail x.val) = x.val 0 := Fin.ext (by
      change (e.val + weight (Fin.tail x.val)) % 2 = (x.val 0).val
      omega)
    change Fin.cons (parityHead e (Fin.tail x.val)) (Fin.tail x.val) = x.val
    rw [h, Fin.cons_self_tail]
  right_inv x := Fin.tail_cons _ _

theorem card_parityLabels (d : ℕ) (e : Bit) :
    Fintype.card (parityLabels (d+1) e) = 2^d := by
  rw [Fintype.card_congr (parityLabelsEquivBits d e)]
  simp [Bits, Bit]

instance parityLabels_nonempty {d : ℕ} {e : Bit} : Nonempty (parityLabels (d+1) e) :=
  ⟨(parityLabelsEquivBits d e).symm (fun _ => 0)⟩

/-- Active wire permutations acting on the original parity basis labels. -/
def parityWireAction {n : ℕ} (e : Bit) :
    Equiv.Perm (Fin n) →* Equiv.Perm (parityLabels n e) where
  toFun σ :=
    { toFun := fun x => ⟨wireAction σ x.val, wireAction_preserves_parity σ e x⟩
      invFun := fun x => ⟨wireAction σ⁻¹ x.val, wireAction_preserves_parity σ⁻¹ e x⟩
      left_inv := fun x => Subtype.ext ((wireAction σ).left_inv x.val)
      right_inv := fun x => Subtype.ext ((wireAction σ).right_inv x.val) }
  map_one' := by ext x; rfl
  map_mul' σ τ := by ext x; rfl

private theorem parityWireMatrix_unitary {n : ℕ} (e : Bit) (σ : Equiv.Perm (Fin n)) :
    Matrix.permMatrixHom (n := parityLabels n e) (R := ℂ) (parityWireAction e σ) ∈
      Matrix.unitaryGroup (parityLabels n e) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  change ((parityWireAction e σ)⁻¹.permMatrix ℂ) *
      ((parityWireAction e σ)⁻¹.permMatrix ℂ).conjTranspose = 1
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,  inv_mul_cancel,
    Matrix.permMatrix_one]

/-- The literal restricted physical wire permutations, as an actual
unitary representation on either parity sector. -/
def parityWirePermutation {n : ℕ} (e : Bit) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (parityLabels n e) ℂ where
  toFun σ := ⟨Matrix.permMatrixHom (parityWireAction e σ), parityWireMatrix_unitary e σ⟩
  map_one' := Subtype.ext ((Matrix.permMatrixHom.comp (parityWireAction e)).map_one)
  map_mul' σ τ := Subtype.ext ((Matrix.permMatrixHom.comp (parityWireAction e)).map_mul σ τ)

@[simp] theorem parityWirePermutation_val {n : ℕ} (e : Bit) (σ : Equiv.Perm (Fin n)) :
    (parityWirePermutation e σ).val = tensorZParityRestriction e (physicalPermutation σ) := by
  classical
  ext y x
  have he : x = (parityWireAction e σ).symm y ↔ y.val = wireAction σ x.val := by
    rw [Equiv.eq_symm_apply]
    exact ⟨fun h => congrArg Subtype.val h.symm, fun h => Subtype.ext h.symm⟩
  change (Equiv.Perm.permMatrix ℂ ((parityWireAction e σ).symm)) y x =
    if y.val = wireAction σ x.val then 1 else 0
  have he' : (parityWireAction e σ).symm y = x ↔ y.val = wireAction σ x.val :=
    eq_comm.trans he
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, he']

/-- The first two distinct wires yield an actual involution as soon as an
untouched third wire is available. -/
def paritySwap {d : ℕ} (e : Bit) (hd : 2 ≤ d) :
    Matrix.unitaryGroup (parityLabels (d+1) e) ℂ :=
  parityWirePermutation e (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)

theorem paritySwap_sq {d : ℕ} (e : Bit) (hd : 2 ≤ d) :
    paritySwap e hd ^ 2 = 1 := by
  rw [paritySwap, ← map_pow, pow_two, Equiv.swap_mul_self, map_one]

theorem paritySwap_trace_sq {d : ℕ} (e : Bit) (hd : 2 ≤ d) :
    ‖Matrix.trace (paritySwap e hd).val‖^2 = (2:ℝ)^(2*d-2) := by
  rw [paritySwap, parityWirePermutation_val]
  let a : Fin (d+1) := ⟨0, by omega⟩
  let b : Fin (d+1) := ⟨1, by omega⟩
  let c : Fin (d+1) := ⟨2, by omega⟩
  have hab : a ≠ b := by intro h; cases congrArg Fin.val h
  have hac : a ≠ c := by intro h; cases congrArg Fin.val h
  have hbc : b ≠ c := by intro h; cases congrArg Fin.val h
  rw [norm_trace_transposition_parity_sq e a b c hab hac hbc]
  congr 1
  omega

end
end AdditiveDichotomyRebuild.NativeParitySectorWireAction
