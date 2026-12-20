import AdditiveDichotomyRebuild.NativeSocleSimpleFactors
import Mathlib.Algebra.Group.Shrink

/-! Universe lowering of actual finite simple groups. This preserves the
actual group by an explicit multiplicative equivalence and allows the
Type-zero external CFSG theorem to cover arbitrary source universes. -/
namespace AdditiveDichotomyRebuild.NativeSocleCFSGUniverse
noncomputable section
set_option maxHeartbeats 1500000

/-- Every finite simple group has an actually isomorphic Type-zero model,
with simplicity transported rather than assumed separately. -/
theorem finite_simple_type_zero_model (H : Type*) [Group H] [Finite H] [IsSimpleGroup H] :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (_ : IsSimpleGroup K), Nonempty (H ≃* K) := by
  letI : Fintype H := Fintype.ofFinite H
  letI : Small.{0} H := small_map (Fintype.equivFin H)
  let e : Shrink.{0} H ≃* H := Shrink.mulEquiv
  haveI : Finite (Shrink.{0} H) := Finite.of_injective e e.injective
  haveI : IsSimpleGroup (Shrink.{0} H) := e.isSimpleGroup
  exact ⟨Shrink.{0} H, inferInstance, inferInstance, inferInstance, ⟨e.symm⟩⟩

/-- Noncommutativity is preserved when the actual factor is replaced by
its classified model. -/
theorem nonabelian_of_mulEquiv {H K : Type*} [Group H] [Group K]
    (e : H ≃* K) (hH : ¬ IsMulCommutative H) : ¬ IsMulCommutative K := by
  intro hK
  apply hH
  apply IsMulCommutative.of_comm
  intro x y
  apply e.injective
  rw [map_mul, map_mul]
  exact isMulCommutative_iff.mp hK (e x) (e y)

/-- Assemble common models for the actual factors through their internally
proved external-product equivalence. -/
theorem common_factor_power {H K : Type*} [Group H] [Group K]
    (h : NativeSocleSimpleFactors.Factorization H)
    (hK : ∀ i : NativeSocleSimpleFactorsProduct.Factor H, Nonempty (i.val ≃* K)) :
    Nonempty ((NativeSocleSimpleFactorsProduct.Factor H → K) ≃* H) := by
  obtain ⟨eprod⟩ := h.2.2.2
  exact ⟨(MulEquiv.piCongrRight (fun i : NativeSocleSimpleFactorsProduct.Factor H =>
    (Classical.choice (hK i)).symm)).trans eprod⟩

end
end AdditiveDichotomyRebuild.NativeSocleCFSGUniverse
