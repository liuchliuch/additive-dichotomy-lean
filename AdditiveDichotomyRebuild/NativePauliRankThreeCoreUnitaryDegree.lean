import AdditiveDichotomyRebuild.NativePauliTwoBlockSUBinaryDegree
import CFSG.LieType.Universal.Unitary.Comparison

/-! The binary degree bound for the actual projective group PSU over the
four-element field, including the cases where SU has scalar center. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Representation Module
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits CFSG.Assembly.LowTwoRank
open NativeCFSGUnitaryModularDegrees NativePauliTwoBlockSUBinaryDegree
open NativePauliTwoBlockSUTraceWitness NativePauliTwoBlockSUScalarDescent
open scoped MatrixGroups TensorProduct Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
local instance rankThreeUnitaryPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def standardToProjectiveSU {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}
    (hF : Nat.card F = 4) : StandardSU F n →* StatedProj (StatedSU n 2 F) :=
  (QuotientGroup.mk' ((StatedScalars (Fin n) F).subgroupOf (StatedSU n 2 F))).comp
    (equivStatedSU (p := 2) (f := 1) (show Nat.card F = (2^1)^2 by simpa using hF) n).toMonoidHom

private theorem nonbinary_trace_not_projectively_trivial {F : Type}
    [Field F] [Finite F] [CharP F 2] {n : ℕ}
    (hF : Nat.card F = 4) (heven : Even n) {g : StandardSU F n}
    (h : (Matrix.trace (suNatural g))^2 ≠ Matrix.trace (suNatural g)) :
    standardToProjectiveSU hF g ≠ 1 := by
  classical
  intro hg
  let hF' : Nat.card F = (2^1)^2 := by simpa using hF
  let θ := equivStatedSU (p := 2) (f := 1) hF' n
  let S := (StatedScalars (Fin n) F).subgroupOf (StatedSU n 2 F)
  have hS : θ g ∈ S := (QuotientGroup.eq_one_iff _).mp hg
  obtain ⟨c,hc⟩ := Subgroup.mem_subgroupOf.mp hS
  let P := (exists_wittMatrix (p := 2) (f := 1) hF' n).choose
  have hθ : ((θ g : StatedSU n 2 F) : GL (Fin n) F) = P * (g : GL (Fin n) F) * P⁻¹ := rfl
  have htrace : Matrix.trace (suNatural g) =
      Matrix.trace (((θ g : StatedSU n 2 F) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
    have hP : ((P⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * (P : Matrix (Fin n) (Fin n) F) = 1 := by
      rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
    rw [hθ,Units.val_mul,Units.val_mul,Matrix.trace_mul_comm,← Matrix.mul_assoc,hP,Matrix.one_mul]
    rfl
  have hnzero : (n : F) = 0 :=
    (CharP.cast_eq_zero_iff F 2 n).mpr (even_iff_two_dvd.mp heven)
  rw [← hc,Matrix.GeneralLinearGroup.coe_scalar] at htrace
  have hz : Matrix.trace (suNatural g) = 0 := by
    rw [htrace]
    simp [Matrix.trace,Matrix.scalar_apply,nsmul_eq_mul,hnzero]
  exact h (by simp [hz])

/-- Any faithful binary representation of the actual projective
four-element-field special unitary group of even degree has binary
dimension at least twice the natural degree. -/
theorem binary_even_psu_finrank_ge_twice {F V : Type} [Field F] [Finite F] [CharP F 2]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {n : ℕ} (hn : 5 ≤ n) (heven : Even n) (hF : Nat.card F = 4)
    (ρ : Representation (ZMod 2) (StatedProj (StatedSU n 2 F)) V) (hρ : Function.Injective ρ) :
    2*n ≤ finrank (ZMod 2) V := by
  by_contra! hd
  let r := ρ.comp (standardToProjectiveSU (n := n) hF)
  obtain ⟨g,hcube,h₁,h₂⟩ := exists_su_trace_witness_inverse hF
    (le_trans (by decide : 3 ≤ 5) hn)
  have hg : r g ≠ 1 := by
    rw [← map_one ρ]
    exact fun h => nonbinary_trace_not_projectively_trivial hF heven h₁ (hρ h)
  have hσ := extendBinary_ne_one r g hg
  have hdim : finrank BinaryClosure (BinaryClosure ⊗[Binary] V) < 2*n := by
    rwa [Module.finrank_baseChange]
  have hsimple : SimpleActionTraceObstruction (K := BinaryClosure) g n := by
    intro U _ _ _ τ _ hτ hτdim
    exact simple_su_trace_not_fixed hF hn g h₁ h₂ τ hτ
      (hτdim.trans_le (choose_two_ge_mul_width (k := 2) (by omega)))
  exact (trace_square_ne_of_small g hcube n (simple_su_lower_bound hF hn g) hsimple hσ hdim)
    (extendBinary_trace_fixed r g)

/-- This rules out the even-degree upper parameter (n=d+1) without
assuming that the ordinary special unitary group's center is trivial. -/
theorem no_psu_at_even_degree_one_above_binary_half_rank
    {F V : Type} [Field F] [Finite F] [CharP F 2]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {d : ℕ} (hd : 4 ≤ d) (hOdd : Odd d) (hF : Nat.card F = 4)
    (ρ : Representation (ZMod 2) (StatedProj (StatedSU (d+1) 2 F)) V) (hρ : Function.Injective ρ)
    (hV : finrank (ZMod 2) V = 2*d) : False := by
  have hEven : Even (d+1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hOdd)
  have hle := binary_even_psu_finrank_ge_twice (by omega : 5 ≤ d+1) hEven hF ρ hρ
  omega

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
