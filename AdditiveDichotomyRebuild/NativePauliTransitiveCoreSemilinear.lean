import AdditiveDichotomyRebuild.NativeParityPrimeCoreRecognition
import CFSG.GroupTheory.SteinbergBKSemilinearFixedBasis

/-! The displacement rank of an involution distinguishes field-linear
and genuinely semilinear actions. Apply this distinction to the original
rank-two Pauli action of a physical wire transposition. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativePauliNormalizerTrace NativeParityPrimeCore
open CFSG.GroupTheory.SteinbergBK
open Module
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

section Semilinear

variable {F V : Type*} [Field F] [Algebra (ZMod 2) F]
  [FiniteDimensional (ZMod 2) F] [AddCommGroup V] [Module (ZMod 2) V] [Module F V]
  [FiniteDimensional (ZMod 2) V] [FiniteDimensional F V] [IsScalarTower (ZMod 2) F V]

private theorem binaryField_card : Nat.card F = 2 ^ finrank (ZMod 2) F := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]

omit [FiniteDimensional (ZMod 2) V] in
/-- Scalar restriction multiplies displacement rank by the field degree. -/
theorem extension_degree_dvd_linear_displacement (u : V ≃ₗ[F] V) :
    finrank (ZMod 2) F ∣
      finrank (ZMod 2) ((u.toLinearMap.restrictScalars (ZMod 2)) - LinearMap.id).range := by
  let D := u.toLinearMap - LinearMap.id
  have hD : D.restrictScalars (ZMod 2) = u.toLinearMap.restrictScalars (ZMod 2) - LinearMap.id :=
    LinearMap.ext fun _ => rfl
  rw [← hD,LinearMap.range_restrictScalars]
  change finrank (ZMod 2) F ∣ finrank (ZMod 2) D.range
  rw [← Module.finrank_mul_finrank (ZMod 2) F D.range]
  exact dvd_mul_right _ _

/-- Over any finite field extension, a genuinely semilinear involution
moves half the binary dimension. Axiom Math supplies the exact fixed
cardinality on the original module. -/
theorem genuinely_semilinear_displacement_rank (u : V ≃ₗ[ZMod 2] V)
    (hu : Function.Involutive u) (σ : F ≃+* F) (hn : σ ≠ 1)
    (hσ : ∀ (c : F) (v : V), u (c • v) = σ c • u v)
    {d : ℕ} (hd : 0 < d) (hV : finrank (ZMod 2) V = 2*d) :
    finrank (ZMod 2) (u.toLinearMap - LinearMap.id).range = d := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank (ZMod 2) V)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have hσ₂ : σ ^ 2 = 1 := by
    ext c
    change σ (σ c) = c
    apply smul_left_injective F hv
    change σ (σ c) • v = c • v
    calc
      _ = σ (σ c) • u (u v) := by rw [hu]
      _ = u (σ c • u v) := (hσ (σ c) (u v)).symm
      _ = _ := by rw [← hσ c v,hu]
  have horder : orderOf σ = 2 := orderOf_eq_prime hσ₂ hn
  have hfpos : 1 ≤ finrank (ZMod 2) F := Module.finrank_pos
  let C := semilinearFixedSubmodule σ u.toAddEquiv hσ
  obtain ⟨_,_,b,b₀,_,_,_,hcard⟩ := coprime_finite_field_semilinear_fixed_basis
    Nat.prime_two hfpos (binaryField_card (F := F)) σ horder (V := V)
    (m := finrank F V) rfl u.toAddEquiv hσ (by
      intro x
      exact hu x)
  have hC : Nat.card C = 2 ^ d := by
    have he : finrank (ZMod 2) F * finrank F V = 2*d := by
      rw [Module.finrank_mul_finrank,hV]
    change Nat.card C = _ at hcard ⊢
    rw [he,show 2*d/2=d by omega] at hcard
    exact hcard
  let D := u.toLinearMap - LinearMap.id
  let equivalence : C ≃ D.ker :=
    { toFun := fun x => ⟨x.val,LinearMap.mem_ker.mpr (sub_eq_zero.mpr x.property)⟩
      invFun := fun x => ⟨x.val,sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hk := (Nat.card_congr equivalence).symm.trans hC
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod] at hk
  have hk' := Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) hk
  have hdim := D.finrank_range_add_finrank_ker
  change finrank (ZMod 2) D.range = d
  omega

/-- A rank-two involution on a binary space of dimension `2*d`, `d>2`,
can be semilinear only with trivial companion automorphism. Its field
degree consequently divides two. -/
theorem extension_degree_dvd_two_of_rank_two (u : V ≃ₗ[ZMod 2] V)
    (hu : Function.Involutive u) (σ : F ≃+* F)
    (hσ : ∀ (c : F) (v : V), u (c • v) = σ c • u v)
    {d : ℕ} (hd : 2 < d) (hV : finrank (ZMod 2) V = 2*d)
    (hr : finrank (ZMod 2) (u.toLinearMap - LinearMap.id).range = 2) :
    σ = 1 ∧ finrank (ZMod 2) F ∣ 2 := by
  by_cases h : σ = 1
  · refine ⟨h,?_⟩
    let a : V ≃ₗ[F] V := u.toAddEquiv.toLinearEquiv (fun c x => by
      have he := hσ c x
      rw [h] at he
      exact he)
    have ha : a.toLinearMap.restrictScalars (ZMod 2) = u.toLinearMap := LinearMap.ext fun _ => rfl
    have hs := extension_degree_dvd_linear_displacement a
    rwa [ha,hr] at hs
  · exact False.elim (by have ha := genuinely_semilinear_displacement_rank u hu σ h hσ (by omega) hV; omega)

end Semilinear

open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction

variable {P F : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p * p = 1)] [FiniteDimensional (ZMod 2) (Additive P)]
  [Field F] [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F]
  [Module F (Additive P)] [FiniteDimensional F (Additive P)] [IsScalarTower (ZMod 2) F (Additive P)]
  {d : ℕ} {e : Bit}
variable (s : System P (parityLabels (d+1) e))
    (L : Subgroup (SectorUnitary d e))
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((NativeExtraspecialPauliFrameProjective.labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation e τ ∈ L)

theorem physical_label_dimension (s : System P (parityLabels (d+1) e)) :
    finrank (ZMod 2) (Additive P) = 2*d := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive P)
  change Nat.card P = Nat.card (ZMod 2) ^ finrank (ZMod 2) (Additive P) at h
  rw [Nat.card_eq_fintype_card,Nat.card_zmod,s.cardinality,card_parityLabels,← pow_mul,Nat.mul_comm d 2] at h
  exact (Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) h).symm

include hperm

/-- The actual Pauli quotient cannot have any semilinear model whose
field degree exceeds two. This uses the original physical permutation,
independently of any index bound on a proposed field-linear core. -/
theorem field_degree_dvd_two_of_semilinear_quotient (hd : 2 < d)
    (hsem : ∀ g : PauliQuotient s L hN, ∃ σ : F ≃+* F,
      ∀ (c : F) (x : Additive P), binaryAction g.val (c • x) = σ c • binaryAction g.val x) :
    finrank (ZMod 2) F ∣ 2 := by
  let g := swapElement L hperm (by omega)
  let v := pauliAction s L hN g
  let a := (labelLinearAction v).toLinearEquiv
  have hσ : ∃ σ : F ≃+* F, ∀ (c : F) (x : Additive P), a (c • x) = σ c • a x :=
    hsem ⟨v,⟨g,rfl⟩⟩
  obtain ⟨σ,hσ⟩ := hσ
  have hv : v ^ 2 = 1 := by
    change (pauliAction s L hN g) ^ 2 = 1
    rw [← map_pow,swapElement_sq,map_one]
  have ha : Function.Involutive a := by
    intro x
    have hh := congrArg (fun τ : MulAut P => Additive.ofMul (τ x.toMul)) hv
    rw [pow_two] at hh
    exact hh
  have hr : finrank (ZMod 2) (a.toLinearMap - LinearMap.id).range = 2 :=
    rank_pauliAction_swap s L hN hperm (by omega)
  exact (extension_degree_dvd_two_of_rank_two a ha σ hσ hd (physical_label_dimension s) hr).2

/-- The proper extension-field symplectic model at an odd prime width,
and the one-dimensional Singer semilinear model, both have field degree
at least that prime and cannot be the actual Pauli quotient. -/
theorem no_large_semilinear_quotient (hd : 2 < d) (hF : 2 < finrank (ZMod 2) F)
    (hsem : ∀ g : PauliQuotient s L hN, ∃ σ : F ≃+* F,
      ∀ (c : F) (x : Additive P), binaryAction g.val (c • x) = σ c • binaryAction g.val x) : False := by
  have hh := Nat.le_of_dvd (by decide : 0 < 2) (field_degree_dvd_two_of_semilinear_quotient s L hN hperm hd hsem)
  omega

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
