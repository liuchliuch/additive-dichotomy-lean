import AdditiveDichotomyRebuild.NativePauliTransitiveCoreCommutant
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSemilinear

/-! In degree two the trace to the binary field is invariant under every
companion automorphism. A transitive symplectic action consequently descends
its alternating form to the quadratic extension. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module
open CFSG.LocalAnalysis.ComponentInitial
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F]

omit [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F] in
private theorem square_fixed_iff (x : F) : x^2 = x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    simpa only [sub_eq_zero] using mul_eq_zero.mp (show x*(x-1)=0 by linear_combination h)
  · rintro (rfl | rfl) <;> simp

/-- Any two conjugates under a binary quadratic semilinear action differ
by a binary scalar. -/
private theorem quadratic_field_automorphism_add (hF : finrank (ZMod 2) F = 2)
    (σ : F ≃+* F) (c : F) : σ c + c = 0 ∨ σ c + c = 1 := by
  let : CharP F 2 := (Algebra.charP_iff (ZMod 2) F 2).mp inferInstance
  let : Finite F := Module.finite_of_finite (ZMod 2)
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod, hF]
    decide
  have hpow : c^4 = c := hcard ▸ FiniteField.pow_card c
  have ht : (c+c^2)^2 = c+c^2 := by
    rw [CharTwo.add_sq, ← pow_mul, show (2:ℕ)*2=4 by decide, hpow, add_comm]
  have htrace : σ c + (σ c)^2 = c + c^2 := by
    rw [← map_pow, ← map_add]
    rcases (square_fixed_iff _).mp ht with h | h <;> simp [h]
  apply (square_fixed_iff _).mp
  have hsum : (σ c + c) + (σ c + c)^2 = 0 := by
    calc
      _ = (σ c + (σ c)^2) + (c + c^2) := by rw [CharTwo.add_sq]; ring
      _ = 0 := by rw [htrace, CharTwo.add_self_eq_zero]
  linear_combination hsum - CharTwo.add_self_eq_zero (σ c + c)

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Module F V]
  [IsScalarTower (ZMod 2) F V] [FiniteDimensional (ZMod 2) V] [FiniteDimensional F V]

/-- A transitive symplectic action semilinear over the binary quadratic
extension has even symplectic half-dimension. -/
theorem two_dvd_half_of_quadratic_semilinear (B : LinearMap.BilinForm (ZMod 2) V)
    (hB : B.IsAlt) (hnd : B.Nondegenerate) (hF : finrank (ZMod 2) F = 2)
    (U : Subgroup (LinearMap.GeneralLinearGroup (ZMod 2) V))
    (hU : U ≤ bilinIsometryGroup B)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ U, (g : Module.End (ZMod 2) V) x = y)
    (hsem : ∀ g ∈ U, ∃ σ : F ≃+* F, ∀ (c : F) (x : V),
      (g : Module.End (ZMod 2) V) (c • x) = σ c • (g : Module.End (ZMod 2) V) x)
    {d : ℕ} (hd : 1 < d) (hV : finrank (ZMod 2) V = 2*d) : 2 ∣ d := by
  let : Finite F := Module.finite_of_finite (ZMod 2)
  have hdiag (c : F) (x : V) : B (c • x) x = 0 := by
    let T : V →ₗ[ZMod 2] V :=
      { toFun := fun y => c • y
        map_add' := smul_add c
        map_smul' := fun a y => smul_comm c a y }
    let A := B.compLeft T
    have hA : A.IsAlt := diagonal_zero_of_constant_on_nonzero (by omega) A (by
      intro x y hx hy
      obtain ⟨g,hg,hxy⟩ := htrans x y hx hy
      obtain ⟨σ,hσ⟩ := hsem g hg
      have hs := (mem_bilinIsometryGroup.mp (hU hg)) (c • x) x
      rw [hσ c x,hxy] at hs
      have hz : B ((σ c + c) • y) y = 0 := by
        rcases quadratic_field_automorphism_add hF σ c with h | h
        · simp [h]
        · simpa only [h,one_smul] using hB.self_eq_zero y
      rw [add_smul,map_add,LinearMap.add_apply] at hz
      change B (c • x) x = B (c • y) y
      exact hs.symm.trans ((eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)))
    exact hA.self_eq_zero x
  simpa only [hF] using field_degree_dvd_half_of_alternating_scalars B hB hnd hdiag hV

section ActualAction

open GateSemantics NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
  NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
  NativeParitySectorWireAction NativeParityTranspositionTrace

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p * p = 1)] [FiniteDimensional (ZMod 2) (Additive P)]
  [Module F (Additive P)] [FiniteDimensional F (Additive P)] [IsScalarTower (ZMod 2) F (Additive P)]
  {d : ℕ} {e : Bit}
variable (s : System P (parityLabels (d+1) e)) (L : Subgroup (SectorUnitary d e))
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))

/-- At odd half-dimension greater than two every semilinear realization
of the original transitive Pauli quotient has binary scalar field. -/
theorem field_degree_eq_one_of_semilinear_quotient
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation e τ ∈ L)
    (hd : 2 < d) (hodd : Odd d)
    (htrans : ∀ x y : Additive P, x ≠ 0 → y ≠ 0 → ∃ g : L,
      binaryAction (pauliAction s L hN g) x = y)
    (hsem : ∀ g : PauliQuotient s L hN, ∃ σ : F ≃+* F,
      ∀ (c : F) (x : Additive P), binaryAction g.val (c • x) = σ c • binaryAction g.val x) :
    finrank (ZMod 2) F = 1 := by
  have hdiv := field_degree_dvd_two_of_semilinear_quotient s L hN hperm hd hsem
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have hpos : 0 < finrank (ZMod 2) F := Module.finrank_pos
  by_contra hne
  have hF : finrank (ZMod 2) F = 2 := by omega
  have ht : 2 ∣ d := two_dvd_half_of_quadratic_semilinear (form s) (form_alternating s)
    (form_nondegenerate s) hF (linearPauliAction s L hN).range
    (linearPauliAction_range_le s L hN)
    (by
      intro x y hx hy
      obtain ⟨g,hg⟩ := htrans x y hx hy
      exact ⟨linearPauliAction s L hN g, ⟨g,rfl⟩, hg⟩)
    (by
      rintro _ ⟨g,rfl⟩
      exact hsem ⟨pauliAction s L hN g,⟨g,rfl⟩⟩)
    (by omega) (physical_label_dimension s)
  exact hodd.not_two_dvd_nat ht

end ActualAction
end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
