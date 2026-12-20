import AdditiveDichotomyRebuild.NativeCyclicChargeNormalizerMonomial

/-! Relating the computational charge spaces to the actual tensor powers
of the two-eigenvalue unary symmetry in its eigenbasis. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics NumberConservingTower PauliSamplingCoordinates
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

def unaryCharge (a ω : ℂ) : UnaryMatrix :=
  Matrix.diagonal (fun b : Bit => a * ω ^ b.val)

theorem tensorPower_unaryCharge (a ω : ℂ) (n : ℕ) :
    tensorPower (unaryCharge a ω) n =
      a ^ n • Matrix.diagonal (fun x => ω ^ weight x) := by
  classical
  ext y x
  by_cases hyx : y = x
  · subst y
    simp only [tensorPower, unaryCharge, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, weight, Finset.prod_pow_eq_pow_sum]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra h
      push Not at h
      exact hyx (funext h)
    have hz : unaryCharge a ω (y i) (x i) = 0 := Matrix.diagonal_apply_ne _ hi
    rw [tensorPower, Finset.prod_eq_zero (Finset.mem_univ i) hz]
    simp [Matrix.diagonal_apply_ne _ hyx]

theorem preservesCharge_iff_commutes_collective {n : ℕ} (a ω : ℂ)
    (ha : a ≠ 0) (hω : IsPrimitiveRoot ω 3) (A : QubitMatrix n) :
    PreservesCharge A ↔ A * tensorPower (unaryCharge a ω) n =
      tensorPower (unaryCharge a ω) n * A := by
  rw [preservesCharge_iff_commutes ω hω, tensorPower_unaryCharge, Matrix.mul_smul, Matrix.smul_mul,
    smul_right_inj (pow_ne_zero n ha)]

/-- The original local centralizer, embedded by identity on the complement. -/
def LiteralBlock {n : ℕ} (D : UnaryMatrix) (S : Finset (Fin n)) (A : QubitMatrix n) : Prop :=
  ∃ U : QubitMatrix S.card, place (supportPlacement S) U = A ∧
    U * tensorPower D S.card = tensorPower D S.card * U

theorem blockCharge_iff_literal {n : ℕ} (a ω : ℂ) (ha : a ≠ 0) (hω : IsPrimitiveRoot ω 3)
    (S : Finset (Fin n)) (A : QubitMatrix n) :
    BlockCharge (S : Set (Fin n)) A ↔ LiteralBlock (unaryCharge a ω) S A := by
  rw [← supportPlacement_range S, blockCharge_range]
  unfold LiteralBlock
  constructor
  · rintro ⟨U,hU,he⟩
    exact ⟨U,he,(preservesCharge_iff_commutes_collective a ω ha hω U).mp hU⟩
  · rintro ⟨U,he,hU⟩
    exact ⟨U,(preservesCharge_iff_commutes_collective a ω ha hω U).mpr hU,he⟩

/-- Normalizing all literal local (D^{\otimes k}) centralizers gives the
same unary preserve-or-exchange behavior and a unitary function of (Q_n). -/
theorem chargeNetNormalizer_collective {n k : ℕ} (a ω : ℂ) (ha : a ≠ 0)
    (hω : IsPrimitiveRoot ω 3) {C : QubitMatrix n} (hC : IsUnitary C)
    (hk₃ : 3 ≤ k) (hk : k < n)
    (h : ∀ J : Finset (Fin n), J.card = k → ∀ A,
      LiteralBlock (unaryCharge a ω) J A → LiteralBlock (unaryCharge a ω) J (C*A*C.conjTranspose)) :
    ∃ b : Bool, ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) ∧
      ∃ t : Fin 3 → ℂ, (∀ r, ‖t r‖ = 1) ∧
        C = tensor (fun i => unaryPhase b (z i)) * chargePhases t ∧
        ∃ F : ℂ → ℂ, chargePhases (n := n) t =
          Matrix.diagonal (fun x => F (tensorPower (unaryCharge a ω) n x x)) := by
  have h' (J : Finset (Fin n)) (hJ : J.card = k) (A : QubitMatrix n)
      (hA : BlockCharge (J : Set (Fin n)) A) : BlockCharge (J : Set (Fin n)) (C*A*C.conjTranspose) := by
    rw [blockCharge_iff_literal a ω ha hω] at hA ⊢
    exact h J hJ A hA
  obtain ⟨b,z,hz,t,ht,hC⟩ := chargeNetNormalizer hC hk₃ hk h'
  obtain ⟨F,hF⟩ := chargePhases_function (n := n) ω hω t
  refine ⟨b,z,hz,t,ht,hC,fun s => F ((a ^ n)⁻¹ * s),?_⟩
  rw [hF, tensorPower_unaryCharge]
  congr 1
  funext x
  rw [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
  change F (ω ^ weight x) = F ((a ^ n)⁻¹ * (a ^ n * ω ^ weight x))
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n ha), one_mul]

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
