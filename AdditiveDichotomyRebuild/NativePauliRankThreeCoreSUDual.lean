import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSUDescent
import CFSG.LieType.Universal.Unitary.Comparison
import CFSG.ClassicalGroups.Unitary.Form

/-! The two fundamental unitary modules have the same underlying binary
action, with an explicit scalar conjugation giving the intertwiner. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module Representation
open NativeCFSGUnitaryModularDegrees NativePauliTwoBlockSUBinaryDegree NativePauliTwoBlockSUTraceWitness
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits CFSG.ClassicalGroups.Unitary
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private def entrywiseConj {F : Type} [Field F] {n : ℕ} (σ : F ≃+* F) :
    (Fin n → F) ≃+ (Fin n → F) where
  toFun v := fun i => σ (v i)
  invFun v := fun i => σ.symm (v i)
  left_inv _ :=  funext fun _ => σ.symm_apply_apply _
  right_inv _ :=  funext fun _ => σ.apply_symm_apply _
  map_add' x y := funext fun i => map_add σ (x i) (y i)

private theorem contragredient_conj {F : Type} [Field F] [Finite F] [CharP F 2]
    {n : ℕ} (hF : Nat.card F = 4) (g : StandardSU F n) :
    let σ := unitaryInvolution F 2 1
    (((suNatural g)⁻¹)ᵀ).map σ = antidiag n * suNatural g * antidiag n := by
  let σ := unitaryInvolution F 2 1
  let A := suNatural g
  let J : Matrix (Fin n) (Fin n) F := antidiag n
  have hσ : IsUnitaryInvolution σ :=
    isUnitaryInvolution_unitaryInvolution (show Nat.card F = (2^1)^2 from hF)
  have hJ : J*J=1 := antidiag_mul_self n
  have hform : conjTr σ A * J * A = J := g.property.2
  have hInv : A⁻¹ = suNatural g⁻¹ := by
    simpa [A] using su_matrix_map_inv (RingHom.id F) g
  have hAi : A * A⁻¹ = 1 := by
    rw [hInv]
    change (SUExtras.mat σ n g) * (SUExtras.mat σ n g⁻¹) = 1
    rw [← map_mul,mul_inv_cancel,map_one]
  have he : conjTr σ A * J = J * A⁻¹ := by
    calc
      _ = (conjTr σ A * J * A) * A⁻¹ := by
        rw [Matrix.mul_assoc (conjTr σ A * J), hAi, Matrix.mul_one]
      _ = _ := by rw [hform]
  have ht := congrArg Matrix.transpose he
  change (conjTr σ A * antidiag n)ᵀ = (antidiag n * A⁻¹)ᵀ at ht
  rw [Matrix.transpose_mul,Matrix.transpose_mul,antidiag_transpose,conjTr,
    Matrix.transpose_transpose] at ht
  have hD : (A⁻¹)ᵀ = J * A.map σ * J := by
    calc
      _ = ((A⁻¹)ᵀ * J) * J := by rw [Matrix.mul_assoc,hJ,Matrix.mul_one]
      _ = _ := by rw [← ht]
  have hmJ : J.map σ = J := by
    ext i j
    change σ (if j = Fin.rev i then 1 else 0) = _
    by_cases h : j = Fin.rev i <;> simp [J,antidiag,h]
  have hmA : (A.map σ).map σ = A := Matrix.ext fun i j => hσ.invol (A i j)
  change ((A⁻¹)ᵀ).map σ = J * A * J
  rw [hD,Matrix.map_mul,Matrix.map_mul,hmJ,hmA]

/-- At the minimum binary degree the actual module of the special
unitary group is naturally the binary module underlying its defining
matrix action. Scalar conjugation absorbs the contragredient option. -/
theorem binary_minimal_SU_natural {F V : Type}
    [Field F] [Finite F] [CharP F 2] [AddCommGroup V] [Module Binary V]
    [FiniteDimensional Binary V] {n : ℕ} [IsSimpleGroup (StandardSU F n)]
    (hF : Nat.card F = 4) (hn : 7 ≤ n)
    (ρ : Representation Binary (StandardSU F n) V)
    (hnt : ∃ (g : StandardSU F n) (v : V), ρ g v ≠ v)
    (hd : finrank Binary V = 2*n) :
    ∃ e : V ≃+ (Fin n → F), ∀ g v, e (ρ g v) = suNatural g *ᵥ e v := by
  let : Module Binary F := Module.compHom F (ZMod.castHom (dvd_refl 2) F)
  rcases binary_minimal_SU_natural_or_dual hF hn ρ hnt hd with ⟨e,he⟩ | ⟨e,he⟩
  · exact ⟨e.toAddEquiv, he⟩
  · let σ := unitaryInvolution F 2 1
    let J : Matrix (Fin n) (Fin n) F := antidiag n
    have hJ : J*J=1 := antidiag_mul_self n
    let Junit : GL (Fin n) F := ⟨J,J,hJ,hJ⟩
    let a := (Matrix.GeneralLinearGroup.toLin Junit).toLinearEquiv.toAddEquiv
    let b := e.toAddEquiv.trans ((entrywiseConj σ).trans a)
    refine ⟨b,fun g v => ?_⟩
    change J *ᵥ (σ ∘ e (ρ g v)) = suNatural g *ᵥ (J *ᵥ (σ ∘ e v))
    rw [he]
    have hvec : σ ∘ ((suNatural g)⁻¹ᵀ *ᵥ e v) =
        ((suNatural g)⁻¹ᵀ).map σ *ᵥ (σ ∘ e v) :=
      funext fun i => RingHom.map_mulVec σ.toRingHom _ _ _
    rw [hvec,contragredient_conj hF g, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change (J * (J * suNatural g * J)) *ᵥ _ = _
    rw [← Matrix.mul_assoc J (J * suNatural g), ← Matrix.mul_assoc J J,
      hJ, Matrix.one_mul]

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
