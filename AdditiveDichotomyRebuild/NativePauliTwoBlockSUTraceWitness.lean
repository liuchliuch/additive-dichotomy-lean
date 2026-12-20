import AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees
import CFSG.LieType.Universal.Unitary.Comparison
import Mathlib.LinearAlgebra.Matrix.Trace

/-! A concrete element of the standard special unitary group distinguishes
the natural and dual traces from binary scalars. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockSUTraceWitness

open Matrix
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open NativeCFSGUnitaryModularDegrees
open scoped Matrix

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem exists_su_trace_witness_inverse {F : Type} [Field F] [Finite F] [CharP F 2]
    {n : ℕ} (hF : Nat.card F = 4) (hn : 3 ≤ n) :
    ∃ g : StandardSU F n, g ^ 3 = 1 ∧
      (trace (SUExtras.mat (unitaryInvolution F 2 1) n g)) ^ 2 ≠
        trace (SUExtras.mat (unitaryInvolution F 2 1) n g) ∧
      (trace (SUExtras.mat (unitaryInvolution F 2 1) n g⁻¹)) ^ 2 ≠
        trace (SUExtras.mat (unitaryInvolution F 2 1) n g⁻¹) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let σ := unitaryInvolution F 2 1
  have hF' : Nat.card F = (2 ^ 1) ^ 2 := hF
  have hσ (a : F) : σ a = a ^ 2 := by
    simpa only [pow_one] using unitaryInvolution_apply F 2 1 a
  obtain ⟨ζ, hζ, hζ₁⟩ := exists_norm_eq_one_ne_one (p := 2) (f := 1) hF'
  change σ ζ * ζ = 1 at hζ
  have hζ₃ : ζ ^ 3 = 1 := by
    rw [pow_succ, ← hσ, hζ]
  have hζ₀ : ζ ≠ 0 := by
    intro h
    simp [h] at hζ₃
  have hζ₂ : ζ ^ 2 ≠ ζ := by
    intro h
    apply hζ₁
    apply mul_right_cancel₀ hζ₀
    simpa only [pow_two, one_mul] using h
  let d := Fin.append (fun _ : Fin 3 => ζ) (fun _ : Fin m => (1 : F))
  have hdet : (diagonal d).det = 1 := by
    rw [det_diagonal, Fin.prod_univ_add]
    simp [d, hζ₃]
  have hiso : conjTr σ (diagonal d) * diagonal d = 1 := by
    rw [conjTr, diagonal_map (map_zero σ), diagonal_transpose, diagonal_mul_diagonal,
      ← diagonal_one]
    apply congrArg diagonal
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [d, Pi.mul_apply, Fin.append_left] using hζ
    · simp [d]
  let D : GL (Fin (3 + m)) F :=
    GeneralLinearGroup.mkOfDetNeZero (diagonal d) (by rw [hdet]; exact one_ne_zero)
  let B : SUid σ (3 + m) := ⟨D, mem_SUid.mpr ⟨hdet, hiso⟩⟩
  have hBmat (j : ℕ) :
      (((B ^ j).val : GL (Fin (3 + m)) F) : Matrix (Fin (3 + m)) (Fin (3 + m)) F) =
        (diagonal d) ^ j := by
    change ((D ^ j : GL (Fin (3 + m)) F) : Matrix (Fin (3 + m)) (Fin (3 + m)) F) = _
    rw [Units.val_pow_eq_pow_val]
    rfl
  have hB₃ : B ^ 3 = 1 := by
    apply Subtype.ext
    apply Units.ext
    change (((B ^ 3).val : GL (Fin (3 + m)) F) : Matrix (Fin (3 + m)) (Fin (3 + m)) F) = 1
    rw [hBmat, diagonal_pow, ← diagonal_one]
    apply congrArg diagonal
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [d, Pi.pow_apply, Fin.append_left] using hζ₃
    · simp [d]
  obtain ⟨P, hP⟩ := exists_wittMatrix (p := 2) (f := 1) hF' (3 + m)
  let e : StandardSU F (3 + m) ≃* SUid σ (3 + m) := conjEquiv P hP
  let g : StandardSU F (3 + m) := e.symm B
  have he (j : ℕ) : e (g ^ j) = B ^ j := by
    rw [map_pow, show e g = B from e.apply_symm_apply B]
  have hg₃ : g ^ 3 = 1 := by
    apply e.injective
    rw [he, hB₃, map_one]
  have hthree : (3 : F) = 1 := by
    simpa using CharP.cast_eq_mod (R := F) (p := 2) 3
  have htrace (j : ℕ) :
      trace (SUExtras.mat σ (3 + m) (g ^ j)) = ζ ^ j + (m : F) := by
    have hconj : (B ^ j).val = P * (g ^ j).val * P⁻¹ := by
      rw [← he]
      exact coe_conjEquiv P hP (g ^ j)
    have hs := congrArg (fun u : GL (Fin (3 + m)) F =>
      trace (u : Matrix (Fin (3 + m)) (Fin (3 + m)) F)) hconj
    rw [hBmat, Units.val_mul, Units.val_mul, trace_units_conj] at hs
    change trace ((diagonal d) ^ j) = trace (SUExtras.mat σ (3 + m) (g ^ j)) at hs
    rw [← hs, diagonal_pow, trace_diagonal, Fin.sum_univ_add]
    simp only [d, Pi.pow_apply, Fin.append_left, Fin.append_right, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hthree, one_mul, mul_one]
  have hadd {a : F} (ha : a ^ 2 ≠ a) : (a + (m : F)) ^ 2 ≠ a + (m : F) := by
    intro h
    rw [← hσ, map_add, map_natCast, hσ] at h
    exact ha (add_right_cancel h)
  have hζ₄ : (ζ ^ 2) ^ 2 = ζ := by
    calc
      (ζ ^ 2) ^ 2 = ζ ^ 3 * ζ := by ring
      _ = ζ := by rw [hζ₃, one_mul]
  have hgi : g⁻¹ = g ^ 2 := by
    apply inv_eq_of_mul_eq_one_left
    simpa only [pow_succ] using hg₃
  have htrace₁ : trace (SUExtras.mat σ (3 + m) g) = ζ + (m : F) := by
    simpa only [pow_one] using htrace 1
  refine ⟨g, hg₃, ?_, ?_⟩
  · rw [htrace₁]
    exact hadd hζ₂
  · rw [hgi, htrace 2]
    exact hadd (by rw [hζ₄]; exact hζ₂.symm)

/-- The literal matrix inverse after any scalar embedding represents the
inverse group element. -/
theorem su_matrix_map_inv {F K : Type} [Field F] [Finite F] [CharP F 2] [Field K]
    {n : ℕ} (φ : F →+* K) (g : StandardSU F n) :
    ((SUExtras.mat (unitaryInvolution F 2 1) n g).map φ)⁻¹ =
      (SUExtras.mat (unitaryInvolution F 2 1) n g⁻¹).map φ := by
  apply inv_eq_left_inv
  rw [← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one]
  exact map_one φ.mapMatrix

/-- The same group element distinguishes both traces after any scalar
embedding, including the algebraic closure of the binary field. -/
theorem exists_su_mapped_trace_witness {F K : Type} [Field F] [Finite F] [CharP F 2] [Field K]
    {n : ℕ} (hF : Nat.card F = 4) (hn : 3 ≤ n) (φ : F →+* K) :
    ∃ g : StandardSU F n, g ^ 3 = 1 ∧
      (trace ((SUExtras.mat (unitaryInvolution F 2 1) n g).map φ)) ^ 2 ≠
        trace ((SUExtras.mat (unitaryInvolution F 2 1) n g).map φ) ∧
      (trace (((SUExtras.mat (unitaryInvolution F 2 1) n g).map φ)⁻¹)ᵀ) ^ 2 ≠
        trace (((SUExtras.mat (unitaryInvolution F 2 1) n g).map φ)⁻¹)ᵀ := by
  obtain ⟨g, hg, hn, hd⟩ := exists_su_trace_witness_inverse hF hn
  refine ⟨g, hg, ?_, ?_⟩
  · rw [← AddMonoidHom.map_trace φ, ← map_pow]
    exact fun h => hn (φ.injective h)
  · rw [trace_transpose, su_matrix_map_inv, ← AddMonoidHom.map_trace φ, ← map_pow]
    exact fun h => hd (φ.injective h)

/-- A cube-one element of the actual standard special unitary group has
natural and contragredient traces that are not fixed by squaring. -/
theorem exists_su_trace_witness {F : Type} [Field F] [Finite F] [CharP F 2]
    {n : ℕ} (hF : Nat.card F = 4) (hn : 5 ≤ n) :
    ∃ g : StandardSU F n, g ^ 3 = 1 ∧
      (trace (SUExtras.mat (unitaryInvolution F 2 1) n g)) ^ 2 ≠
        trace (SUExtras.mat (unitaryInvolution F 2 1) n g) ∧
      (trace (((SUExtras.mat (unitaryInvolution F 2 1) n g)⁻¹)ᵀ)) ^ 2 ≠
        trace (((SUExtras.mat (unitaryInvolution F 2 1) n g)⁻¹)ᵀ) := by
  obtain ⟨g, hg, hn, hd⟩ := exists_su_mapped_trace_witness hF (le_trans (by decide : 3 ≤ 5) hn) (RingHom.id F)
  exact ⟨g, hg, by simpa using hn, by simpa using hd⟩

end
end AdditiveDichotomyRebuild.NativePauliTwoBlockSUTraceWitness
