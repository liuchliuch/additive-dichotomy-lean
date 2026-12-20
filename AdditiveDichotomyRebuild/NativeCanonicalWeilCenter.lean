import AdditiveDichotomyRebuild.FiniteCharacterAsymptotics
import AdditiveDichotomyRebuild.TensorFrameReflection
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The three cubic spectral projections for the collective order-three
Clifford and their literal dimensions. No constituent irreducibility
or character formula for the rest of the group is used. -/
namespace AdditiveDichotomyRebuild.NativeCanonicalWeilCenter

open GateSemantics Module
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

section Projection

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The Fourier projection at a cubic root of unity. -/
def cubicProjection (T : Module.End ℂ V) (ζ : ℂ) : Module.End ℂ V :=
  (3 : ℂ)⁻¹ • (1 + ζ^2 • T + ζ • T^2)

omit [FiniteDimensional ℂ V] in
theorem mul_cubicProjection (T : Module.End ℂ V) (ζ : ℂ)
    (hT : T^3 = 1) (hζ : ζ^3 = 1) : T*cubicProjection T ζ = ζ • cubicProjection T ζ := by
  have ht₂ : T*T = T^2 := (pow_two T).symm
  have ht₃ : T*T^2 = 1 := (pow_succ' T 2).symm.trans hT
  have hz₃ : ζ*ζ^2 = 1 := (pow_succ' ζ 2).symm.trans hζ
  calc
    T*cubicProjection T ζ = (3 : ℂ)⁻¹ • (T + ζ^2 • T^2 + ζ • (1 : Module.End ℂ V)) := by
      simp only [cubicProjection, mul_smul_comm, mul_add, mul_one, ht₂, ht₃]
    _ = ζ • cubicProjection T ζ := by
      rw [cubicProjection, smul_comm ζ (3 : ℂ)⁻¹]
      congr 1
      simp only [smul_add, smul_smul, hz₃, one_smul, ← pow_two ζ]
      abel

omit [FiniteDimensional ℂ V] in
theorem cubicProjection_isProj (T : Module.End ℂ V) (ζ : ℂ)
    (hT : T^3 = 1) (hζ : ζ^3 = 1) : LinearMap.IsProj (T.eigenspace ζ) (cubicProjection T ζ) where
  map_mem x := by
    apply Module.End.mem_eigenspace_iff.mpr
    exact congrArg (fun f : Module.End ℂ V => f x) (mul_cubicProjection T ζ hT hζ)
  map_id x hx := by
    have hx' := Module.End.mem_eigenspace_iff.mp hx
    have hx₂ : (T^2) x = ζ^2 • x := by
      rw [pow_two T, Module.End.mul_apply, hx', map_smul, hx', smul_smul, pow_two ζ]
    have he : x + x + x = (3 : ℂ) • x := by
      rw [show (3 : ℂ) = 1+1+1 by norm_num, add_smul, add_smul]
      simp only [one_smul]
    change (3 : ℂ)⁻¹ • (x + ζ^2 • T x + ζ • (T^2) x) = x
    rw [hx', hx₂, smul_smul, smul_smul, ← pow_succ ζ 2, ← pow_succ' ζ 2, hζ, one_smul,
      he, smul_smul, inv_mul_cancel₀ (by norm_num : (3 : ℂ) ≠ 0), one_smul]

omit [FiniteDimensional ℂ V] in
/-- Trace before restriction can be computed using only three ordinary
traces. This is the scalar Fourier expression for a constituent. -/
theorem trace_cubicProjection_mul (T A : Module.End ℂ V) (ζ : ℂ) :
    LinearMap.trace ℂ V (cubicProjection T ζ * A) =
      (LinearMap.trace ℂ V A + ζ^2 * LinearMap.trace ℂ V (T*A) +
        ζ * LinearMap.trace ℂ V (T^2*A))/3 := by
  simp only [cubicProjection, smul_mul_assoc, add_mul, one_mul, map_smul, map_add, smul_eq_mul]
  exact (div_eq_inv_mul _ _).symm

theorem finrank_eigenspace_cubic (T : Module.End ℂ V) (ζ : ℂ)
    (hT : T^3 = 1) (hζ : ζ^3 = 1) :
    (Module.finrank ℂ (T.eigenspace ζ) : ℂ) =
      ((Module.finrank ℂ V : ℂ) + ζ^2 * LinearMap.trace ℂ V T +
        ζ * LinearMap.trace ℂ V (T^2))/3 := by
  rw [← (cubicProjection_isProj T ζ hT hζ).trace, ← mul_one (cubicProjection T ζ),
    trace_cubicProjection_mul, mul_one T, mul_one (T^2), LinearMap.trace_one]

end Projection

private theorem tensorPower_pow (D : UnaryMatrix) (n k : ℕ) :
    tensorPower (D^k) n = (tensorPower D n)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ D, TensorFrameReflection.tensorPower_mul, ih, pow_succ]

def collectiveOperator (D : UnaryMatrix) (n : ℕ) : Module.End ℂ (Bits n → ℂ) :=
  Matrix.toLinAlgEquiv' (tensorPower D n)

theorem collectiveOperator_pow (D : UnaryMatrix) (n k : ℕ) :
    collectiveOperator D n ^ k = collectiveOperator (D^k) n := by
  rw [collectiveOperator, ← map_pow, ← tensorPower_pow]
  rfl

theorem collectiveOperator_trace (D : UnaryMatrix) (n : ℕ) :
    LinearMap.trace ℂ (Bits n → ℂ) (collectiveOperator D n) = (Matrix.trace D)^n := by
  exact (Matrix.trace_toLin'_eq _).trans (FiniteCharacterAsymptotics.trace_tensorPower D n)

theorem collectiveMatrix_trace_ne_zero (D : UnaryMatrix) (n : ℕ)
    (hD : Matrix.trace D = -1) : Matrix.trace (tensorPower D n) ≠ 0 := by
  rw [FiniteCharacterAsymptotics.trace_tensorPower, hD]
  exact pow_ne_zero _ (by norm_num)

private theorem collectiveOperator_cube (D : UnaryMatrix) (n : ℕ) (hD : D^3 = 1) :
    collectiveOperator D n ^ 3 = 1 := by
  rw [collectiveOperator_pow, hD, collectiveOperator, tensorPower_one, map_one]

private theorem trace_square (D : UnaryMatrix) (hu : IsUnitary D)
    (hD : D^3 = 1) (htr : Matrix.trace D = -1) : Matrix.trace (D^2) = -1 := by
  have hd : D^2 = D.conjTranspose := by
    calc
      D^2 = (D^2*D)*D.conjTranspose := by rw [mul_assoc, hu.2, mul_one]
      _ = _ := by rw [← pow_succ D 2, hD, one_mul]
  rw [hd, Matrix.trace_conjTranspose, htr]
  simp

private theorem trace_collective_even (D : UnaryMatrix) {n : ℕ} (hn : Even n)
    (htr : Matrix.trace D = -1) :
    LinearMap.trace ℂ (Bits n → ℂ) (collectiveOperator D n) = 1 := by
  rw [collectiveOperator_trace, htr]
  obtain ⟨k,rfl⟩ := hn
  simp [pow_add, ← mul_pow]

private theorem finrank_collective (n : ℕ) : Module.finrank ℂ (Bits n → ℂ) = 2^n := by
  rw [Module.finrank_fintype_fun_eq_card]
  simp [Bits,Bit]

theorem collective_eigenspace_formula (D : UnaryMatrix) {n : ℕ} (hn : Even n) (ζ : ℂ)
    (hζ : ζ^3 = 1) (hu : IsUnitary D) (hD : D^3 = 1) (htr : Matrix.trace D = -1) :
    (Module.finrank ℂ ((collectiveOperator D n).eigenspace ζ) : ℂ) =
      ((2 : ℂ)^n + ζ^2 + ζ)/3 := by
  rw [finrank_eigenspace_cubic _ _ (collectiveOperator_cube D n hD) hζ,
    collectiveOperator_pow D n 2, trace_collective_even (D^2) hn (trace_square D hu hD htr),
    trace_collective_even D hn htr, finrank_collective, Nat.cast_pow, Nat.cast_ofNat, mul_one, mul_one]

theorem collective_eigenspace_one (D : UnaryMatrix) {n : ℕ} (hn : Even n)
    (hu : IsUnitary D) (hD : D^3 = 1) (htr : Matrix.trace D = -1) :
    Module.finrank ℂ ((collectiveOperator D n).eigenspace 1) = (2^n+2)/3 := by
  let d := Module.finrank ℂ ((collectiveOperator D n).eigenspace 1)
  have h : (d:ℂ) = ((2:ℂ)^n + 1^2 + 1)/3 :=
    collective_eigenspace_formula D hn 1 (by norm_num) hu hD htr
  have hh : ((3*d:ℕ):ℂ) = ((2^n+2:ℕ):ℂ) := by
    push_cast
    linear_combination 3*h
  have hnat : 3*d = 2^n+2 := by exact_mod_cast hh
  change d = _
  omega

theorem collective_eigenspace_nontrivial (D : UnaryMatrix) {n : ℕ} (hn : Even n)
    (ζ : ℂ) (hζ : ζ^3 = 1) (hnζ : ζ ≠ 1) (hu : IsUnitary D) (hD : D^3 = 1)
    (htr : Matrix.trace D = -1) :
    Module.finrank ℂ ((collectiveOperator D n).eigenspace ζ) = (2^n-1)/3 := by
  let d := Module.finrank ℂ ((collectiveOperator D n).eigenspace ζ)
  have hz : (ζ - 1)*(ζ^2+ζ+1) = 0 := by linear_combination hζ
  have hz' := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hnζ)
  have h : (d:ℂ) = ((2:ℂ)^n + ζ^2 + ζ)/3 :=
    collective_eigenspace_formula D hn ζ hζ hu hD htr
  have hh : ((3*d+1:ℕ):ℂ) = ((2^n:ℕ):ℂ) := by
    push_cast
    linear_combination 3*h + hz'
  have hnat : 3*d+1 = 2^n := by exact_mod_cast hh
  change d = _
  omega

end
end AdditiveDichotomyRebuild.NativeCanonicalWeilCenter
