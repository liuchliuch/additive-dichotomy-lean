import CFSG.RankThree.PartOne.KC.CommonEigenbasis
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RepresentationTheory.Invariants

/-! A finite elementary abelian root action inverted by an actual
linear operator has a fixed vector in odd complex dimension. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Representation

noncomputable section
set_option maxHeartbeats 2300000
attribute [local instance] Classical.propDecidable

variable {G C V : Type*} [Group G] [CommGroup C] [Finite C]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [CommGroup C] [Finite C] in
private theorem weightSign_invert
    (flip : (C → ℂ) → (C → ℂ)) (hflip : Function.Involutive flip)
    {χ : C → ℂ} (hχ : χ ≠ flip χ) :
    (if WellOrderingRel (flip χ) (flip (flip χ)) then (1 : ℂ) else -1) =
      -(if WellOrderingRel χ (flip χ) then (1 : ℂ) else -1) := by
  classical
  rw [hflip χ]
  rcases trichotomous_of WellOrderingRel χ (flip χ) with h | h | h
  · have hn : ¬ WellOrderingRel (flip χ) χ := asymm h
    simp [h,hn]
  · exact (hχ h).elim
  · have hn : ¬ WellOrderingRel χ (flip χ) := asymm h
    simp [h,hn]

/-- Every actual odd-dimensional root representation with an inverter
has nonzero common fixed vectors. -/
theorem odd_invariants_ne_bot_of_root_inversion
    (σ : Representation ℂ G V) (b : C →* G) {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hpow : ∀ c : C, c ^ p = 1) (t : G)
    (hInv : ∀ c : C, t * b c * t⁻¹ = b c⁻¹)
    (hd : Odd (finrank ℂ V)) : Representation.invariants (σ.comp b) ≠ ⊥ := by
  classical
  let η : Representation ℂ C V := σ.comp b
  have hE (c : C) : η c ^ p = 1 := by rw [← map_pow,hpow,map_one]
  have hEC (c c' : C) : Commute (η c) (η c') := (Commute.all c c').map η
  let : NeZero p := ⟨hp.ne_zero⟩
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨B,μ,hB⟩ := CFSG.RankThree.PartOne.exists_basis_common_eigenvectors_of_pow_eq_one
    hζ η hEC hE
  by_contra hbot
  let I := Fin (finrank ℂ V)
  let Φ := LinearMap.toMatrixAlgEquiv B
  have hD (c : C) : Φ (η c) = Matrix.diagonal (μ c) := by
    apply Matrix.ext
    intro i j
    change LinearMap.toMatrix B B (η c) i j = Matrix.diagonal (μ c) i j
    rw [LinearMap.toMatrix_apply,hB c j, map_smul, B.repr_self]
    by_cases h : i = j <;> simp [h, Finsupp.single_apply, Matrix.diagonal_apply, eq_comm]
  have hR (c : C) (j : I) : μ c j ^ p = 1 := by
    have he := congrArg Φ (hE c)
    rw [map_pow,map_one,hD,Matrix.diagonal_pow] at he
    simpa using congrFun (congrFun he j) j
  have hR' (c : C) (j : I) : μ c j * μ c⁻¹ j = 1 := by
    have hh : η c * η c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel,map_one]
    have he := congrArg Φ hh
    rw [map_mul,map_one,hD,hD,Matrix.diagonal_mul_diagonal] at he
    simpa using congrFun (congrFun he j) j
  let flip : (C → ℂ) → (C → ℂ) := fun χ c => χ c⁻¹
  have hflip : Function.Involutive flip := fun χ => funext (fun c => by simp [flip])
  let χ (j : I) : C → ℂ := fun c => μ c j
  have hχ (j : I) : χ j ≠ flip (χ j) := by
    intro he
    have hval (c : C) : μ c j = 1 := by
      have hc : μ c j = μ c⁻¹ j := congrFun he c
      have hs : μ c j ^ 2 = 1 := calc
        _ = μ c j * μ c⁻¹ j := by rw [pow_two, ← hc]
        _ = 1 := hR' c j
      have hcop : Nat.Coprime p 2 :=
        Nat.coprime_comm.mp (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp₂))
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
        (orderOf_dvd_of_pow_eq_one (hR c j)) (orderOf_dvd_of_pow_eq_one hs))
    apply B.ne_zero j
    have hmem : B j ∈ η.invariants := fun c => by
      change η c (B j) = B j
      rw [hB c j, hval, one_smul]
    simpa only [η,hbot, Submodule.mem_bot] using hmem
  let M : Matrix I I ℂ := Φ (σ t)
  let ε : I → ℂ := fun j => if WellOrderingRel (χ j) (flip (χ j)) then 1 else -1
  let D := Matrix.diagonal ε
  have hcomm (c : C) : Matrix.diagonal (μ c) * M = M * Matrix.diagonal (μ c⁻¹) := by
    have he : b c * t = t * b c⁻¹ := by
      have hh := congrArg (· * t) (hInv c⁻¹)
      simpa [mul_assoc] using hh.symm
    have hm₀ : η c * σ t = σ t * η c⁻¹ := by
      change σ (b c) * σ t = σ t * σ (b c⁻¹)
      rw [← map_mul, ← map_mul, he]
    have hm := congrArg Φ hm₀
    rw [map_mul,map_mul,hD,hD] at hm
    exact hm
  have hχM {i j : I} (hm : M i j ≠ 0) : χ i = flip (χ j) := by
    funext c
    have hh := congrFun (congrFun (hcomm c) i) j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at hh
    exact mul_right_cancel₀ hm (hh.trans (mul_comm _ _))
  have hanti : D * M = (-1 : ℂ) • (M * D) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal]
    by_cases hz : M i j = 0
    · simp [hz]
    · have he : ε i = -ε j := by
        unfold ε
        rw [hχM hz]
        exact weightSign_invert flip hflip (hχ j)
      rw [he,neg_mul,smul_eq_mul,neg_one_mul,mul_comm (M i j)]
  have hD0 : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    change ε j ≠ 0
    unfold ε
    split <;> norm_num
  have hM0 : M.det ≠ 0 := by
    have he : M * Φ (σ t⁻¹) = 1 := by
      change Φ (σ t) * Φ (σ t⁻¹) = 1
      rw [← map_mul, ← map_mul,mul_inv_cancel,map_one,map_one]
    have hh := congrArg Matrix.det he
    rw [Matrix.det_mul,Matrix.det_one] at hh
    exact left_ne_zero_of_mul_eq_one hh
  have hh := congrArg Matrix.det hanti
  rw [Matrix.det_mul,Matrix.det_smul,Fintype.card_fin,hd.neg_one_pow,Matrix.det_mul] at hh
  have hz : D.det * M.det = 0 := by linear_combination hh / 2
  exact (mul_ne_zero hD0 hM0) hz

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
