import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPointProjection
import Mathlib.Data.ZMod.Basic

/-! A zero-sum binary symplectic point Gram matrix with a nontrivial
augmentation kernel forces impossible trace congruences at degree 2^a. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- On coefficients of sum zero, a nonzero kernel vector of the
three-coefficient Gram matrix forces one adjacency eigenvalue. -/
theorem rank_three_gram_equation_of_augmentation_kernel
    {X : Type*} [Fintype X] [DecidableEq X]
    (A G : Matrix X X ℂ) (α β γ «λ» c : ℂ)
    (hA : A*A=«λ»^2 • (1 : Matrix X X ℂ)+c • rankThreeAllOnes X)
    (hG : G=α • (1 : Matrix X X ℂ)+β • A+γ • rankThreeAllOnes X)
    (v : X → ℂ) (hv : v ≠ 0) (hz : ∑ x, v x=0) (hk : G *ᵥ v=0) :
    α^2=(β*«λ»)^2 := by
  have hJ : rankThreeAllOnes X *ᵥ v=0 := by
    ext x
    simp [Matrix.mulVec,dotProduct,rankThreeAllOnes,hz]
  rw [hG,Matrix.add_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,Matrix.one_mulVec,hJ,smul_zero,add_zero] at hk
  have hAv : A *ᵥ (A *ᵥ v)=«λ»^2 • v := by
    rw [Matrix.mulVec_mulVec,hA,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
      Matrix.one_mulVec,hJ,smul_zero,add_zero]
  have hAk := congrArg (fun w : X → ℂ => A *ᵥ w) hk
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hAv,Matrix.mulVec_zero] at hAk
  have hs : (α^2-(β*«λ»)^2) • v=0 := by
    calc
      _ = α • (α • v+β • (A *ᵥ v))-β • (α • (A *ᵥ v)+β • («λ»^2 • v)) := by
        module
      _ = 0 := by rw [hk,hAk,smul_zero,smul_zero,sub_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hv)

/-- Algebraic obstruction for the actual binary root trace values.
The long roots and their commuting products have integral traces, and
a determinant-one commuting product contributes a negative multiplicity
of even dimension. -/
theorem binary_psp_signed_trace_congruence_impossible
    (d t c₂ : ℤ) (c₃ : ℂ) (ε : ℤ)
    (hd : 8 ≤ d) (h8 : (8:ℤ) ∣ d) (hε : ε=1 ∨ ε= -1)
    (hδ : 0 < d-c₂) (hδ' : d-c₂ < 2*d) (h4 : (4:ℤ) ∣ d-c₂)
    (hEig : 2*((d:ℂ)-(c₂:ℂ))=(ε:ℂ)*(d:ℂ)*((c₂:ℂ)-c₃))
    (hRow : 2*((d:ℂ)^2-1)*(t:ℂ)^2 =
      2*(d:ℂ)^2+(d:ℂ)*((d:ℂ)^2-4)*(c₂:ℂ)+(d:ℂ)^3*c₃) :
    False := by
  have he2 : (ε:ℂ)^2=1 := by rcases hε with rfl|rfl <;> norm_num
  have hC : (d:ℂ)*c₃=(d:ℂ)*(c₂:ℂ)-2*(ε:ℂ)*((d:ℂ)-(c₂:ℂ)) := by
    linear_combination (ε:ℂ)*hEig + ((d:ℂ)*((c₂:ℂ)-c₃))*he2
  let N := d^2-1
  let C := d*c₂-2*ε*(d-c₂)
  have hCr : (d:ℂ)*c₃=(C:ℂ) := by
    simpa only [C,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using hC
  have hInt : N*(2*t^2-d*c₂-C)=2*(d-c₂)*(d-ε) := by
    exact_mod_cast (show (N:ℂ)*(2*(t:ℂ)^2-(d:ℂ)*(c₂:ℂ)-(C:ℂ)) =
        2*((d:ℂ)-(c₂:ℂ))*((d:ℂ)-(ε:ℂ)) by
      simp only [N,Int.cast_sub,Int.cast_pow,Int.cast_one]
      have hC' : (C:ℂ)=(d:ℂ)*(c₂:ℂ)-2*(ε:ℂ)*((d:ℂ)-(c₂:ℂ)) := by
        push_cast [C]
        rfl
      linear_combination hRow + (d:ℂ)^2*hCr + hC')
  have hFact : N=(d-ε)*(d+ε) := by
    dsimp only [N]
    rcases hε with rfl|rfl <;> ring
  let k := 2*t^2-d*c₂-C
  have hProd : (d+ε)*k = 2*(d-c₂) := by
    have hne : d-ε ≠ 0 := by rcases hε with rfl|rfl <;> omega
    apply mul_left_cancel₀ hne
    rw [← mul_assoc,← hFact]
    exact hInt.trans (mul_comm _ _)
  have hh : (k:ZMod 8)=0 := by
    have hdZ : (d:ZMod 8)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d 8).mpr h8
    have hδZ : ((2*(d-c₂):ℤ):ZMod 8)=0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (show (2*4:ℤ) ∣ 2*(d-c₂) from mul_dvd_mul_left 2 h4)
    have h := congrArg (fun z : ℤ => (z:ZMod 8)) hProd
    rw [hδZ] at h
    push_cast at h
    rw [hdZ,zero_add] at h
    rcases hε with rfl|rfl
    · simpa using h
    · simpa using h
  have hkd : (8:ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k 8).mp hh
  have hq : 0 < d+ε := by rcases hε with rfl|rfl <;> omega
  have hk : 0 < k := by
    have t : 0 < 2*(d-c₂) := by omega
    rw [←hProd] at t
    exact (pos_of_mul_pos_right t hq.le)
  obtain ⟨m,hm⟩ := hkd
  have hk8 : 8 ≤ k := by omega
  have hlarge := mul_le_mul_of_nonneg_left hk8 hq.le
  rw [hProd] at hlarge
  rcases hε with rfl|rfl <;> omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
