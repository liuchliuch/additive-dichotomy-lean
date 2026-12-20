import AdditiveDichotomyRebuild.NativeFiniteFourthMomentG2RootWeights
import Mathlib.Data.ZMod.Basic

/-! A positive-dimensional prime-field line average is nonscalar in a
faithfully represented highest-root group over a proper field extension. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley Module
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {K : Type} [Field K] [Finite K]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem g2_prime_line_nonscalar {p : ℕ} [Fact p.Prime] [CharP K p]
    (hK : p < Nat.card K) (σ : adjointGroup .G2 K →* Module.End ℂ V)
    (hn : σ (g2Root 7 (1:K)) ≠ 1) (c : ℂ) :
    (∑ r : ZMod p, σ (g2Root 7 ((ZMod.castHom (dvd_refl p) K) r))) ≠
      c • (1:Module.End ℂ V) := by
  classical
  let i : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  let A (x : K) := σ (g2Root 7 x)
  have hA (x y : K) : A (x+y) = A x*A y := by
    simp only [A,g2Root_add,map_mul]
  have hA0 : A 0 = 1 := by simp [A]
  have hComm (x y : K) : Commute (A x) (A y) := by
    show A x*A y = A y*A x
    rw [← hA,← hA,add_comm]
  have hp : p.Prime := Fact.out
  letI : NeZero p := ⟨hp.ne_zero⟩
  let root : Multiplicative K →* adjointGroup .G2 K :=
    { toFun := fun x => g2Root 7 x.toAdd
      map_one' := g2Root_zero 7
      map_mul' := fun x y => g2Root_add 7 x.toAdd y.toAdd }
  have hPow (x : K) : A x^p=1 := by
    have h : (Multiplicative.ofAdd x : Multiplicative K)^p=1 := by
      apply Multiplicative.toAdd.injective
      change p • x=0
      rw [← Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K p,zero_smul]
    change ((σ.comp root) (Multiplicative.ofAdd x))^p=1
    rw [← map_pow,h,map_one]
  let ζ : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨B,μ,hB⟩ := CFSG.RankThree.PartOne.exists_basis_common_eigenvectors_of_pow_eq_one
    hζ A hComm hPow
  obtain ⟨j,hj⟩ : ∃ j, μ 1 j ≠ 1 := by
    by_contra! h
    apply hn
    change A 1=1
    apply B.ext
    intro k
    rw [hB,h k,one_smul,Module.End.one_apply]
  let v := B j
  let χ (t : K) := μ t j
  have hv : v ≠ 0 := B.ne_zero j
  have he (x : K) : A x v=χ x • v := hB x j
  have hχ (x y : K) : χ (x+y)=χ x*χ y := by
    apply smul_left_injective ℂ hv
    change χ (x+y) • v = (χ x*χ y) • v
    rw [← he (x+y),hA x y,Module.End.mul_apply,he y,map_smul,he x,smul_smul,
      mul_comm (χ y) (χ x)]
  have hχ0 : χ 0=1 := by
    apply smul_left_injective ℂ hv
    change χ 0 • v = (1:ℂ) • v
    rw [← he 0,hA0,Module.End.one_apply,one_smul]
  have hχPow (x : K) : χ x^p=1 := by
    have h : (A x).HasEigenvector (χ x) v := ⟨Module.End.mem_eigenspace_iff.mpr (he x),hv⟩
    have hh := h.pow_apply p
    rw [hPow,Module.End.one_apply] at hh
    exact smul_left_injective ℂ hv (hh.symm.trans (one_smul _ _).symm)
  have hχNz (x : K) : χ x ≠ 0 := by
    intro h
    exact one_ne_zero (by simpa only [h,zero_pow hp.ne_zero] using (hχPow x).symm)
  have hKer : ∃ s : K, s ≠ 0 ∧ χ s=1 := by
    by_contra! h
    let C (x : K) : rootsOfUnity p ℂ :=
      ⟨Units.mk0 (χ x) (hχNz x),(mem_rootsOfUnity' _ _).mpr (hχPow x)⟩
    have hi : Function.Injective C := by
      intro x y hxy
      have heq : χ x=χ y := congrArg (fun z : rootsOfUnity p ℂ => (z.val:ℂ)) hxy
      have hxy' : χ (x-y)=1 := by
        rw [sub_eq_add_neg,hχ,heq,← hχ,add_neg_cancel,hχ0]
      exact sub_eq_zero.mp (Classical.byContradiction fun hne => h (x-y) hne hxy')
    exact (not_le_of_gt hK) ((Nat.card_le_card_of_injective C hi).trans
      (card_rootsOfUnity (R := ℂ) (k := p)))
  obtain ⟨s,hs,hχs⟩ := hKer
  let H := g2LongTorus (Units.mk0 s hs)
  let w := σ H⁻¹ v
  have hw : w ≠ 0 := by
    intro hz
    have h := congrArg (σ H) hz
    change σ H (σ H⁻¹ v) = σ H 0 at h
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply,map_zero] at h
    exact hv h
  have hMove : g2Root 7 (1:K)*H⁻¹=H⁻¹*g2Root 7 s := by
    have hH : H*g2Root 7 (1:K)*H⁻¹=g2Root 7 s := by
      simpa only [H,MulAut.conj_apply,Units.val_mk0,mul_one] using
        g2LongTorus_conj_highest (Units.mk0 s hs) (1:K)
    rw [← hH]
    group
  have hw1 : A 1 w=w := by
    have h := DFunLike.congr_fun (congrArg σ hMove) v
    simp only [map_mul] at h
    change (A 1*σ H⁻¹) v = (σ H⁻¹*A s) v at h
    rw [Module.End.mul_apply,Module.End.mul_apply,he,hχs,one_smul] at h
    exact h
  have hNat (n : ℕ) : A (n:K) w=w := by
    induction n with
    | zero => rw [Nat.cast_zero,hA0,Module.End.one_apply]
    | succ n ih => rw [Nat.cast_succ,hA,Module.End.mul_apply,hw1,ih]
  have hLine (r : ZMod p) : A (i r) w=w := by
    rw [← ZMod.natCast_zmod_val r,map_natCast]
    exact hNat r.val
  let L : Module.End ℂ V := ∑ r : ZMod p, A (i r)
  have hL : A 1*L=L := by
    change A 1 * (∑ r : ZMod p, A (i r)) = _
    rw [Finset.mul_sum]
    simp_rw [← hA,← i.map_one,← i.map_add]
    exact (Equiv.addLeft (1:ZMod p)).bijective.sum_comp (fun r => A (i r))
  intro hSc
  change L=c • (1:Module.End ℂ V) at hSc
  have hE := DFunLike.congr_fun hSc w
  change L w = _ at hE
  simp only [L,LinearMap.sum_apply,hLine,Finset.sum_const,Finset.card_univ,ZMod.card,
    LinearMap.smul_apply,Module.End.one_apply] at hE
  rw [← Nat.cast_smul_eq_nsmul ℂ] at hE
  have hc : (p:ℂ)=c := smul_left_injective ℂ hw hE
  rw [hSc,mul_smul_comm,mul_one] at hL
  exact hn (smul_right_injective _ (hc ▸ Nat.cast_ne_zero.mpr hp.ne_zero) hL)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
