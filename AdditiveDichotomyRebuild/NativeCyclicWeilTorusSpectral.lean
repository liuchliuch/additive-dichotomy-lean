import AdditiveDichotomyRebuild.NativeCyclicBlockCenterIncidence
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.Polynomial.Basic

/-! Exact simultaneous eigencharacters of the elementary abelian cubic torus over
the four-element field. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open scoped Polynomial
open Polynomial Module.End

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

abbrev TorusUnitEncoding (F : Type*) [Field F] := Multiplicative (ZMod 3) ≃* Fˣ

theorem exists_torusUnitEncoding [Finite F] (hF : Nat.card F = 4) :
    Nonempty (TorusUnitEncoding F) := by
  have hc : Nat.card Fˣ = 3 := by rw [Nat.card_units,hF]
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Nontrivial Fˣ := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [← Nat.card_eq_fintype_card,hc]; decide)
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u,hu⟩ := exists_ne (1 : Fˣ)
  exact ⟨zmodMulEquivOfGenerator (fun x => mem_zpowers_of_prime_card hc hu (g' := x)) hc⟩

def torusUnitValue (q : TorusUnitEncoding F) (a : ZMod 3) : F :=
  (q (Multiplicative.ofAdd a) : Fˣ).val

theorem torusUnitValue_injective (q : TorusUnitEncoding F) :
    Function.Injective (torusUnitValue q) :=
  Units.val_injective.comp (q.injective.comp Multiplicative.ofAdd.injective)

@[simp] theorem torusUnitValue_zero (q : TorusUnitEncoding F) : torusUnitValue q 0 = 1 := by
  change (q 1).val = 1
  simp only [map_one,Units.val_one]

theorem torusUnitValue_add (q : TorusUnitEncoding F) (a b : ZMod 3) :
    torusUnitValue q (a+b) = torusUnitValue q a * torusUnitValue q b := by
  change (q (Multiplicative.ofAdd a * Multiplicative.ofAdd b)).val = _
  simp only [map_mul,Units.val_mul,torusUnitValue]

theorem torusUnitValue_pow (q : TorusUnitEncoding F) (a b : ZMod 3) :
    torusUnitValue q (a*b) = torusUnitValue q a ^ b.val := by
  change (q (Multiplicative.ofAdd (a*b))).val = _
  have hb : a*b = b.val • a := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val, smul_eq_mul, mul_comm]
  rw [hb]
  change (q ((Multiplicative.ofAdd a) ^ b.val)).val = _
  simp only [map_pow,Units.val_pow_eq_pow_val,torusUnitValue]

private theorem roots_of_torusEncoding (q : TorusUnitEncoding F) :
    let a := torusUnitValue q 1
    a ^ 3 = 1 ∧ a ≠ 1 ∧ a ^ 2 ≠ 1 ∧ a ≠ a^2 := by
  intro a
  have h1 : a ≠ 1 := by
    intro h
    have he : (1 : ZMod 3) = 0 :=
      torusUnitValue_injective q (h.trans (torusUnitValue_zero q).symm)
    exact one_ne_zero he
  have h3 : a^3 = 1 := by
    change (q (Multiplicative.ofAdd (1 : ZMod 3))).val ^ 3 = 1
    rw [← Units.val_pow_eq_pow_val,← map_pow]
    have h : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by decide
    simp only [h,map_one,Units.val_one]
  have ha0 : a ≠ 0 := Units.ne_zero _
  have h2 : a^2 ≠ 1 := by
    intro h
    apply h1
    rw [pow_succ,h,one_mul] at h3
    exact h3
  have h12 : a ≠ a^2 := by
    intro h
    apply h1
    have hcancel : a*1 = a*a := by rw [mul_one,← pow_two,← h]
    exact (mul_left_cancel₀ ha0 hcancel).symm
  exact ⟨h3,h1,h2,h12⟩

private theorem cubicPolynomial_factors (a : F) (ha : a ≠ 1) (h3 : a^3 = 1) :
    ((X-C a) * (X-C (a^2))) * (X-C (1:F)) = (X : F[X])^3 - C 1 := by
  have hsum : 1 + a + a^2 = 0 := by
    have hfactor : (a-1)*(1+a+a^2) = 0 := by
      calc
        _ = a^3-1 := by ring
        _ = 0 := sub_eq_zero.mpr h3
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr ha)
  have hprod : a*a^2 = 1 := by rw [← pow_succ', h3]
  have hpair : a + a^2 + a*a^2 = 0 := by rw [hprod]; linear_combination hsum
  calc
    _ = X^3 - C (1+a+a^2)*X^2 + C (a+a^2+a*a^2)*X - C (a*a^2) := by
      simp only [map_one,map_add,map_mul]
      ring
    _ = _ := by rw [hsum,hpair,hprod]; simp

private theorem cubic_eigenspace_span (q : TorusUnitEncoding F) (f : Module.End F V)
    (hf : f^3 = 1) : (⨆ a : F, f.eigenspace a) = ⊤ := by
  let a := torusUnitValue q 1
  obtain ⟨ha3,ha1,ha2,ha12⟩ := roots_of_torusEncoding q
  let Q := X-C a
  let R := X-C (a^2)
  let S := X-C (1:F)
  have hcQR : IsCoprime Q R :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ha12).isUnit
  have hcQS : IsCoprime Q S :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ha1).isUnit
  have hcRS : IsCoprime R S :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ha2).isUnit
  have hfit : Polynomial.aeval f ((Q*R)*S) = 0 := by
    change Polynomial.aeval f (((X-C a)*(X-C (a^2)))*(X-C (1:F))) = 0
    rw [cubicPolynomial_factors a ha1 ha3]
    simp [hf]
  have hr (b : F) : LinearMap.ker (Polynomial.aeval f (X-C b)) = f.eigenspace b := by
    rw [eigenspace_def]
    simp [Algebra.algebraMap_eq_smul_one]
  refine top_unique ?_
  calc
    ⊤ = LinearMap.ker (Polynomial.aeval f ((Q*R)*S)) := by rw [hfit,LinearMap.ker_zero]
    _ = (LinearMap.ker (Polynomial.aeval f Q) ⊔ LinearMap.ker (Polynomial.aeval f R)) ⊔
        LinearMap.ker (Polynomial.aeval f S) := by
      rw [← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime f (hcQS.mul_left hcRS),
        ← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hcQR]
    _ ≤ ⨆ a : F, f.eigenspace a := by
      change LinearMap.ker (Polynomial.aeval f (X-C a)) ⊔
        LinearMap.ker (Polynomial.aeval f (X-C (a^2))) ⊔
        LinearMap.ker (Polynomial.aeval f (X-C (1:F))) ≤ _
      rw [hr,hr,hr]
      exact sup_le (sup_le (le_iSup _ _) (le_iSup _ _)) (le_iSup _ _)

abbrev TorusElements (n : ℕ) := Multiplicative (sumZero n)

private theorem torus_pow_three (t : TorusElements n) : t^3 = 1 := by
  change (3 : ℕ) • (Multiplicative.toAdd t) = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod 3)]
  have h : ((3 : ℕ) : ZMod 3) = 0 := by decide
  rw [h,zero_smul]

def TorusJointSpace (T : TorusElements n →* Module.End F V) (χ : TorusElements n → F) :
    Submodule F V := ⨅ t, (T t).eigenspace (χ t)

theorem mem_torusJointSpace_iff (T : TorusElements n →* Module.End F V)
    (χ : TorusElements n → F) (v : V) :
    v ∈ TorusJointSpace T χ ↔ ∀ t, T t v = χ t • v := by
  simp only [TorusJointSpace,Submodule.mem_iInf,mem_eigenspace_iff]

theorem torusJointSpace_spans [FiniteDimensional F V] [CharP F 2]
    (q : TorusUnitEncoding F) (T : TorusElements n →* Module.End F V) :
    (⨆ χ, TorusJointSpace T χ) = ⊤ := by
  have hPow (t : TorusElements n) : (T t)^3 = 1 := by rw [← map_pow,torus_pow_three,map_one]
  have hSimple (t : TorusElements n) : (T t).IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C' 2 3 (1:F) (by decide) one_ne_zero).squarefree
    simp [hPow t]
  have hComm : Pairwise (fun i j : TorusElements n => Commute (T i) (T j)) := by
    intro i j _
    exact (show Commute i j from mul_comm i j).map T
  have hSpans (t : TorusElements n) : (⨆ a : F, (T t).maxGenEigenspace a) = ⊤ :=
    (hSimple t).iSup_maxGenEigenspace_eq_top_iff.mpr (cubic_eigenspace_span q (T t) (hPow t))
  have h := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (ι := TorusElements n) T hComm hSpans
  simpa only [TorusJointSpace,fun t => (hSimple t).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
    using h

theorem torusJointSpace_independent (T : TorusElements n →* Module.End F V) :
    iSupIndep (TorusJointSpace T) := by
  have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T
    (fun i j a => Module.End.mapsTo_maxGenEigenspace_of_comm
      ((show Commute j i from mul_comm j i).map T) a)
  exact h.mono fun χ => iInf_mono fun _ => Module.End.eigenspace_le_maxGenEigenspace

/-- A nonzero simultaneous eigenvector forces the eigenvalues to be an ordinary
additive character of the exponent space, with values in F₃. -/
theorem torusJointSpace_nonzero_character (q : TorusUnitEncoding F)
    (T : TorusElements n →* Module.End F V) (χ : TorusElements n → F)
    {v : V} (hv : v ≠ 0) (hχ : v ∈ TorusJointSpace T χ) :
    ∃ w : sumZero n →ₗ[ZMod 3] ZMod 3, ∀ t : sumZero n,
      χ (Multiplicative.ofAdd t) = torusUnitValue q (w t) := by
  have he := (mem_torusJointSpace_iff T χ v).mp hχ
  have oneχ : χ 1 = 1 := by
    apply smul_left_injective F hv
    simpa using (he 1).symm
  have mulχ (s t : TorusElements n) : χ (s*t) = χ s * χ t := by
    apply smul_left_injective F hv
    change χ (s*t) • v = (χ s * χ t) • v
    rw [← he (s*t),map_mul,Module.End.mul_apply,he t,map_smul,he s,smul_smul,mul_comm (χ t) (χ s)]
  have nzχ (t : TorusElements n) : χ t ≠ 0 := by
    intro hz
    have h := mulχ t t⁻¹
    rw [mul_inv_cancel,oneχ,hz,zero_mul] at h
    exact one_ne_zero h
  let χ' : TorusElements n →* Fˣ :=
    { toFun := fun t => Units.mk0 (χ t) (nzχ t)
      map_one' := Units.ext oneχ
      map_mul' := fun s t => Units.ext (mulχ s t) }
  let m := q.symm.toMonoidHom.comp χ'
  let wAdd : sumZero n →+ ZMod 3 :=
    { toFun := fun t => (m (Multiplicative.ofAdd t)).toAdd
      map_zero' := congrArg Multiplicative.toAdd (map_one m)
      map_add' := fun s t => congrArg Multiplicative.toAdd
        (map_mul m (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)) }
  let w := wAdd.toZModLinearMap 3
  refine ⟨w, fun t => ?_⟩
  change χ (Multiplicative.ofAdd t) =
    (q (q.symm (χ' (Multiplicative.ofAdd t)))).val
  simp only [q.apply_symm_apply,χ',MonoidHom.coe_mk,OneHom.coe_mk,Units.val_mk0]

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
