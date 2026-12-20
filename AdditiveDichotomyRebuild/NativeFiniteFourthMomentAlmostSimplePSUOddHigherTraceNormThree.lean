import CFSG.LocalAnalysis.ComponentInitial.FieldUnitaryNorm
import CFSG.LinearAlgebra.LinearGroups.UnitaryVectorCount
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-! The field-nine trace and quadratic norm sign needed for the signed orbit. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open CFSG.LocalAnalysis.ComponentInitial
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private theorem zmod_three_trace_norm_sum (t : ZMod 3) :
    (∑ v : ZMod 3 × ZMod 3, if v ≠ (0,0) ∧ 2*v.1=t then
        (if v.1^2+v.2^2=1 then (1:ℤ) else -1) else 0) =
      if t=0 then 2 else -1 := by
  fin_cases t <;> decide

/-- At field order nine, each nonzero trace coset contributes minus one
to the quadratic norm sign sum; the nonzero part of the zero coset contributes two. -/
theorem q3_trace_norm_sign_sum {F : Type*} [Field F] [Fintype F] (h : UnitaryFieldData 3 1 F)
    (t : h.fixedField) :
    (∑ x : F, if x≠0 ∧ h.trace x=(t:F) then
        (if h.norm x=1 then (1:ℤ) else -1) else 0) =
      if t=0 then 2 else -1 := by
  classical
  let K := h.fixedField
  let e : K ≃+* ZMod 3 :=
    FiniteField.ringEquivOfCardEq (by
      simpa only [Nat.card_eq_fintype_card,ZMod.card,pow_one] using h.card_fixedField)
  obtain ⟨x,hx⟩ := h.exists_bar_ne
  let ζ := x-h.bar x
  have hζ : ζ≠0 := sub_ne_zero.mpr hx.symm
  have hζbar : h.bar ζ=-ζ := by
    dsimp only [ζ]
    rw [map_sub,h.bar_bar]
    ring
  letI : CharP F 3 := h.charP
  have h2 : (2 : F)≠0 := by
    intro he
    have := (CharP.cast_eq_zero_iff F 3 2).mp he
    norm_num at this
  have hζ2 : ζ^2=-1 := by
    let ζ2 : K := ⟨ζ^2,by change h.bar (ζ^2)=ζ^2; rw [map_pow,hζbar]; ring⟩
    have hcases : e ζ2=0 ∨ e ζ2=1 ∨ e ζ2=-1 := by
      have hAll : ∀ a : ZMod 3, a=0 ∨ a=1 ∨ a = -1 := by decide
      exact hAll _
    rcases hcases with he | he | he
    · exfalso
      have hx : ζ2=0 := e.injective (by simpa using he)
      exact pow_ne_zero _ hζ (congrArg Subtype.val hx)
    · exfalso
      have hx : ζ2=1 := e.injective (by simpa using he)
      have hz : ζ^2=1 := congrArg Subtype.val hx
      rcases mul_self_eq_one_iff.mp (by simpa only [pow_two] using hz) with hz | hz
      · rw [hz,map_one] at hζbar
        apply h2
        linear_combination hζbar
      · rw [hz,map_neg,map_one] at hζbar
        apply h2
        linear_combination -hζbar
    · exact congrArg Subtype.val (e.injective (by simpa using he) : ζ2=(-1 : K))
  let a (y : F) : K := ⟨(y+h.bar y)/2,by
    change h.bar ((y+h.bar y)/2)=(y+h.bar y)/2
    rw [map_div₀,map_add,h.bar_bar,map_ofNat,add_comm]⟩
  let b (y : F) : K := ⟨(y-h.bar y)/(2*ζ),by
    change h.bar ((y-h.bar y)/(2*ζ))=(y-h.bar y)/(2*ζ)
    rw [map_div₀,map_sub,h.bar_bar,map_mul,map_ofNat,hζbar,mul_neg,← neg_sub,neg_div_neg_eq]⟩
  let g (v : K × K) : F := (v.1 : F)+(v.2 : F)*ζ
  have hgbar (v : K × K) : h.bar (g v)=(v.1 : F)-(v.2 : F)*ζ := by
    dsimp only [g]
    rw [map_add,map_mul,show h.bar (v.1 : F) = v.1 from v.1.property,
      show h.bar (v.2 : F) = v.2 from v.2.property,hζbar,mul_neg,sub_eq_add_neg]
  let E : F ≃ K × K := {
    toFun := fun y => (a y,b y)
    invFun := g
    left_inv := fun y => by
      change (y+h.bar y)/2+(y-h.bar y)/(2*ζ)*ζ=y
      field_simp [h2,hζ]
      ring
    right_inv := fun v => by
      apply Prod.ext
      · apply Subtype.ext
        change (g v+h.bar (g v))/2=(v.1 : F)
        rw [hgbar]
        dsimp only [g]
        field_simp [h2]
        ring
      · apply Subtype.ext
        change (g v-h.bar (g v))/(2*ζ)=(v.2 : F)
        rw [hgbar]
        dsimp only [g]
        field_simp [h2,hζ]
        ring }
  let Q : K × K ≃ ZMod 3 × ZMod 3 := Equiv.prodCongr e.toEquiv e.toEquiv
  let U := E.trans Q
  have hg0 (v : K × K) : g v=0 ↔ v=(0,0) := by
    have hzero : g (0,0)=0 := by simp [g]
    exact ⟨fun he => E.symm.injective (he.trans hzero.symm),fun he => he.symm ▸ hzero⟩
  have htrace (v : K × K) : h.trace (g v) = (2*v.1 : K) := by
    rw [UnitaryFieldData.trace,hgbar]
    push_cast
    rw [show ((2 : K) : F) = 2 from map_ofNat K.subtype 2]
    dsimp [g]
    ring
  have hnorm (v : K × K) : h.norm (g v) = (v.1^2+v.2^2 : K) := by
    rw [UnitaryFieldData.norm,hgbar]
    push_cast
    dsimp [g]
    linear_combination -(v.2 : F)^2 * hζ2
  have hc (v : ZMod 3 × ZMod 3) :
      (if U.symm v≠0 ∧ h.trace (U.symm v)=(t:F) then
        (if h.norm (U.symm v)=1 then (1:ℤ) else -1) else 0) =
      (if v≠(0,0) ∧ 2*v.1=e t then (if v.1^2+v.2^2=1 then (1:ℤ) else -1) else 0) := by
    let w := Q.symm v
    have hw : Q w=v := Q.apply_symm_apply v
    change (if g w≠0 ∧ h.trace (g w)=(t:F) then
      (if h.norm (g w)=1 then (1:ℤ) else -1) else 0)=_
    have h0 : w=(0,0) ↔ v=(0,0) :=
      ⟨fun he => by simpa [Q,he] using hw.symm,
        fun he => Q.injective (by simpa [Q,he] using hw)⟩
    have hw₁ : e w.1=v.1 := congrArg Prod.fst hw
    have hw₂ : e w.2=v.2 := congrArg Prod.snd hw
    have htr : ((2*w.1 : K) : F)=(t:F) ↔ 2*v.1=e t := by
      rw [SetLike.coe_eq_coe,← e.injective.eq_iff]
      simp only [map_mul,map_ofNat,hw₁]
    have hn : ((w.1^2+w.2^2 : K) : F)=1 ↔ v.1^2+v.2^2=1 := by
      rw [← Subfield.coe_one K,SetLike.coe_eq_coe,← e.injective.eq_iff]
      simp [hw₁,hw₂]
    simp only [ne_eq,htrace,hnorm,hg0,h0,htr,hn]
  rw [← U.symm.bijective.sum_comp (fun x : F => if x≠0 ∧ h.trace x=(t:F) then
    (if h.norm x=1 then (1:ℤ) else -1) else 0)]
  simp_rw [hc]
  simpa only [e.map_eq_zero_iff] using zmod_three_trace_norm_sum (e t)

/-- The nonorthogonal entry in a hyperbolic pair reduces to this signed
shell sum on the actual Hermitian complement. -/
theorem q3_weighted_hermitian_shell_sum {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [FiniteDimensional F V]
    (h : UnitaryFieldData 3 1 F) {B : V →ₛₗ[h.bar] V →ₗ[F] F}
    (hB : B.IsSymm) (hBl : B.SeparatingLeft) {m : ℕ}
    (hm : Module.finrank F V = m) (hm₀ : 1 ≤ m) :
    (∑ y : V, ∑ x : F, if x≠0 ∧ h.trace x = -B y y then
        (if h.norm x=1 then (1:ℤ) else -1) else 0) =
      2*(-1)^m*3^m := by
  classical
  have hcount := (CFSG.LinearGroups.unitary_hermitian_vector_count h hB hBl hm hm₀).1
  have hrow (y : V) :
      (∑ x : F, if x≠0 ∧ h.trace x = -B y y then
        (if h.norm x=1 then (1:ℤ) else -1) else 0) = if B y y=0 then 2 else -1 := by
    let t : h.fixedField := ⟨-B y y,by
      change h.bar (-B y y)=-B y y
      rw [map_neg,hB.eq y y]⟩
    have ht : t=0 ↔ B y y=0 := by
      change (⟨-B y y, _⟩ : h.fixedField)=0 ↔ _
      rw [← Subtype.coe_inj,show ((0 : h.fixedField) : F)=0 from rfl,neg_eq_zero]
    simpa only [show (t:F)=-B y y from rfl,ht] using q3_trace_norm_sign_sum h t
  rw [Finset.sum_congr rfl (fun y _ => hrow y)]
  have hh (y : V) :
      (if B y y=0 then (2:ℤ) else -1) = 3*(if B y y=0 then 1 else 0)-1 := by
    split <;> norm_num
  rw [Finset.sum_congr rfl (fun y _ => hh y),Finset.sum_sub_distrib,← Finset.mul_sum]
  have hz : (∑ y : V, if B y y=0 then (1:ℤ) else 0)=Nat.card {y : V // B y y=0} := by
    rw [Finset.sum_boole,Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_of_subtype (Finset.univ.filter fun y : V => B y y=0) (by simp)).symm
  rw [hz,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card]
  have hcard : Nat.card V = 3^(2*m) := by
    rw [Module.natCard_eq_pow_finrank (K := F),hm,h.card,← pow_mul]
  rw [hcard,Nat.cast_pow]
  norm_num [pow_one] at hcount ⊢
  let a := (3:ℤ)^(m-1)
  have ha₂ : (3:ℤ)^(2*m-1)=3*a^2 := by
    rw [show 2*m-1=(m-1)*2+1 by omega,pow_succ,pow_mul]
    simp [a,mul_comm]
  have ha₁ : (3:ℤ)^m=3*a := by
    conv_lhs => rw [show m=m-1+1 by omega,pow_succ]
    simp [a,mul_comm]
  have ha₃ : (3:ℤ)^(2*m)=9*a^2 := by
    rw [mul_comm 2 m,pow_mul,ha₁]
    ring
  rw [hcount,ha₁,ha₂,ha₃]
  change 3*(3*a^2+(-1)^m*2*a)-9*a^2=2*(-1)^m*(3*a)
  ring

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
