import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUPairTrace
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryOppositionComplement

/-! Arithmetic of the exact source degree, the positive axial rank, and
restriction of the full Gram formula to an opposition chart. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped BigOperators Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

/-- The exact Weil degree gives the positive axial rank and the scalar
relations required for the mixed and even opposition estimates. -/
theorem psu_axis_degree_arithmetic {n d : ℕ} (hn : 4≤n)
    (hD : 3*(d:ℤ)=(2:ℤ)^n-(-1)^n) :
    let a := (2:ℕ)^(n-2)
    let b := d-a
    let x := (-2:ℝ)^(n-2)
    let τ := (d:ℂ)-2*(a:ℂ)
    a<d ∧ 0<b ∧ τ≠0 ∧ (d:ℂ)^2-τ^2≠0 ∧ ((d:ℂ)+τ)/2=(b:ℂ) ∧
      3*(b:ℝ)*x=(a:ℝ)*(x-1) ∧
      d^2 ≤ (2*a*b+(a^2-1)+2)+(b^2-1) := by
  let m := n-2
  let a := (2:ℕ)^m
  let b := d-a
  let s := (-1:ℤ)^m
  let τ := (d:ℂ)-2*(a:ℂ)
  let x := (-2:ℤ)^m
  have hp (z : ℤ) : z^n=z^m*z^2 := by
    rw [←pow_add]
    congr 1
    omega
  have hD' : 3*(d:ℤ)=4*(a:ℤ)-s := by
    rw [hp (2:ℤ),hp (-1:ℤ)] at hD
    norm_num [a,s] at hD ⊢
    linear_combination hD
  have hsign : s^2=1 := by dsimp only [s]; rw [←pow_mul,mul_comm,pow_mul]; norm_num
  have ha₂ : (2:ℤ) ≤ (a:ℤ) := by
    have hm : 1 ≤ m := by dsimp only [m]; omega
    simpa [a] using pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hm
  have ha : 0<a := by positivity
  have hal : (a:ℤ)<(d:ℤ) := by nlinarith
  have hau : (d:ℤ)<2*(a:ℤ) := by nlinarith
  have hlt : a<d := by exact_mod_cast hal
  have hb : 0<b := Nat.sub_pos_of_lt hlt
  have hab : a+b=d := Nat.add_sub_of_le hlt.le
  have hab_ℂ : (a:ℂ)+(b:ℂ)=(d:ℂ) := by exact_mod_cast hab
  have hτ : τ≠0 := by
    intro hz
    change (d:ℂ)-2*(a:ℂ)=0 at hz
    have he : (d:ℂ)=2*(a:ℂ) := sub_eq_zero.mp hz
    have heZ : (d:ℤ)=2*(a:ℤ) := by exact_mod_cast he
    exact hau.ne heZ
  have hdet : (d:ℂ)^2-τ^2≠0 := by
    have he : (d:ℂ)^2-τ^2=4*(a:ℂ)*(b:ℂ) := by
      dsimp only [τ]
      linear_combination 4*(a:ℂ)*(-hab_ℂ)
    rw [he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr ha.ne.symm))
      (Nat.cast_ne_zero.mpr hb.ne.symm)
  have htr : ((d:ℂ)+τ)/2=(b:ℂ) := by dsimp only [τ]; linear_combination -hab_ℂ
  have hxb : 3*(b:ℤ)*x=(a:ℤ)*(x-1) := by
    have hx : x=s*(a:ℤ) := by
      dsimp only [x,s,a]
      push_cast
      rw [show (-2:ℤ)=(-1)*2 by norm_num,mul_pow]
    have hs : s*x=(a:ℤ) := by rw [hx,←mul_assoc,←pow_two,hsign,one_mul]
    have h : (a:ℤ)+(b:ℤ)=(d:ℤ) := by exact_mod_cast hab
    linear_combination x*hD' + 3*x*h - hs
  change a<d ∧ 0<b ∧ τ≠0 ∧ (d:ℂ)^2-τ^2≠0 ∧ ((d:ℂ)+τ)/2=(b:ℂ) ∧ _ ∧ _
  refine ⟨hlt,hb,hτ,hdet,htr,?_,?_⟩
  · dsimp only [x] at hxb
    exact_mod_cast hxb
  · change d^2 ≤ (2*a*b+(a^2-1)+2)+(b^2-1)
    have hae : (a^2-1)+1=a^2 :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ ha.ne.symm))
    have hbe : (b^2-1)+1=b^2 :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hb.ne.symm))
    have hc : (a+b)^2=a^2+2*a*b+b^2 := by ring
    rw [hab] at hc
    dsimp only [m,a,b] at hc hae hbe ⊢
    omega

/-- The exact Gram formula is a nonzero multiple of `xI-A` plus a
constant matrix. The coefficient is uniform on the full polar space. -/
theorem psuLineGramFormula_axis_coefficients {F : Type} [Field F] {r ε : ℕ}
    (h : UnitaryFieldData 2 1 F) (hr : 2≤r) [DecidableEq (UnitaryLines h r ε)]
    {d : ℕ} (hd : 2≤d) (hD : 3*(d:ℤ)=(2:ℤ)^(2*r+ε)-(-1)^(2*r+ε)) :
    ∃ α β : ℂ, α≠0 ∧ ∀ L M, psuLineGramFormula h d L M =
      α*(unitaryLineParameter r ε*(if L=M then 1 else 0)-unitaryLineIncidence h r ε L M)+β := by
  let X := UnitaryLines h r ε
  let x := unitaryLineParameter r ε
  let a := (2:ℕ)^(2*r+ε-2)
  let τ := (d:ℂ)-2*(a:ℂ)
  let v := (Nat.card X:ℂ)
  let k := 1+4*(x^2+x-2)/6
  let c := v*((d:ℂ)-τ^2/d)/((d:ℂ)^2-1)
  let α := c*(2/(3*x))
  let β := c*((2/(3*x))*(k-x)/v)+τ^2/d
  let _ : Finite F := h.finite
  let _ : Fintype X := Fintype.ofFinite _
  let _ : Nonempty X := unitaryLines_nonempty (ε:=ε) h hr
  have hv : v≠0 := by dsimp only [v]; rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hx : x≠0 := pow_ne_zero _ (by norm_num)
  have hd₀ : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hd₁ : (d:ℂ)^2-1≠0 := by
    have hl : 1<d^2 := by have := Nat.pow_le_pow_left hd 2; omega
    have hi : (1:ℤ)<(d:ℤ)^2 := by exact_mod_cast hl
    exact_mod_cast (sub_ne_zero.mpr hi.ne.symm : (d:ℤ)^2-1≠0)
  have hdet := (psu_axis_degree_arithmetic (by omega : 4≤2*r+ε) hD).2.2.2.1
  have hcast : (a:ℂ)=(2:ℂ)^(2*r+ε-2) := by simp [a]
  have hδ : (d:ℂ)-τ^2/d≠0 := by
    have he : (d:ℂ)-τ^2/d = ((d:ℂ)^2-τ^2)/d := by field_simp [hd₀]
    rw [he]
    exact div_ne_zero hdet hd₀
  have hc : c≠0 := div_ne_zero (mul_ne_zero hv hδ) hd₁
  refine ⟨α,β,mul_ne_zero hc (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hx)),?_⟩
  intro L M
  simp only [psuLineGramFormula,←hcast,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,rankThreeAllOnes,smul_eq_mul,mul_one]
  change c*((2/3)*(if L=M then 1 else 0)-(2/(3*x))*unitaryLineIncidence h r ε L M+
      (2/(3*x))*(k-x)/v)+τ^2/d=
    α*(x*(if L=M then 1 else 0)-unitaryLineIncidence h r ε L M)+β
  have he : (2/(3*x))*x=(2/3:ℂ) := by field_simp [hx]
  dsimp only [α,β]
  linear_combination -c*(if L=M then (1:ℂ) else 0)*he

/-- The literal three entries in the full moment-two transvection Gram. -/
theorem psuLineGramFormula_exact_entries {F : Type} [Field F] {r ε : ℕ}
    (h : UnitaryFieldData 2 1 F) (hr : 2≤r) [DecidableEq (UnitaryLines h r ε)]
    {d : ℕ} (hd : 2≤d) (hD : 3*(d:ℤ)=(2:ℤ)^(2*r+ε)-(-1)^(2*r+ε))
    (L M : UnitaryLines h r ε) :
    let a := (2:ℂ)^(2*r+ε-2)
    let s := (-1:ℂ)^(2*r+ε)
    psuLineGramFormula h d L M = if L=M then (d:ℂ) else
      if LineOrth h L M then (a-s)/3 else (a+2*s)/3 := by
  classical
  let X := UnitaryLines h r ε
  let x := unitaryLineParameter r ε
  let a := (2:ℂ)^(2*r+ε-2)
  let s := (-1:ℂ)^(2*r+ε)
  let τ := (d:ℂ)-2*a
  let v := (Nat.card X:ℂ)
  let k := 1+4*(x^2+x-2)/6
  let c := v*((d:ℂ)-τ^2/d)/((d:ℂ)^2-1)
  let _ : Finite F := h.finite
  let _ : Fintype X := Fintype.ofFinite _
  let _ : Nonempty X := unitaryLines_nonempty (ε:=ε) h hr
  have hv : v≠0 := by dsimp only [v]; rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hv' : v=(16*x^2+4*x-2)/6 := unitaryLines_card_eq h hr
  have hx : x≠0 := pow_ne_zero _ (by norm_num)
  have hd₀ : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hd₁ : (d:ℂ)^2-1≠0 := by
    have hl : 1<d^2 := by have := Nat.pow_le_pow_left hd 2; omega
    have hi : (1:ℤ)<(d:ℤ)^2 := by exact_mod_cast hl
    exact_mod_cast (sub_ne_zero.mpr hi.ne.symm : (d:ℤ)^2-1≠0)
  have hs : s*s=1 := by dsimp [s]; rw [←pow_add,←two_mul,pow_mul]; norm_num
  have hsign : s=1 ∨ s= -1 := mul_self_eq_one_iff.mp hs
  have hxa : x=s*a := by
    dsimp only [x,a,s,unitaryLineParameter]
    rw [show (-2:ℂ)=(-1)*2 by norm_num,mul_pow]
    conv_rhs => rw [show 2*r+ε=2+(2*r+ε-2) by omega,pow_add]
    norm_num
  have hxs : s*x=a := by rw [hxa,←mul_assoc,hs,one_mul]
  have hD₀ : 3*(d:ℂ)=(2:ℂ)^(2*r+ε)-s := by dsimp only [s]; exact_mod_cast hD
  have hpow : (2:ℂ)^(2*r+ε)=4*a := by
    conv_lhs => rw [show 2*r+ε=2+(2*r+ε-2) by omega,pow_add]
    norm_num [a]
  rw [hpow] at hD₀
  have hα : c*(2/(3*x))=s := by
    dsimp only [c,τ]
    field_simp [hd₀,hd₁,hx]
    rcases hsign with h₁ | h₁
    · have he : (d:ℂ)=(4*a-1)/3 := by rw [h₁] at hD₀; linear_combination hD₀/3
      rw [hv',hxa,he,h₁]
      ring
    · have he : (d:ℂ)=(4*a+1)/3 := by rw [h₁] at hD₀; linear_combination hD₀/3
      rw [hv',hxa,he,h₁]
      ring
  have hβ : c*((2/(3*x))*(k-x)/v)+τ^2/d=(a+2*s)/3 := by
    rw [mul_div_assoc,←mul_assoc,hα]
    dsimp only [τ,k]
    field_simp [hv,hd₀]
    rcases hsign with h₁ | h₁
    · have he : (d:ℂ)=(4*a-1)/3 := by rw [h₁] at hD₀; linear_combination hD₀/3
      rw [hv',hxa,he,h₁]
      ring
    · have he : (d:ℂ)=(4*a+1)/3 := by rw [h₁] at hD₀; linear_combination hD₀/3
      rw [hv',hxa,he,h₁]
      ring
  have hδ : c*(2/3)=s*x := by
    rw [←hα,mul_assoc]
    congr 1
    field_simp [hx]
  have hentry : psuLineGramFormula h d L M =
      s*(x*(if L=M then 1 else 0)-unitaryLineIncidence h r ε L M)+(a+2*s)/3 := by
    simp only [psuLineGramFormula,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,rankThreeAllOnes,smul_eq_mul,mul_one]
    change c*((2/3)*(if L=M then 1 else 0)-(2/(3*x))*unitaryLineIncidence h r ε L M+
      (2/(3*x))*(k-x)/v)+τ^2/d=_
    linear_combination hβ + (if L=M then (1:ℂ) else 0)*hδ - unitaryLineIncidence h r ε L M*hα
  rw [hentry]
  by_cases he : L=M
  · subst M
    simp only [ite_true,unitaryLineIncidence_diag,mul_one]
    linear_combination hxs-hD₀/3
  · by_cases ho : LineOrth h L M
    · simp [he,ho,unitaryLineIncidence]
      ring
    · simp [he,ho,unitaryLineIncidence,a,s]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
