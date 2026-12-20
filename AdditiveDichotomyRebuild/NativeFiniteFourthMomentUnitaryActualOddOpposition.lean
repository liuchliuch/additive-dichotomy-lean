import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryOppositionGeometry
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryOddOpposition

/-! Application of the odd rank computation to the actual unitary
opposition geometry and literal extraspecial axis action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LocalAnalysis.GorensteinLyons CFSG.LocalAnalysis.GorensteinLyons.FourUnitary
open CFSG.LocalAnalysis.GorensteinLyons.FourUnitary.AxisFlag
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

variable {F : Type} [Field F] {r ε : ℕ} (h : UnitaryFieldData 2 1 F)
local notation "V" => HypIndex r ε → F
local notation "B" => hypForm h r ε
local notation "X" => UnitaryLines h r ε

noncomputable def axisOppositionIncidence {e : V} (f : V) :
    Matrix (axisKernel B e) (axisKernel B e) ℂ := by
  classical
  exact fun g k => if B (axisApply g f) (axisApply k f)=0 then 1 else 0

/-- The literal odd opposition compression has rank at least the
combined dimension of the mixed eigenspace blocks of the original action. -/
theorem unitaryAxis_oddOppositionRank (hr : 2 ≤ r) {e f : V} (he₀ : e ≠ 0)
    (L : X) (hL : (L : Submodule F V)=F ∙ e)
    (he : B e e=0) (hf : B f f=0) (hef : B e f=1)
    [Fintype (axisKernel B e)] [DecidableEq (axisKernel B e)] (b : ℕ)
    (hxb : let x := (-2:ℝ)^(2*r+ε-2)
      3*(b:ℝ)*x=(2:ℝ)^(2*r+ε-2)*(x-1)) :
    let z : axisKernel B e := ⟨hermTransvectionGL B he 1,
      transvectionGL_mem_axisKernel (hypForm_isSymm h) he⟩
    let C := axisOppositionIncidence h (e := e) f
    let H := unitaryLineParameter r ε • (1:Matrix (axisKernel B e) (axisKernel B e) ℂ)-C
    2*2^(2*r+ε-2)*b ≤ (H*((1/2:ℂ) • (1-oppositionShiftMatrix (Equiv.mulLeft z)))).rank := by
  classical
  let P := axisKernel B e
  let a := (2:ℕ)^(2*r+ε-2)
  let x := (-2:ℝ)^(2*r+ε-2)
  let x₀ := unitaryLineParameter r ε
  let hB := hypForm_isSymm (r:=r) (ε:=ε) h
  let hBl := hypForm_separatingLeft (r:=r) (ε:=ε) h
  let z : P := ⟨hermTransvectionGL B he 1,transvectionGL_mem_axisKernel hB he⟩
  let s := Equiv.mulLeft z
  let C := axisOppositionIncidence h (e := e) f
  have hx : (x:ℂ)=x₀ := by simp [x,x₀,unitaryLineParameter]
  have hzOrd : orderOf z=2 := orderOf_transvection_mk hB hBl he₀ he
  have hz₂ : z^2=1 := hzOrd ▸ pow_orderOf_eq_one z
  have hzι : Function.Involutive s := by
    intro p
    change z*(z*p)=p
    rw [←mul_assoc,←pow_two,hz₂,one_mul]
  have hzne : z≠1 := fun hz => by simp [hz] at hzOrd
  have hfree (p : P) : s p ≠ p := fun heq => hzne (mul_right_cancel (heq.trans (one_mul p).symm))
  have hCz (g k : P) : C (s g) (s k)=C g k := by
    have hg : axisApply (s g) f=axisApply z (axisApply g f) := rfl
    have hk : axisApply (s k) f=axisApply z (axisApply k f) := rfl
    have hzI := mem_sesqUnitaryGroup.mp (mem_axisKernel.mp z.property).1
    change (if B (axisApply (s g) f) (axisApply (s k) f)=0 then (1:ℂ) else 0) = _
    rw [hg,hk,hzI]
    rfl
  have hsym (g k : P) : B (axisApply g f) (axisApply k f)=0 ↔
      B (axisApply k f) (axisApply g f)=0 := by
    rw [← hB.eq (axisApply g f) (axisApply k f)]
    exact (UnitaryFieldData.bar_eq_zero_iff h).symm
  have hHerm : C.IsHermitian := by
    change Cᴴ=C
    ext g k
    rw [Matrix.conjTranspose_apply]
    by_cases hzero : B (axisApply g f) (axisApply k f)=0
    · simp [C,axisOppositionIncidence,hzero,(hsym g k).mp hzero]
    · simp [C,axisOppositionIncidence,hzero,(hsym g k).not.mp hzero]
  have hdiag (g : P) : C g g=1 := by
    simp [C,axisOppositionIncidence,(apply_normalized g.property hf hef).1]
  have hentry (g k : P) : C g k=0 ∨ C g k=1 := by
    by_cases hzero : B (axisApply g f) (axisApply k f)=0 <;> simp [C,axisOppositionIncidence,hzero]
  have hdisj (g k : P) : C g k*C k (s g)=0 := by
    have hn := axisOppositePair_no_common h he hf hef g k
    by_cases hgk : B (axisApply g f) (axisApply k f)=0
    · have hk : B (axisApply k f) (axisApply (s g) f)≠0 :=
        fun hzero => hn ⟨hgk,(hsym (s g) k).mpr hzero⟩
      simp [C,axisOppositionIncidence,hgk,hk]
    · simp [C,axisOppositionIncidence,hgk]
  have hcard : Fintype.card P=2*a^2 := by
    have hd : 2 ≤ finrank F V := by rw [finrank_hypIndex_fun]; omega
    have hc := natCard_axisKernel hB hBl hd he₀ he hf hef
    rw [finrank_hypIndex_fun] at hc
    change Nat.card P = _ at hc
    rw [←Nat.card_eq_fintype_card,hc,show 2*(2*r+ε)-3=1+2*(2*r+ε-2) by omega,
      pow_add,show 2*(2*r+ε-2)=(2*r+ε-2)*2 by omega,pow_mul,pow_one]
  let O := {M : X // ¬ LineOrth h L M}
  let _ : Finite F := h.finite
  let _ : Fintype X := Fintype.ofFinite _
  let _ : Fintype O := Fintype.ofFinite _
  let E : P ≃ O := (axisNormalizedOrbitEquiv hB he hf hef).trans (hypNormalizedOppositeLines h L hL)
  have hC (g k : P) : C g k=unitaryLineIncidence h r ε (E g).val (E k).val := by
    have ho := hypNormalizedOppositeLines_orth_iff h L hL
      ((axisNormalizedOrbitEquiv hB he hf hef) g) ((axisNormalizedOrbitEquiv hB he hf hef) k)
    change LineOrth h (E g).val (E k).val ↔ B (axisApply g f) (axisApply k f)=0 at ho
    by_cases hgk : B (axisApply g f) (axisApply k f)=0
    · simp [C,axisOppositionIncidence,unitaryLineIncidence,hgk,ho.mpr hgk]
    · simp [C,axisOppositionIncidence,unitaryLineIncidence,hgk,ho.not.mpr hgk]
  have hrow (g : P) : ∑ k, C g k=((x:ℂ)^2+x)/2 := by
    calc
      (∑ k : P, C g k) = ∑ k : P, unitaryLineIncidence h r ε (E g).val (E k).val :=
        Finset.sum_congr rfl (fun k _ => hC g k)
      _ = ∑ k : O, unitaryLineIncidence h r ε (E g).val k.val :=
        Equiv.sum_comp E (fun k : O => unitaryLineIncidence h r ε (E g).val k.val)
      _ = _ := by rw [hx]; exact unitaryOpposition_sum_row h hr L (E g)
  have ha : 0 < a := by positivity
  have hpos : 0 < x*(x-1) := by
    let m := 2*r+ε-2
    have hm : 1 ≤ m := by omega
    have ha₂ : (2:ℝ) ≤ 2^m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hm
    have hsgn : ((-1:ℝ)^m)^2=1 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
    have hsgn' := mul_self_eq_one_iff.mp (by simpa only [pow_two] using hsgn)
    have hx' : x=(-1:ℝ)^m*(2:ℝ)^m := by
      dsimp only [x,m]
      rw [show (-2:ℝ)=(-1)*2 by norm_num,mul_pow]
    obtain hh | hh := hsgn' <;> rw [hx',hh] <;> nlinarith
  change 2*a*b ≤ ((x₀ • (1:Matrix P P ℂ)-C)*((1/2:ℂ) • (1-oppositionShiftMatrix s))).rank
  rw [←hx]
  exact odd_opposition_rank_from_shift C hHerm s hzι hfree hCz hdiag hentry hdisj a b x hcard hrow
    (by simpa only [a,Nat.cast_pow,Nat.cast_ofNat] using hxb) ha hpos

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
