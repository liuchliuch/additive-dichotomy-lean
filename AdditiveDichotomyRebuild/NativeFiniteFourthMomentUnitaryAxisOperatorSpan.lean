import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryActualEvenOpposition
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryActualOddOpposition
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryOppositionSpan

/-! The rank estimates for the literal unitary axis chart give a
lower bound for the corresponding original operator span. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LocalAnalysis.GorensteinLyons CFSG.LocalAnalysis.GorensteinLyons.FourUnitary
open CFSG.LocalAnalysis.GorensteinLyons.FourUnitary.AxisFlag
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000

variable {F : Type} [Field F] {r ε : ℕ} (h : UnitaryFieldData 2 1 F)
  {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => HypIndex r ε → F
local notation "B" => hypForm h r ε
local notation "A" => Matrix ι ι ℂ

/-- The actual unitary opposition graph gives a lower bound on the span
of its lifted root operators, together with the identity and axis. -/
theorem unitaryAxis_operator_span_lower_bound (hr : 2 ≤ r) {e f : V} (he₀ : e ≠ 0)
    (L : UnitaryLines h r ε) (hL : (L : Submodule F V)=F ∙ e)
    (he : B e e=0) (hf : B f f=0) (hef : B e f=1)
    [Fintype (axisKernel B e)] [DecidableEq (axisKernel B e)]
    (R : axisKernel B e → A) (T : A) (hT : T*T=1)
    (hR : let z : axisKernel B e :=
      ⟨hermTransvectionGL B he 1,transvectionGL_mem_axisKernel (hypForm_isSymm h) he⟩
      ∀ g, T*R g*T=R (z*g))
    (τ κ α β : ℂ) (hTtr : T.trace=τ) (htr : ∀ g, (R g).trace=τ)
    (hTpair : ∀ g, (T*R g).trace=κ)
    (hdet : (Fintype.card ι:ℂ)^2-τ^2 ≠ 0) (hα : α ≠ 0)
    (hGram : ∀ g k, (R g*R k).trace=α*(unitaryLineParameter r ε*(if g=k then 1 else 0)-
      axisOppositionIncidence h f g k)+β)
    (b : ℕ) (hxb : let x := (-2:ℝ)^(2*r+ε-2)
      3*(b:ℝ)*x=(2:ℝ)^(2*r+ε-2)*(x-1)) :
    let a := 2^(2*r+ε-2)
    2*a*b+(a^2-1)+2 ≤ finrank ℂ (Submodule.span ℂ ({1,T} ∪ Set.range R : Set A)) := by
  classical
  let P := axisKernel B e
  let Q := P ⧸ Subgroup.center P
  let a := (2:ℕ)^(2*r+ε-2)
  let _ : Fintype Q := Fintype.ofSurjective (QuotientGroup.mk : P→Q) QuotientGroup.mk_surjective
  let x := unitaryLineParameter r ε
  let hB := hypForm_isSymm (r:=r) (ε:=ε) h
  let hBl := hypForm_separatingLeft (r:=r) (ε:=ε) h
  let z : P := ⟨hermTransvectionGL B he 1,transvectionGL_mem_axisKernel hB he⟩
  let s := Equiv.mulLeft z
  let C := axisOppositionIncidence h (e:=e) f
  let t (g : P) : A →ₗ[ℂ] ℂ := (Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mulLeft ℂ (R g))
  have ht (g k : P) : t g (R k)=α*(x*(if g=k then 1 else 0)-C g k)+β := hGram g k
  have hd : 3 ≤ finrank F V := by rw [finrank_hypIndex_fun]; omega
  obtain ⟨-,ht₀,-,-,hZ,-,-,hExtra,-,hCard,-,-⟩ :=
    four_element_unitary_axis_flag_kernel_and_regular_orbit h hB hBl hd he₀ he
  have hZ' : Subgroup.center P = Subgroup.zpowers z := hZ
  have hzo : orderOf z=2 := orderOf_transvection_mk hB hBl he₀ he
  have hz₂ : z^2=1 := hzo ▸ pow_orderOf_eq_one z
  have hzne : z≠1 := fun hn => by simp [hn] at hzo
  have hzι : Function.Involutive s := by
    intro p
    change z*(z*p)=p
    rw [←mul_assoc,←pow_two,hz₂,one_mul]
  have hc : Fintype.card Q=a^2 := by
    have hc₀ := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center P)
    rw [hExtra.2.2.2,hCard,finrank_hypIndex_fun,pow_add,pow_one,
      show 2*(2*r+ε-2)=(2*r+ε-2)*2 by omega,pow_mul] at hc₀
    change 2*a^2=Nat.card Q*2 at hc₀
    rw [←Nat.card_eq_fintype_card]
    omega
  let π := QuotientGroup.mk' (Subgroup.center P)
  have hπ : Function.Surjective π := QuotientGroup.mk_surjective
  have hzπ : π z=1 := (QuotientGroup.eq_one_iff z).mpr
    (hZ'.symm ▸ Subgroup.mem_zpowers z)
  have hker (p : P) (hp : π p=1) : p=1 ∨ p=z :=
    eq_one_or_eq_of_mem_zpowers hzo (hZ' ▸ (QuotientGroup.eq_one_iff p).mp hp)
  let w := Function.surjInv hπ
  have hw (q : Q) : π (w q)=q := Function.rightInverse_surjInv hπ q
  obtain ⟨CQ,hCQ,heven⟩ := unitaryAxis_evenOpposition_incidence h hr he₀ he hf hef
  have hCQ' (g k : P) : CQ (π g) (π k)=C g k+C g (z*k) := hCQ g k
  have hei := even_opposition_synthesis_injective π hπ z hzne hzπ hker w hw R t C CQ x α β hα ht hCQ' heven
  have hodd := unitaryAxis_oddOppositionRank h hr he₀ L hL he hf hef b hxb
  have hos := odd_opposition_synthesis_rank s hzι R t C x α β hα ht
  have hdim := unitary_opposition_span_lower_bound z hz₂ w R T hT hR τ κ hTtr htr hTpair hdet
    hei (2*a*b) (hodd.trans hos)
  rw [hc] at hdim
  exact hdim

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
