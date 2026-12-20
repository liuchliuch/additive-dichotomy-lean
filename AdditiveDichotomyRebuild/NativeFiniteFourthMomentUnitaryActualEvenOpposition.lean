import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryAxisChart
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentExtraspecialSquareSign
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryOppositionRank

/-! The even adjacency of literal opposite lines descends to the square
signs of the extraspecial axis kernel. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LocalAnalysis.GorensteinLyons CFSG.LocalAnalysis.GorensteinLyons.FourUnitary
open CFSG.LocalAnalysis.GorensteinLyons.FourUnitary.AxisFlag
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

variable {F : Type} [Field F] [DecidableEq F] {r ε : ℕ} (h : UnitaryFieldData 2 1 F)
local notation "V" => HypIndex r ε → F
local notation "B" => hypForm h r ε

/-- The adjacency on the even opposition sector is the sum of the two
literal center-pair entries and is injective after subtracting `xI`
on the augmentation subspace. -/
theorem unitaryAxis_evenOpposition_incidence (hr : 2 ≤ r) {e f : V} (he₀ : e ≠ 0)
    (he : B e e=0) (hf : B f f=0) (hef : B e f=1)
    [Fintype ((axisKernel B e) ⧸ Subgroup.center (axisKernel B e))]
    [DecidableEq ((axisKernel B e) ⧸ Subgroup.center (axisKernel B e))] :
    let P := axisKernel B e
    let Q := P ⧸ Subgroup.center P
    let z : P := ⟨hermTransvectionGL B he 1,transvectionGL_mem_axisKernel (hypForm_isSymm h) he⟩
    let I (g k : P) : ℂ := if B (axisApply g f) (axisApply k f)=0 then 1 else 0
    ∃ C : Matrix Q Q ℂ,
      (∀ g k : P, C (QuotientGroup.mk g) (QuotientGroup.mk k)=I g k+I g (z*k)) ∧
      ∀ v : Q → ℂ, (∑ j, v j=0) →
        (unitaryLineParameter r ε • (1:Matrix Q Q ℂ)-C) *ᵥ v=0 → v=0 := by
  classical
  let P := axisKernel B e
  let Q := P ⧸ Subgroup.center P
  let π := QuotientGroup.mk' (Subgroup.center P)
  let hB := hypForm_isSymm (r:=r) (ε:=ε) h
  let hBl := hypForm_separatingLeft (r:=r) (ε:=ε) h
  let z : P := ⟨hermTransvectionGL B he 1,transvectionGL_mem_axisKernel hB he⟩
  let x := unitaryLineParameter r ε
  have hd : 3 ≤ finrank F V := by rw [finrank_hypIndex_fun]; omega
  obtain ⟨-,ht,-,-,hcenter,-,-,hP,-,hcard,-,-⟩ :=
    four_element_unitary_axis_flag_kernel_and_regular_orbit h hB hBl hd he₀ he
  have hzOrd : orderOf z=2 := orderOf_transvection_mk hB hBl he₀ he
  have hz₂ : z^2=1 := hzOrd ▸ pow_orderOf_eq_one z
  have hzne : z≠1 := fun hz => by simp [hz] at hzOrd
  have hZ : Subgroup.center P = Subgroup.zpowers z := hcenter
  have hzc : z ∈ Subgroup.center P := transvection_mem_center hB he hf hef
  have hZ' (g : P) (hg : g ∈ Subgroup.center P) : g=1 ∨ g=z :=
    eq_one_or_eq_of_mem_zpowers hzOrd (hZ ▸ hg)
  have hsq (g : P) : g^2 ∈ Subgroup.center P := by
    rw [center_eq_ker hB hBl he₀ he hf hef]
    exact sq_mem_ker hB he hf hef g
  obtain ⟨S,hS,hSS⟩ := extraspecial_squareSign_matrix hP z hzne hz₂ hZ' hsq
  let C : Matrix Q Q ℂ := fun i j => (S (i⁻¹*j)+1)/2
  have hq : Nat.card Q=2^(2*(2*r+ε-2)) := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center P)
    rw [hP.2.2.2,hcard,finrank_hypIndex_fun,pow_add,pow_one] at h
    change 2*2^(2*(2*r+ε-2)) = Nat.card Q*2 at h
    omega
  have hx₂ : (Fintype.card Q:ℂ)=x^2 := by
    rw [←Nat.card_eq_fintype_card,hq,Nat.cast_pow,Nat.cast_ofNat]
    dsimp only [x,unitaryLineParameter]
    rw [←pow_mul, mul_comm (2*r+ε-2) 2, pow_mul, pow_mul]
    norm_num
  have hC : let D := (2:ℂ) • C-rankThreeAllOnes Q
      D*D=x^2 • (1:Matrix Q Q ℂ) := by
    let SMat : Matrix Q Q ℂ := fun i j => S (i⁻¹*j)
    have heq : (2:ℂ) • C-rankThreeAllOnes Q = SMat := by
      ext i j
      change 2*((S (i⁻¹*j)+1)/2)-1=S (i⁻¹*j)
      ring
    change ((2:ℂ) • C-rankThreeAllOnes Q)*((2:ℂ) • C-rankThreeAllOnes Q)=_
    rw [heq]
    have hS' : SMat * SMat = (Fintype.card Q:ℂ) • (1:Matrix Q Q ℂ) := hSS
    exact hS'.trans (by rw [hx₂])
  have hpair (g k : P) : B (axisApply g f) (axisApply k f)=axisPartnerCoordinate f (g⁻¹*k) := by
    have hgm : axisApply g (axisApply (g⁻¹*k) f)=axisApply k f := by
      change axisApply (g*(g⁻¹*k)) f = _
      rw [mul_inv_cancel_left]
    have hgI := mem_sesqUnitaryGroup.mp (mem_axisKernel.mp g.property).1
    exact (congrArg (B (axisApply g f)) hgm).symm.trans (hgI _ _)
  have hshift (g k : P) : g⁻¹*(z*k)=z*(g⁻¹*k) := by
    rw [←mul_assoc,Subgroup.mem_center_iff.mp hzc g⁻¹,mul_assoc]
  refine ⟨C,?_,?_⟩
  · intro g k
    change (S ((π g)⁻¹*π k)+1)/2 =
      (if B (axisApply g f) (axisApply k f)=0 then (1:ℂ) else 0) +
      (if B (axisApply g f) (axisApply (z*k) f)=0 then 1 else 0)
    rw [hpair,hpair,hshift,←map_inv,←map_mul,show S (π (g⁻¹*k)) = _ from hS (g⁻¹*k)]
    obtain ⟨hiff,hno⟩ := axisPartner_orthogonal_center_pair hB he hf hef (g⁻¹*k)
    let u := g⁻¹*k
    change _ = (if axisPartnerCoordinate f u=0 then (1:ℂ) else 0) +
      (if axisPartnerCoordinate f (z*u)=0 then 1 else 0)
    by_cases hu : axisPartnerCoordinate f u=0
    · have ht : u^2=1 := hiff.mp (Or.inl hu)
      have hz : axisPartnerCoordinate f (z*u)≠0 := fun h => hno ⟨hu,h⟩
      norm_num [hu,hz,show (g⁻¹*k)^2=1 from ht]
    · by_cases hz : axisPartnerCoordinate f (z*u)=0
      · have ht : u^2=1 := hiff.mp (Or.inr hz)
        norm_num [hu,hz,show (g⁻¹*k)^2=1 from ht]
      · have ht : u^2≠1 := fun heq => (hiff.mpr heq).elim hu hz
        norm_num [hu,hz,show (g⁻¹*k)^2≠1 from ht]
  · exact even_opposition_augmentation_injective C x (pow_ne_zero _ (by norm_num)) hC

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
