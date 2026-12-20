import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeFieldPositiveProjection
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedSpectrum

/-! The order-three cyclic average is the actual covered radical-center average. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeResidualAlmostSimple NativeCoprimeCentralRootLift
open NativeClassTwoOperatorSystemRepresentatives NativePauliMomentOrbits
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits
open CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open Representation Matrix Module
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {F : Type} [Field F] [Fintype F] [Fact (Nat.Prime 3)] [CharP F 3]
variable {m r ε : ℕ} (hF : Nat.card F=(3^1)^2) (h : UnitaryFieldData 3 1 F)
local notation "σ₀" => unitaryInvolution F 3 1
local notation "S" => SU σ₀ (m+2)
local notation "Z" => center0 σ₀ (unitaryInvolution_involutive hF) (m := m)
local notation "I" => hypIsotropicLines h r ε

theorem field_three_original_root_average_not_scalar
    {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (j : A.simpleSubgroup ≃* StatedProj (StatedSU (m+2) (3^1) F))
    (u : StatedProj (StatedSU (m+2) (3^1) F) ≃* hypPSU h r ε)
    (b : S →* socleLift A)
    (hb : j.toMonoidHom.comp ((socleLiftProjection A).comp b)=standardProjective hF)
    (hc : Nat.Coprime 3 (Nat.card (socleLiftProjection A).ker))
    (L : I) (hbase : Set.range (fun z : Z => u (standardProjective hF z.val))=lineRootElements h L)
    (t : socleLift A) (ht : t^3=1) (ht₀ : t≠1)
    (htL : (j.trans u) (socleLiftProjection A t) ∈ lineRootElements h L)
    (hm : 2 ≤ m) (hd : ¬ (3^1)^m ∣ Fintype.card ι) :
    ∀ c : ℂ, orderThreeRootAverage ρ t.val≠c • 1 := by
  classical
  rw [← hbase] at htL
  obtain ⟨z,hz⟩ := htL
  let π := socleLiftProjection A
  have hb' (x : S) : j (π (b x))=standardProjective hF x := DFunLike.congr_fun hb x
  have hproj : π (b z.val)=π t := (j.trans u).injective (by
    change u (j (π (b z.val)))=_
    rw [hb']
    exact hz)
  have hzPow : z^3=1 := Subtype.ext (root_pow_defining_prime hF z)
  have hLift : b z.val=t := unique_pow_lift (socleLiftProjection_ker_central A) hc hproj
    (by rw [← map_pow,root_pow_defining_prime hF z,map_one]) ht
  have hz₁ : z≠1 := by
    intro he
    apply ht₀
    rw [← hLift,he,Subgroup.coe_one,map_one]
  have hzI : z⁻¹≠z := by
    intro he
    have h₂ : z^2=1 := by
      rw [pow_two]
      exact (congrArg (fun x => x*z) he).symm.trans (inv_mul_cancel z)
    apply hz₁
    calc
      z = z^2*z := by rw [h₂, one_mul]
      _ = z^3 := (pow_succ z 2).symm
      _ = 1 := hzPow
  have hzi₁ : z⁻¹≠1 := by simpa using hz₁
  have hmem : (1:Z)∉ ({z,z⁻¹} : Finset Z) := by simp [Ne.symm hz₁, Ne.symm hzi₁]
  have hmem' : z∉ ({z⁻¹} : Finset Z) := by simp [Ne.symm hzI]
  letI : Fintype Z := Fintype.ofFinite _
  have hCard : Fintype.card Z=3 := by
    rw [Fintype.card_eq_nat_card,card_center0_three hF]
  have hUniv : (Finset.univ : Finset Z)={1,z,z⁻¹} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,hCard,Finset.card_insert_of_notMem hmem,
      Finset.card_insert_of_notMem hmem',Finset.card_singleton]
    <;> decide
  let β : Z →* G := (socleLift A).subtype.comp (b.comp (Subgroup.subtype Z))
  have hβ : β z=t.val := congrArg Subtype.val hLift
  have hAverage : representedRootAverage ρ β=orderThreeRootAverage ρ t.val := by
    unfold representedRootAverage orderThreeRootAverage
    rw [hCard,hUniv,Finset.sum_insert hmem,Finset.sum_insert hmem',Finset.sum_singleton,
      map_one β,map_one ρ,show (1 : Matrix.unitaryGroup ι ℂ).val = 1 from rfl,
      map_inv β,hβ]
    push_cast
    congr 1
    abel
  obtain ⟨-,hn⟩ := actual_unitary_root_degree_and_average_if hF ρ hρ A j b hb
    (by decide) (by decide) hm
  intro c he
  apply hn (Or.inr hd) c
  have hh := congrArg Matrix.toLin' (hAverage.trans he)
  have htoLin (g : G) : MultiplicityBellForms.representation ρ g =
      Matrix.toLin' (ρ g).val := rfl
  simpa only [representedRootAverage,unitaryRootAverage,Representation.averageMap,
    GroupAlgebra.average,map_smul,map_sum,Representation.asAlgebraHom_of,invOf_eq_inv,
    Matrix.toLin'_one,Module.End.one_eq_id,MonoidHom.comp_apply,htoLin,β] using hh

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
