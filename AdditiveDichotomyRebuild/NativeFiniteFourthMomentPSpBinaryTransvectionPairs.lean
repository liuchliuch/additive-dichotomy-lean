import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpBinaryPointSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSignedIncidence
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentDetOneInvolutionTrace
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentSoclePrimeKernel

/-! Literal binary projective points index the raw long-root
involutions and their two conjugacy types of off-diagonal pairs. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open CFSG.ClassicalInvolution.Models.SymplecticPairs (gram)
open NativeResidualAlmostSimple NativeClassTwoOperatorSystemRepresentatives
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis Representation Module
open scoped Matrix BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [Fintype F] {a : ℕ}

private theorem binary_univ [DecidableEq F] (hF : Nat.card F=2) :
    (Finset.univ:Finset F)={(0:F),1} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ,←Nat.card_eq_fintype_card,hF]
  simp [zero_ne_one]

/-- A binary projective point is represented by its unique nonzero
vector. -/
theorem binary_pointRep_ofVec (hF : Nat.card F=2) (v : LongRootSpace a F) (hv : v ≠ 0) :
    pointRep (SpPoint.ofVec v hv)=v := by
  classical
  have h := pointRep_mem_line (SpPoint.ofVec v hv)
  rw [line_ofVec] at h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  have hc0 : c ≠ 0 := by
    intro he
    exact pointRep_ne_zero (SpPoint.ofVec v hv) (by simpa [he] using hc.symm)
  have hc1 : c=1 := by
    have hm := Finset.mem_univ c
    rw [binary_univ hF,Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.resolve_left hc0
  simpa only [hc1,one_smul] using hc.symm

def binaryPointRoot (x : SpPoint a F) : StatedSp a F := spTransvection (pointRep x) 1

theorem binaryPointRoot_smul (hF : Nat.card F=2) (g : StatedSp a F) (x : SpPoint a F) :
    binaryPointRoot (g • x)=g*binaryPointRoot x*g⁻¹ := by
  obtain ⟨v,hv,rfl⟩ := x.exists_ofVec
  rw [smul_ofVec]
  unfold binaryPointRoot
  rw [binary_pointRep_ofVec hF,binary_pointRep_ofVec hF,
    CFSG.RankThree.PartOne.CTP.spTransvection_conj]
  rfl

theorem binaryRootAverage_eq_half_one_add {G ι : Type*}
    [Group G] [Fintype ι] [DecidableEq ι]
    (hF : Nat.card F=2) (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G)
    (x : SpPoint a F) :
    rootAverage ρ β (pointRep x) =
      (2:ℂ)⁻¹ • ((1:Mat ι)+(ρ (β (binaryPointRoot x))).val) := by
  classical
  unfold rootAverage
  have hz : spTransvection (pointRep x) 0=1 := (longRootHom (pointRep x)).map_one
  rw [binary_univ hF,Finset.sum_insert (by simp [zero_ne_one]),Finset.sum_singleton,
    hz,map_one,map_one,←Nat.card_eq_fintype_card,hF]
  rfl

private theorem binaryPointRoot_ne_one (x : SpPoint a F) : binaryPointRoot x ≠ 1 := by
  intro h
  have hv := pointRep_ne_zero x
  obtain ⟨u,hu⟩ : ∃ u, spForm a F u (pointRep x) ≠ 0 := by
    by_contra! hz
    exact hv (spForm_nondegenerate.2 _ hz)
  have hh := congrArg (fun z : StatedSp a F => spEnd z u) h
  change spEnd (spTransvection (pointRep x) 1) u = _ at hh
  rw [spEnd_spTransvection,spEnd_one,Module.End.one_apply,one_mul,add_eq_left] at hh
  exact hv ((smul_eq_zero.mp hh).resolve_left hu)

/-- There is an actual orthogonal pair whose nonidentity product is
an involution. The two standard left basis vectors supply it. -/
theorem exists_binary_point_orthogonal_involution_pair [CharP F 2]
    (hF : Nat.card F=2) (ha : 2 ≤ a) :
    ∃ x y : SpPoint a F, x ≠ y ∧ SpOrth x y ∧
      (binaryPointRoot x*binaryPointRoot y)^2=1 ∧ binaryPointRoot x*binaryPointRoot y ≠ 1 := by
  classical
  let i : Fin a := ⟨0,by omega⟩
  let j : Fin a := ⟨1,by omega⟩
  have hij : i ≠ j := by
    intro h
    have he := congrArg Fin.val h
    change 0=1 at he
    omega
  let u : LongRootSpace a F := Pi.single (Sum.inl i) 1
  let v : LongRootSpace a F := Pi.single (Sum.inl j) 1
  let w : LongRootSpace a F := Pi.single (Sum.inr i) 1
  have hu : u ≠ 0 := fun hz => (one_ne_zero : (1:F) ≠ 0)
    (by simpa [u] using congrFun hz (Sum.inl i))
  have hv : v ≠ 0 := fun hz => (one_ne_zero : (1:F) ≠ 0)
    (by simpa [v] using congrFun hz (Sum.inl j))
  let x := SpPoint.ofVec u hu
  let y := SpPoint.ofVec v hv
  have hU : pointRep x=u := binary_pointRep_ofVec hF u hu
  have hV : pointRep y=v := binary_pointRep_ofVec hF v hv
  have hxy : x ≠ y := by
    intro he
    have h := hU.symm.trans ((congrArg pointRep he).trans hV)
    exact (one_ne_zero : (1:F) ≠ 0)
      (by simpa [u,v,Pi.single_apply,hij,hij.symm] using congrFun h (Sum.inl i))
  have hO : SpOrth x y := by
    apply (spOrth_ofVec_iff hu hv).mpr
    simp [u,v,CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag.pairedSympForm_single_inl]
  have huv : spForm a F u v=0 := by
    dsimp [u,v]
    rw [spForm_apply,_root_.single_dotProduct,Matrix.mulVec_single]
    simp [gram]
  have hvu : spForm a F v u=0 := by
    rw [←spForm_isAlt.neg_eq u v,huv,neg_zero]
  have hwU : spForm a F w u=1 := by
    dsimp [w,u]
    rw [spForm_apply,_root_.single_dotProduct,Matrix.mulVec_single]
    simp [gram,Matrix.one_apply,CharTwo.neg_eq]
  have hwV : spForm a F w v=0 := by
    dsimp [w,v]
    rw [spForm_apply,_root_.single_dotProduct,Matrix.mulVec_single]
    simp [gram,Matrix.one_apply,hij]
  have hU₂ : binaryPointRoot x ^ 2=1 := longRoot_pow_prime _ _
  have hV₂ : binaryPointRoot y ^ 2=1 := longRoot_pow_prime _ _
  have hC : Commute (binaryPointRoot x) (binaryPointRoot y) := by
    unfold binaryPointRoot
    rw [hU,hV]
    apply mul_inv_eq_iff_eq_mul.mp
    rw [CFSG.RankThree.PartOne.CTP.spTransvection_conj,spEnd_spTransvection,hvu,
      mul_zero,zero_smul,add_zero]
  refine ⟨x,y,hxy,hO,by rw [hC.mul_pow,hU₂,hV₂,one_mul],?_⟩
  intro h
  have he : binaryPointRoot x=binaryPointRoot y := by
    have hi := mul_eq_one_iff_inv_eq.mp h
    have h₂ : (binaryPointRoot x)⁻¹=binaryPointRoot x :=
      inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hU₂)
    exact h₂.symm.trans hi
  have hw := congrArg (fun z : StatedSp a F => spEnd z w) he
  unfold binaryPointRoot at hw
  rw [hU,hV,spEnd_spTransvection,spEnd_spTransvection,hwU,hwV,one_mul,one_smul,
    mul_zero,zero_smul,add_zero,add_eq_left] at hw
  exact hu hw

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
