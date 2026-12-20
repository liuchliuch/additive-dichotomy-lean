import AdditiveDichotomyRebuild.NativeTetrahedralOddCanonicalModel
import AdditiveDichotomyRebuild.NativeTetrahedralPermutationGram

/-! Extend the sum-zero natural permutation anchor by the norm-one
constant line, and lift the resulting odd frame to actual Clifford matrices. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower Matrix NativeCanonicalWeilOrbits
open NativeCyclicChargeNormalizer NativeCanonicalWeilCenter NativeWeilFusionCapacity
open NativeTetrahedral NativeFlowPlacementFamily
open FiniteMomentCommutant CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary
open CFSG.ClassicalGroups.UnitaryFlag
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {F : Type} [Field F] [Finite F] [CharP F 2]
variable {m : ℕ}

private abbrev SumZero (F : Type) [Field F] (m : ℕ) :=
  supportedSumZero (F:=F) (I:=Fin (m+1)) Finset.univ

private def lastCoordinates (m : ℕ) :
    (Fin (m+1)→F) ≃ₗ[F] ((Fin m→F)×F) where
  toFun x := (Fin.init x,x (Fin.last m))
  invFun x := Fin.snoc x.1 x.2
  left_inv := Fin.snoc_init_self
  right_inv p := Prod.ext
    (Fin.init_snoc (α := fun _ : Fin (m+1) => F) p.2 p.1)
    (Fin.snoc_last (α := fun _ : Fin (m+1) => F) p.2 p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev ones (F : Type) [Field F] (m : ℕ) : Fin (m+1)→F := fun _ => 1

private theorem sum_ones (hn : Odd (m+1)) : wireSum (ones F m)=1 :=
  wireSum_ones_of_odd (by simpa using hn)

private def zeroSumProjection (hn : Odd (m+1)) : (Fin (m+1)→F) →ₗ[F] SumZero F m :=
  (LinearMap.id-(wireSum (F:=F) (I:=Fin (m+1))).smulRight (ones F m)).codRestrict _
    (fun x => ⟨by
      change wireSum (x-wireSum x • ones F m)=0
      rw [map_sub,map_smul,sum_ones hn,smul_eq_mul,mul_one,sub_self],
      by simp⟩)

private theorem sumZero_add_ones (hn : Odd (m+1)) (x : SumZero F m) (c : F) :
    wireSum (x.val+c • ones F m)=c := by
  rw [map_add,map_smul,x.property.1,sum_ones hn,smul_eq_mul,mul_one,zero_add]

private def naturalWireCoordinates (hn : Odd (m+1)) :
    (Fin (m+1)→F) ≃ₗ[F] (SumZero F m×F) where
  toFun x := (zeroSumProjection hn x,wireSum x)
  invFun y := y.1.val+y.2 • ones F m
  left_inv x := by
    change x-wireSum x • ones F m+wireSum x • ones F m=x
    exact sub_add_cancel _ _
  right_inv y := by
    have hy := sumZero_add_ones hn y.1 y.2
    apply Prod.ext
    · apply Subtype.ext
      change y.1.val + y.2 • ones F m - wireSum (y.1.val + y.2 • ones F m) • ones F m = y.1.val
      rw [hy,add_sub_cancel_right]
    · exact hy
  map_add' x y := Prod.ext (map_add (zeroSumProjection hn) x y) (map_add wireSum x y)
  map_smul' c x := Prod.ext (map_smul (zeroSumProjection hn) c x) (map_smul wireSum c x)

private theorem sumZero_hermitian_split (hn : Odd (m+1)) (σ : F≃+*F)
    (x y : SumZero F m) (c d : F) :
    hermitianDot σ (x.val+c • ones F m) (y.val+d • ones F m) =
      hermitianDot σ x.val y.val + σ c*d := by
  have hx : (∑ i : Fin (m+1), x.val i)=0 := x.property.1
  have hy : (∑ i : Fin (m+1), y.val i)=0 := y.property.1
  have hLeft : (∑ i : Fin (m+1), σ (x.val i)*d)=0 := by
    rw [←Finset.sum_mul,←map_sum,hx,map_zero,zero_mul]
  have hRight : (∑ i : Fin (m+1), σ c*y.val i)=0 := by
    rw [←Finset.mul_sum,hy,mul_zero]
  have hconst : (∑ _ : Fin (m+1), σ c*d)=σ c*d := by
    calc
      _ = ∑ i : Fin (m+1), (σ c*d)*ones F m i := by simp [ones]
      _ = (σ c*d)*(∑ i : Fin (m+1), ones F m i) := (Finset.mul_sum _ _ _).symm
      _ = σ c*d := by rw [show (∑ i : Fin (m+1), ones F m i)=1 from sum_ones hn,mul_one]
  simp only [hermitianDot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,show ∀ i, ones F m i=1 by intro i; rfl,
    mul_one,map_add,add_mul,mul_add,Finset.sum_add_distrib,hLeft,hRight,hconst,add_zero,zero_add]

/-- Extend exactly the selected permutation coordinates on sum-zero
vectors. The physical constant direction is the last coordinate. -/
theorem exists_odd_natural_frame_from_sum_zero_anchor
    (hF : Nat.card F=4) (hn : Odd (m+1))
    (E : SumZero F m ≃ₗ[F] (Fin m→F))
    (hE : ∀ x y, hermitianDot (unitaryInvolution F 2 1) (E x) (E y) =
      wireSumZeroHermitian m x y) :
    ∃ Q : (Fin (m+1)→F) ≃ₗ[F] (Fin (m+1)→F),
      Q (Pi.single (Fin.last m) 1)=ones F m ∧
      (∀ x, wireSum (Q x)=x (Fin.last m)) ∧
      (∀ x y, gramForm (fourField hF) (1 : Matrix (Fin (m+1)) (Fin (m+1)) F)
          (Q x) (Q y)=gramForm (fourField hF) 1 x y) ∧
      ∀ x : SumZero F m, Q (Fin.snoc (E x) 0)=x.val := by
  let Q := ((lastCoordinates (F:=F) m).trans
    (LinearEquiv.prodCongr E.symm (LinearEquiv.refl F F))).trans (naturalWireCoordinates hn).symm
  let σ := unitaryInvolution F 2 1
  have hQ (x : Fin (m+1)→F) : Q x=(E.symm (Fin.init x)).val+x (Fin.last m) • ones F m := by
    simp only [Q,LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,LinearEquiv.refl_apply,
      lastCoordinates,naturalWireCoordinates] <;> rfl
  have hQone : Q (Pi.single (Fin.last m) 1)=ones F m := by
    have hi : Fin.init (Pi.single (Fin.last m) (1:F) : Fin (m+1) → F)=0 := by
      funext i
      simp [Fin.init,Fin.castSucc_ne_last]
    rw [hQ,hi,Pi.single_eq_same,map_zero]
    simp
  have hGram (x y : Fin (m+1)→F) :
      gramForm (fourField hF) (1 : Matrix (Fin (m+1)) (Fin (m+1)) F) x y =
        hermitianDot σ x y := by
    rw [gramForm_apply,Matrix.one_mulVec]
    unfold dotProduct hermitianDot
    apply Finset.sum_congr rfl
    intro i _
    have hbar : (fourField hF).bar (x i)=σ (x i) :=
      ((fourField hF).bar_apply (x i)).trans (unitaryInvolution_apply F 2 1 (x i)).symm
    exact congrArg (fun c : F => c*y i) hbar
  refine ⟨Q,hQone,fun x => (hQ x).symm ▸ sumZero_add_ones hn _ _,?_,?_⟩
  · intro x y
    rw [hGram,hGram,hQ,hQ,sumZero_hermitian_split hn]
    have he := hE (E.symm (Fin.init x)) (E.symm (Fin.init y))
    rw [E.apply_symm_apply,E.apply_symm_apply] at he
    change hermitianDot σ (Fin.init x) (Fin.init y) =
      hermitianDot σ (E.symm (Fin.init x)).val (E.symm (Fin.init y)).val at he
    rw [←he]
    simp only [hermitianDot,Fin.sum_univ_castSucc,Fin.init]
  · intro x
    rw [hQ,Fin.init_snoc,Fin.snoc_last,E.symm_apply_apply,zero_smul,add_zero]

/-- The anchored natural action agrees with inverse wire relabeling
on all labels, including the constant direction. -/
theorem anchored_oddNaturalAction_apply
    (hn : Odd (m+1)) (E : SumZero F m ≃ₗ[F] (Fin m→F))
    (Q : (Fin (m+1)→F) ≃ₗ[F] (Fin (m+1)→F))
    (hOne : Q (Pi.single (Fin.last m) 1)=ones F m)
    (hE : ∀ x : SumZero F m, Q (Fin.snoc (E x) 0)=x.val)
    (p : Equiv.Perm (Fin (m+1))) (a : (Fin m→F) ≃ₗ[F] (Fin m→F))
    (ha : ∀ x, a (E x)=E (wirePermutationNatural m p x)) (x : Fin (m+1)→F) (i : Fin (m+1)) :
    oddNaturalAction Q a x i=x (p⁻¹ i) := by
  have hQ (z : SumZero F m) (c : F) :
      Q (Fin.snoc (E z) c)=z.val+c • ones F m := by
    have ht : Fin.snoc (E z) c = Fin.snoc (E z) 0+c • Pi.single (Fin.last m) 1 := by
      funext j
      refine Fin.lastCases ?_ (fun l => ?_) j <;>
        simp [Fin.castSucc_ne_last]
    rw [ht,map_add,map_smul,hE,hOne]
  let z := zeroSumProjection hn x
  let c := wireSum x
  have hx : Q (Fin.snoc (E z) c)=x := (hQ z c).trans ((naturalWireCoordinates hn).symm_apply_apply x)
  have hAct : oddNaturalAction Q a x=Q (Fin.snoc (a (E z)) c) := by
    have h := Q.symm_apply_apply (Fin.snoc (E z) c)
    rw [hx] at h
    change Q (extendNatural a (Q.symm x))=Q (Fin.snoc (a (E z)) c)
    rw [h]
    apply congrArg Q
    change Fin.snoc (α := fun _ : Fin (m+1) => F)
      (a (Fin.init (Fin.snoc (E z) c : Fin (m+1) → F)))
      ((Fin.snoc (E z) c : Fin (m+1) → F) (Fin.last m)) =
        Fin.snoc (α := fun _ : Fin (m+1) => F) (a (E z)) c
    rw [Fin.init_snoc,Fin.snoc_last]
  rw [hAct,ha,hQ,←hx,hQ] <;> rfl

variable [Fintype F] [DecidableEq F]

theorem CanonicalTetrahedralOddCore.naturalHermitian
    {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1}
    (C : CanonicalTetrahedralOddCore hF w hw m) (x y : Fin (m+1)→F) :
    hermitianDot (unitaryInvolution F 2 1) (C.naturalFrame x) (C.naturalFrame y) =
      hermitianDot (unitaryInvolution F 2 1) x y := by
  have hGram (a b : Fin (m+1)→F) :
      gramForm (fourField hF) (1 : Matrix (Fin (m+1)) (Fin (m+1)) F) a b =
        hermitianDot (unitaryInvolution F 2 1) a b := by
    rw [gramForm_apply,Matrix.one_mulVec]
    unfold dotProduct hermitianDot
    apply Finset.sum_congr rfl
    intro i _
    have hbar : (fourField hF).bar (a i)=unitaryInvolution F 2 1 (a i) :=
      ((fourField hF).bar_apply (a i)).trans (unitaryInvolution_apply F 2 1 (a i)).symm
    exact congrArg (fun c : F => c*b i) hbar
  rw [←hGram,←hGram,C.naturalGram]

/-- Rebase the physical Clifford model to any prescribed compatible
natural frame while keeping exactly the same even ordinary action. -/
theorem CanonicalTetrahedralOddCore.exists_rebase
    {hF : Nat.card F=4} {w : Fˣ} {hw : w≠1}
    (D : CanonicalTetrahedralOddCore hF w hw m) (hm : 5 ≤ m)
    (Q : (Fin (m+1)→F) ≃ₗ[F] (Fin (m+1)→F))
    (hOne : Q (Pi.single (Fin.last m) 1)=(fun _ : Fin (m+1) => (1:F)))
    (hSum : ∀ x, wireSum (Q x)=x (Fin.last m))
    (hGram : ∀ x y, gramForm (fourField hF) (1 : Matrix (Fin (m+1)) (Fin (m+1)) F)
        (Q x) (Q y)=gramForm (fourField hF) 1 x y) :
    ∃ D' : CanonicalTetrahedralOddCore hF w hw m,
      D'.naturalFrame=Q ∧ D'.gramMatrix=D.gramMatrix ∧ D'.evenAction=D.evenAction ∧
      ∃ U : AmbientGroup (m+1), U∈unitarySubgroup (m+1) ∧
        ∀ g, conjugationHom U (D.action g)=D'.action g := by
  obtain ⟨W,hWC,hW,hC⟩ := exists_cubic_clifford_realizes_natural_isometry hF w hw Q hGram
  letI : Group.IsPerfect (StandardSU F m) := standardSU_perfect hF hm
  let T := conjEquiv D.gramMatrix D.gram
  obtain ⟨hAct,hFix⟩ := canonical_odd_core_realizes_and_fixed hF w hw T D.evenAction
    D.evenUnitary D.evenPauli D.evenCubic Q hOne (Unitary.toUnits W) hW hC
  have hCliff (g : StandardSU F m) : IsCliffordUnitary (matrixValue D.evenAction g) := by
    let V : Matrix.unitaryGroup (Bits m) ℂ :=
      ⟨(D.evenAction g).val,⟨D.evenUnitary g,mul_eq_one_comm.mp (D.evenUnitary g)⟩⟩
    have hV : Unitary.toUnits V=D.evenAction g := Units.ext rfl
    exact clifford_of_realizes_standard V _ (hV.symm ▸ D.evenPauli g)
  let U := Unitary.toUnits W * (Unitary.toUnits D.physicalFrame)⁻¹
  have hU : U∈unitarySubgroup (m+1) := by
    apply (unitarySubgroup (m+1)).mul_mem
    · exact ⟨Matrix.mem_unitaryGroup_iff'.mp W.property,Matrix.mem_unitaryGroup_iff.mp W.property⟩
    · apply (unitarySubgroup (m+1)).inv_mem
      exact ⟨Matrix.mem_unitaryGroup_iff'.mp D.physicalFrame.property,Matrix.mem_unitaryGroup_iff.mp D.physicalFrame.property⟩
  let D' : CanonicalTetrahedralOddCore hF w hw m :=
    ⟨D.gramMatrix,D.gram,D.evenAction,D.evenUnitary,D.evenDim,D.evenCubic,D.evenPauli,
      Q,hOne,hSum,hGram,W,hWC,hW,hC,hAct,hFix,conjugatedPlacedCore_clifford _ _ hCliff hWC,
      commutant_finrank_twelve_of_conjugate_placed_weil D.evenAction (Unitary.toUnits W) D.evenDim⟩
  refine ⟨D',rfl,rfl,rfl,U,hU,fun g => ?_⟩
  change U*(Unitary.toUnits D.physicalFrame *
      placementUnitHom _ (D.evenAction g) * (Unitary.toUnits D.physicalFrame)⁻¹)*U⁻¹ =
    Unitary.toUnits W * placementUnitHom _ (D.evenAction g) * (Unitary.toUnits W)⁻¹
  dsimp [U]
  group

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

