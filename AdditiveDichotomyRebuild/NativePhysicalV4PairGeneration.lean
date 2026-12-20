import AdditiveDichotomyRebuild.NativePhysicalV4PauliMasks

/-! Every physical Pauli commuting with both global axes lies among the
intrinsic sector rays once the actual same-axis pairs do. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics PauliSamplingCoordinates Matrix
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {a b : Bit}
variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- An actual endomorphism of the physical sector representing an
intrinsic Pauli ray. -/
def IntrinsicJointPauliRay (B : Module.Basis ι ℂ (jointSector n a b)) (s : System P ι)
    (T : Module.End ℂ (jointSector n a b)) : Prop :=
  ∃ (p : P) (c : ℂ), c ≠ 0 ∧ T = c • jointIntrinsicBasis B s p

theorem IntrinsicJointPauliRay.smul {B : Module.Basis ι ℂ (jointSector n a b)} {s : System P ι}
    {T : Module.End ℂ (jointSector n a b)} (hT : IntrinsicJointPauliRay B s T)
    (c : ℂ) (hc : c ≠ 0) : IntrinsicJointPauliRay B s (c • T) := by
  obtain ⟨p,d,hd,he⟩ := hT
  exact ⟨p,c*d,mul_ne_zero hc hd,by rw [he,smul_smul]⟩

theorem IntrinsicJointPauliRay.mul {B : Module.Basis ι ℂ (jointSector n a b)} {s : System P ι}
    {T U : Module.End ℂ (jointSector n a b)}
    (hT : IntrinsicJointPauliRay B s T) (hU : IntrinsicJointPauliRay B s U) :
    IntrinsicJointPauliRay B s (T*U) := by
  obtain ⟨p,c,hc,hTp⟩ := hT
  obtain ⟨q,d,hd,hUq⟩ := hU
  have hpq : project (s.representative p * s.representative q) = project (s.representative (p*q)) := by
    rw [map_mul,project_representative_mul]
  obtain ⟨z,hz⟩ := (project_eq_iff _ _).mp hpq
  have he := congrArg (fun M : MatUnit ι => M.val) hz
  change (s.representative p).val * (s.representative q).val =
    ((z : ℂ) • (1 : Mat ι)) * (s.representative (p*q)).val at he
  rw [smul_mul_assoc,one_mul] at he
  have hmul : jointIntrinsicBasis B s p * jointIntrinsicBasis B s q =
      (z : ℂ) • jointIntrinsicBasis B s (p*q) := by
    simp only [jointIntrinsicBasis_apply,← map_mul,he,map_smul]
  refine ⟨p*q,c*d*z,mul_ne_zero (mul_ne_zero hc hd) z.ne_zero,?_⟩
  rw [hTp,hUq,smul_mul_assoc,mul_smul_comm,smul_smul,hmul,smul_smul]

private def maskRecognized (B : Module.Basis ι ℂ (jointSector n a b)) (s : System P ι)
    (v : Fin n → PauliMask) : Prop :=
  ∃ hv : CommutesWithGlobals (pauli (labelOfMask v)),
    IntrinsicJointPauliRay B s (jointRestriction a b (pauli (labelOfMask v)) hv)

private theorem maskRecognized_add (hn : Even n) (B : Module.Basis ι ℂ (jointSector n a b))
    (s : System P ι) {x y : Fin n → PauliMask} (hx : maskRecognized B s x)
    (hy : maskRecognized B s y) : maskRecognized B s (x+y) := by
  obtain ⟨hX,hx⟩ := hx
  obtain ⟨hY,hy⟩ := hy
  let p := labelOfMask x
  let q := labelOfMask y
  let t := labelOfMask (x+y)
  have hsumX : (∑ i : Fin n,x i) = 0 := by
    simpa only [p,labelMask_labelOfMask] using (commutesWithGlobals_iff_mask_sum_zero p).mp hX
  have hsumY : (∑ i : Fin n,y i) = 0 := by
    simpa only [q,labelMask_labelOfMask] using (commutesWithGlobals_iff_mask_sum_zero q).mp hY
  have ht : CommutesWithGlobals (pauli t) := by
    apply (commutesWithGlobals_iff_mask_sum_zero t).mpr
    change (∑ i : Fin n,labelMask (labelOfMask (x+y)) i) = _
    rw [labelMask_labelOfMask]
    simp only [Pi.add_apply,Finset.sum_add_distrib,hsumX,hsumY,add_zero]
  let f := labelPhase p q
  have hf : f ≠ 0 := labelPhase_ne_zero p q
  have hMul : pauli p * pauli q = f • pauli t := by
    change pauli p * pauli q = f • pauli (labelOfMask (x+y))
    rw [labelOfMask_add]
    exact pauli_product p q
  have hEq : jointRestriction a b (pauli p * pauli q) (hX.mul hY) =
      jointRestriction a b (f • pauli t) (ht.smul f) := by
    apply (jointRestriction_eq_iff_compressed_eq hn a b _ _).mpr
    rw [hMul]
  have hRay := hx.mul hy
  change IntrinsicJointPauliRay B s
    (jointRestriction a b (pauli p) hX * jointRestriction a b (pauli q) hY) at hRay
  rw [← jointRestriction_mul a b hX hY,hEq,jointRestriction_smul] at hRay
  refine ⟨ht,?_⟩
  simpa only [smul_smul,inv_mul_cancel₀ hf,one_smul] using hRay.smul f⁻¹ (inv_ne_zero hf)

private theorem labelOfMask_zero (n : ℕ) :
    labelOfMask (0 : Fin n → PauliMask) = globalLabel n 0 := by
  apply labelMask_injective
  rw [labelMask_labelOfMask]
  funext i
  simp [labelMask,globalLabel]

/-- The actual pair rays generate every physical ray in the centralizer
of both globals on this sector. -/
theorem physicalCentralizer_rays_in_intrinsic (hn : Even n) (hn₂ : 2 ≤ n)
    (B : Module.Basis ι ℂ (jointSector n a b)) (s : System P ι)
    (hpair : ∀ (i j : Fin n) (hij : i ≠ j) (t : Fin 4),
      IntrinsicJointPauliRay B s (sectorPairPauli a b hij t))
    (p : Label n) (hp : CommutesWithGlobals (pauli p)) :
    IntrinsicJointPauliRay B s (jointRestriction a b (pauli p) hp) := by
  let r : Fin n := ⟨0,by omega⟩
  let r' : Fin n := ⟨1,by omega⟩
  have hne : r ≠ r' := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hone : IntrinsicJointPauliRay B s 1 := by
    simpa only [sectorPairPauli_zero hn] using hpair r r' hne 0
  let H : AddSubgroup (Fin n → PauliMask) :=
    { carrier := {v | maskRecognized B s v}
      zero_mem' := by
        change maskRecognized B s (0 : Fin n → PauliMask)
        unfold maskRecognized
        rw [labelOfMask_zero]
        change ∃ h : CommutesWithGlobals (globalPauli n 0),
          IntrinsicJointPauliRay B s (jointRestriction a b (globalPauli n 0) h)
        rw [globalPauli_zero]
        exact ⟨CommutesWithGlobals.one n,by rwa [jointRestriction_one]⟩
      add_mem' := maskRecognized_add hn B s
      neg_mem' := by
        intro v hv
        have hv' : -v = v := by
          funext t
          exact neg_eq_iff_add_eq_zero.mpr (pauliMask_add_self (v t))
        rwa [hv'] }
  let v := labelMask p
  have hzero : (∑ t : Fin n,v t) = 0 := (commutesWithGlobals_iff_mask_sum_zero p).mp hp
  have hm (j : Fin n) (hj : j ∈ (Finset.univ : Finset (Fin n)).erase r) :
      anchoredPairMask r j (v j) ∈ H := by
    have hrj : r ≠ j := (Finset.ne_of_mem_erase hj).symm
    change maskRecognized B s (labelMask (pairLabel (pauliMaskByte.symm (v j)) r j))
    unfold maskRecognized
    rw [labelOfMask_labelMask]
    exact ⟨pairLabel_commutesWithGlobals hrj _,hpair r j hrj _⟩
  have hV := H.sum_mem (fun j hj => hm j hj)
  rw [mask_eq_sum_anchoredPairs r v hzero] at hV
  change maskRecognized B s (labelMask p) at hV
  unfold maskRecognized at hV
  rw [labelOfMask_labelMask] at hV
  exact hV.2

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
