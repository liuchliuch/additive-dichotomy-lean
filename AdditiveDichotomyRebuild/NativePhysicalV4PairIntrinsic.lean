import AdditiveDichotomyRebuild.NativePhysicalV4PairInvolution
import AdditiveDichotomyRebuild.NativeSymplecticPauliNormalization

/-! Recover the literal physical same-axis pair rays in the original
intrinsic Pauli system of the actual joint sector. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics PauliSamplingCoordinates Matrix
open NativeExtraspecialOperatorBasis NativeSymplecticPauliNormalization
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeFiniteTowerCliffordAssemblyBlockIntersections
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem CommutesWithGlobals.one (n : ℕ) : CommutesWithGlobals (1 : QubitMatrix n) :=
  ⟨Commute.one_left _,Commute.one_left _⟩

theorem CommutesWithGlobals.mul {n : ℕ} {A B : QubitMatrix n}
    (hA : CommutesWithGlobals A) (hB : CommutesWithGlobals B) : CommutesWithGlobals (A*B) :=
  ⟨hA.1.mul_left hB.1,hA.2.mul_left hB.2⟩

theorem jointRestriction_one {n : ℕ} (a b : Bit) :
    jointRestriction a b (1 : QubitMatrix n) (CommutesWithGlobals.one n) = 1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change asOperator (1 : QubitMatrix n) v.val = v.val
  simpa only [one_apply_eq_self] using
    DFunLike.congr_fun (map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Bits n))) v.val

theorem jointRestriction_mul {n : ℕ} (a b : Bit) {A B : QubitMatrix n}
    (hA : CommutesWithGlobals A) (hB : CommutesWithGlobals B) :
    jointRestriction a b (A*B) (hA.mul hB) =
      jointRestriction a b A hA * jointRestriction a b B hB := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact asOperator_mul_apply A B v.val

/-- Extension by zero has exactly the trace of the operator on the joint
sector. This uses the actual range restriction of the physical projector. -/
theorem trace_jointCompressed_eq_trace_jointRestriction {n : ℕ} (hn : Even n) (a b : Bit)
    {A : QubitMatrix n} (hA : CommutesWithGlobals A) :
    (jointCompressed a b A).trace =
      LinearMap.trace ℂ (jointSector n a b) (jointRestriction a b A hA) := by
  let P := jointProjector (n := n) a b
  let S := jointSector n a b
  let J : S →ₗ[ℂ] PhysicalSpace n := S.subtype
  let K : PhysicalSpace n →ₗ[ℂ] S := (asOperator P).toLinearMap.rangeRestrict
  let R := jointRestriction a b A hA
  have hKJ : K.comp J = LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact jointProjector_fixes_sector hn v
  have hext : (asOperator (jointCompressed a b A)).toLinearMap = (J.comp R).comp K := by
    apply LinearMap.ext
    intro v
    exact asOperator_mul_apply A P v
  calc
    _ = LinearMap.trace ℂ (PhysicalSpace n) (asOperator (jointCompressed a b A)).toLinearMap := by
      symm
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,Matrix.toEuclideanLin_eq_toLin_orthonormal,
        Matrix.trace_toLin_eq]
    _ = LinearMap.trace ℂ S (K.comp (J.comp R)) := by
      rw [hext,LinearMap.trace_comp_comm' K (J.comp R)]
    _ = _ := by
      rw [← LinearMap.comp_assoc,hKJ,LinearMap.id_comp]

/-- The actual restricted same-axis physical pair. -/
def sectorPairPauli {n : ℕ} (a b : Bit) {i j : Fin n} (hij : i ≠ j) (t : Fin 4) :
    Module.End ℂ (jointSector n a b) :=
  jointRestriction a b (pairedPauli t i j) (pairLabel_commutesWithGlobals hij t)

@[simp] theorem sectorPairPauli_zero {n : ℕ} (hn : Even n) (a b : Bit) {i j : Fin n} (hij : i ≠ j) :
    sectorPairPauli a b hij 0 = 1 := by
  unfold sectorPairPauli
  rw [← jointRestriction_one a b]
  apply (jointRestriction_eq_iff_compressed_eq hn a b _ _).mpr
  rw [pairedPauli_zero]

theorem sectorPairPauli_mem_block {n : ℕ} (a b : Bit) {i j : Fin n} (hij : i ≠ j) (t : Fin 4) :
    sectorPairPauli a b hij t ∈ jointBlockSpace a b ({i,j} : Set (Fin n)) :=
  ⟨⟨pairedPauli t i j,pairLabel_commutesWithGlobals hij t⟩,
    pauli_mem_localSpace _ (pairLabel_supported t i j (by simp) (by simp)),rfl⟩

/-- The four restricted same-axis operators are independent on a pair
with one spectator. -/
theorem sectorPairPauli_linearIndependent {n : ℕ} (hn : Even n) (a b : Bit) {i j w : Fin n}
    (hij : i ≠ j) (hw : w ∉ ({i,j} : Set (Fin n))) :
    LinearIndependent ℂ (sectorPairPauli a b hij) := by
  let u (t : Fin 4) : globalCommutingSpace n :=
    ⟨pairedPauli t i j,pairLabel_commutesWithGlobals hij t⟩
  have hu : LinearIndependent ℂ u :=
    LinearIndependent.of_comp (globalCommutingSpace n).subtype
      ((physicalPauli_linearIndependent n).comp (fun t => pairLabel t i j) (pairLabel_injective i j))
  have hmem : Submodule.span ℂ (Set.range u) ≤
      (localSpace ({i,j} : Set (Fin n))).comap (globalCommutingSpace n).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact pauli_mem_localSpace _ (pairLabel_supported t i j (by simp) (by simp))
  have h := hu.map_injOn (jointRestrictionLinear a b) (by
    intro A hA B hB heq
    apply Subtype.ext
    exact jointRestriction_injective_on_localSpace hn hw a b
      (hmem hA) (hmem hB) A.property B.property heq)
  exact h

section Intrinsic

variable {n : ℕ} {a b : Bit}
variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Transport the existing intrinsic operator basis through literal
coordinates on the actual physical joint sector. -/
def jointIntrinsicBasis (B : Module.Basis ι ℂ (jointSector n a b)) (s : System P ι) :
    Module.Basis P ℂ (Module.End ℂ (jointSector n a b)) :=
  (operatorBasis s).map (Matrix.toLinAlgEquiv B).toLinearEquiv

@[simp] theorem jointIntrinsicBasis_apply (B : Module.Basis ι ℂ (jointSector n a b))
    (s : System P ι) (p : P) :
    jointIntrinsicBasis B s p = Matrix.toLinAlgEquiv B (s.representative p : Mat ι) := by
  simp [jointIntrinsicBasis]

/-- The intrinsic identity label is a nonzero scalar identity on the actual sector. -/
private theorem jointIntrinsicBasis_one (B : Module.Basis ι ℂ (jointSector n a b))
    (s : System P ι) : ∃ z : ℂ, z ≠ 0 ∧ jointIntrinsicBasis B s 1 = z • 1 := by
  have hp : project (s.representative 1) =
      project (1 : MatUnit ι) := by
    rw [map_one,NativeExtraspecialPauliFrameProjective.project_representative_one]
  obtain ⟨z,hz⟩ := (project_eq_iff _ _).mp hp
  have h := congrArg (fun u : MatUnit ι => u.val) hz
  change (s.representative 1).val = ((z : ℂ) • (1 : Mat ι)) * 1 at h
  rw [mul_one] at h
  exact ⟨z,z.ne_zero,by rw [jointIntrinsicBasis_apply,h,map_smul,map_one]⟩

/-- Each intrinsic basis ray in one proper two-site block lifts to
one of the four literal physical pair operators. For a nonidentity label
the normalized lift is a traceless involution. -/
theorem intrinsicPairRay_is_physicalPair (hn : Even n) {i j w : Fin n}
    (hij : i ≠ j) (hw : w ∉ ({i,j} : Set (Fin n)))
    (B : Module.Basis ι ℂ (jointSector n a b)) (s : System P ι) (h2 : ∀ p : P, p*p=1)
    (p : P) (hp : jointIntrinsicBasis B s p ∈ jointBlockSpace a b ({i,j} : Set (Fin n))) :
    ∃ (t : Fin 4) (c : ℂ), c ≠ 0 ∧ sectorPairPauli a b hij t = c • jointIntrinsicBasis B s p := by
  by_cases hp₀ : p = 1
  · subst p
    obtain ⟨z,hz,hzB⟩ := jointIntrinsicBasis_one B s
    refine ⟨0,z⁻¹,inv_ne_zero hz,?_⟩
    rw [sectorPairPauli_zero hn,hzB,smul_smul,inv_mul_cancel₀ hz,one_smul]
  obtain ⟨U,hU₂,hUproj,_⟩ := exists_involution_representatives s h2
  obtain ⟨z,hz⟩ := (project_eq_iff _ _).mp (hUproj p)
  have hval := congrArg (fun M : MatUnit ι => M.val) hz
  change (U p).val = ((z : ℂ) • (1 : Mat ι)) * (s.representative p).val at hval
  rw [smul_mul_assoc,one_mul] at hval
  let T := Matrix.toLinAlgEquiv B
  have hRz : T (U p).val = (z : ℂ) • jointIntrinsicBasis B s p := by
    rw [hval,map_smul,jointIntrinsicBasis_apply]
  have hmem : T (U p).val ∈ jointBlockSpace a b ({i,j} : Set (Fin n)) :=
    hRz.symm ▸ (jointBlockSpace a b ({i,j} : Set (Fin n))).smul_mem (z : ℂ) hp
  obtain ⟨A,hAS,hA⟩ := hmem
  change A.val ∈ localSpace ({i,j} : Set (Fin n)) at hAS
  change jointRestriction a b A.val A.property = T (U p).val at hA
  have htrU : (U p).val.trace = 0 := by
    rw [hval,Matrix.trace_smul,trace_representative_eq_zero s hp₀,smul_zero]
  have htrR : LinearMap.trace ℂ (jointSector n a b) (T (U p).val) = 0 := by
    change LinearMap.trace ℂ (jointSector n a b) (Matrix.toLin B B (U p).val) = _
    rwa [Matrix.trace_toLin_eq]
  have htrA : A.val.trace = 0 := by
    have ht := trace_jointCompressed_eq_trace_jointRestriction hn a b A.property
    rw [hA,htrR,trace_jointCompressed_localSpace hw a b hAS] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  let L : Finset (Fin n) := {i,j}
  have hAS' : A.val ∈ localSpace (L : Set (Fin n)) := by simpa [L] using hAS
  have hOne : (1 : QubitMatrix n) ∈ localSpace ({i,j} : Set (Fin n)) := by
    simpa [L] using localSpace_one_mem L
  have hMul : A.val * A.val ∈ localSpace ({i,j} : Set (Fin n)) := by
    simpa [L] using localSpace_mul_mem L hAS' hAS'
  have hsq : A.val * A.val = 1 := by
    apply jointRestriction_injective_on_localSpace hn hw a b hMul hOne
      (A.property.mul A.property) (CommutesWithGlobals.one n)
    rw [jointRestriction_mul a b A.property A.property,hA,← map_mul,hU₂,jointRestriction_one,map_one]
  obtain ⟨t,_,d,hd,hmodel⟩ :=
    traceless_pair_involution_is_signed_pairedPauli hij hAS A.property htrA hsq
  have hd₀ : d ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  have hsame : jointRestriction a b A.val A.property =
      jointRestriction a b (d • pairedPauli t i j) ((pairLabel_commutesWithGlobals hij t).smul d) := by
    apply (jointRestriction_eq_iff_compressed_eq hn a b _ _).mpr
    rw [hmodel]
  have he : d • sectorPairPauli a b hij t = (z : ℂ) • jointIntrinsicBasis B s p := by
    unfold sectorPairPauli
    rw [← jointRestriction_smul]
    exact hsame.symm.trans (hA.trans hRz)
  refine ⟨t,d⁻¹*z,mul_ne_zero (inv_ne_zero hd₀) z.ne_zero,?_⟩
  have hv := congrArg (fun x : Module.End ℂ (jointSector n a b) => d⁻¹ • x) he
  simpa only [smul_smul,inv_mul_cancel₀ hd₀,one_smul] using hv

/-- Coordinate membership of the actual two-site block forces all
four physical pair rays into the intrinsic basis. -/
theorem physicalPair_rays_in_intrinsicBasis (hn : Even n) {i j w : Fin n}
    (hij : i ≠ j) (hw : w ∉ ({i,j} : Set (Fin n)))
    (B : Module.Basis ι ℂ (jointSector n a b)) (s : System P ι) (h2 : ∀ p : P, p*p=1)
    (hcoord : IsCoordinate (jointIntrinsicBasis B s) (jointBlockSpace a b ({i,j} : Set (Fin n))))
    (t : Fin 4) :
    ∃ (p : P) (c : ℂ), c ≠ 0 ∧ sectorPairPauli a b hij t = c • jointIntrinsicBasis B s p := by
  classical
  let W := jointBlockSpace a b ({i,j} : Set (Fin n))
  let D := jointIntrinsicBasis B s
  let L : Set P := {p | D p ∈ W}
  have hW : W = coordinateSpace D L := coordinateSpace_labels_eq D W hcoord
  have hdim : Module.finrank ℂ W = Nat.card L := by rw [hW,coordinateSpace_finrank]
  let C (q : Fin 4) : W := ⟨sectorPairPauli a b hij q,sectorPairPauli_mem_block a b hij q⟩
  have hC : LinearIndependent ℂ C :=
    LinearIndependent.of_comp W.subtype (sectorPairPauli_linearIndependent hn a b hij hw)
  have hlow : Nat.card (Fin 4) ≤ Nat.card L := by
    rw [← hdim,Nat.card_eq_fintype_card]
    exact hC.fintype_card_le_finrank
  choose r c hc hpair using fun p : L => intrinsicPairRay_is_physicalPair hn hij hw B s h2 p.val p.property
  have hri : Function.Injective r := by
    intro p q hr
    by_contra hpq
    have hpq' : q.val ≠ p.val := fun h => hpq (Subtype.ext h.symm)
    have he : c p • D p.val = c q • D q.val := by
      calc
        _ = sectorPairPauli a b hij (r p) := (hpair p).symm
        _ = sectorPairPauli a b hij (r q) := congrArg (sectorPairPauli a b hij) hr
        _ = _ := hpair q
    have hz := congrArg (fun M => D.repr M p.val) he
    simp only [map_smul,Finsupp.smul_apply,Module.Basis.repr_self_apply,ite_true,
      ite_eq_right hpq',smul_eq_mul,mul_one,mul_zero] at hz
    exact hc p hz
  have hcard := Nat.le_antisymm (Nat.card_le_card_of_injective r hri) hlow
  have hsurj := ((Nat.bijective_iff_injective_and_card r).mpr ⟨hri,hcard⟩).2
  obtain ⟨p,rfl⟩ := hsurj t
  exact ⟨p.val,c p,hc p,hpair p⟩

/-- At width 2k, the paper's coordinate hypothesis on the k-wire
blocks gives the three nonidentity physical pair rays on every pair. -/
theorem physicalPair_rays_of_coordinate_k_blocks {k : ℕ} (hk : 3 ≤ k) {x y : Bit}
    (B : Module.Basis ι ℂ (jointSector (k+k) x y)) (s : System P ι) (h2 : ∀ p : P, p*p=1)
    (hc : ∀ J : Finset (Fin (k+k)), J.card = k →
      IsCoordinate (jointIntrinsicBasis B s) (jointBlockSpace x y (J : Set (Fin (k+k)))))
    {i j : Fin (k+k)} (hij : i ≠ j) (t : Fin 4) :
    ∃ (p : P) (c : ℂ), c ≠ 0 ∧ sectorPairPauli x y hij t = c • jointIntrinsicBasis B s p := by
  let L : Finset (Fin (k+k)) := {i,j}
  have hL : L.Nonempty := ⟨i,by simp [L]⟩
  have hLcard : L.card = 2 := Finset.card_pair_eq_two_iff.mpr hij
  have hLT : L.card < (Finset.univ : Finset (Fin (k+k))).card := by
    simp only [hLcard,Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hLT
  have hw' : w ∉ ({i,j} : Set (Fin (k+k))) := by simpa [L] using hw
  have hloc : IsCoordinate (jointIntrinsicBasis B s) (jointBlockSpace x y ({i,j} : Set (Fin (k+k)))) := by
    simpa [L] using jointBlockSpace_coordinate_of_blocks x y (jointIntrinsicBasis B s) L hL
      (by omega) (fun J => hc J.val J.property.2)
  exact physicalPair_rays_in_intrinsicBasis ⟨k,rfl⟩ hij hw' B s h2 hloc t

end Intrinsic
end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
