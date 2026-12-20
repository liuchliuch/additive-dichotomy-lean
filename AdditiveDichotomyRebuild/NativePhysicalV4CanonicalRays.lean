import AdditiveDichotomyRebuild.NativePhysicalV4PairGeneration

/-! An independent full-size family of actual physical centralizer
rays, with a fixed zero mask at one wire and one parity anchor. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics PauliSamplingCoordinates Matrix
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev FreeMaskWire {n : ℕ} (r s : Fin n) := {i : Fin n // i ≠ r ∧ i ≠ s}

abbrev FreeMaskData {n : ℕ} (r s : Fin n) := FreeMaskWire r s → PauliMask

def canonicalMask {n : ℕ} (r s : Fin n) (x : FreeMaskData r s) : Fin n → PauliMask :=
  ∑ i : FreeMaskWire r s, anchoredPairMask r i.val (x i)

theorem canonicalMask_sum_zero {n : ℕ} (r s : Fin n) (x : FreeMaskData r s) :
    (∑ i : Fin n, canonicalMask r s x i) = 0 := by
  classical
  simp only [canonicalMask,Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  exact anchoredPairMask_sum_zero j.property.1.symm (x j)

theorem canonicalMask_at_freeWire {n : ℕ} (r s : Fin n)
    (x : FreeMaskData r s) (t : FreeMaskWire r s) : canonicalMask r s x t.val = x t := by
  classical
  simp only [canonicalMask,Finset.sum_apply,anchoredPairMask_apply,t.property.1,false_or,
    Subtype.val_inj]
  simp

theorem canonicalMask_at_zeroWire {n : ℕ} {r s : Fin n} (hrs : r ≠ s) (x : FreeMaskData r s) :
    canonicalMask r s x s = 0 := by
  classical
  change (∑ i : FreeMaskWire r s, anchoredPairMask r i.val (x i)) s = 0
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [anchoredPairMask_apply,ite_eq_right]
  exact not_or.mpr ⟨hrs.symm,t.property.2.symm⟩

def canonicalLabel {n : ℕ} (r s : Fin n) (x : FreeMaskData r s) : Label n :=
  labelOfMask (canonicalMask r s x)

theorem canonicalLabel_commutesWithGlobals {n : ℕ} (r s : Fin n) (x : FreeMaskData r s) :
    CommutesWithGlobals (pauli (canonicalLabel r s x)) := by
  apply (commutesWithGlobals_iff_mask_sum_zero _).mpr
  simp only [canonicalLabel,labelMask_labelOfMask,canonicalMask_sum_zero]

theorem canonicalLabel_injective {n : ℕ} (r s : Fin n) : Function.Injective (canonicalLabel r s) := by
  intro x y h
  have he := congrArg labelMask h
  simp only [canonicalLabel,labelMask_labelOfMask] at he
  funext t
  exact (canonicalMask_at_freeWire r s x t).symm.trans
    ((congrFun he t.val).trans (canonicalMask_at_freeWire r s y t))

theorem canonicalLabel_supported {n : ℕ} {r s : Fin n} (hrs : r ≠ s) (x : FreeMaskData r s) :
    canonicalLabel r s x ∈ supportedLabels ({s} : Set (Fin n))ᶜ := by
  intro i hi
  have his : i = s := by simpa using hi
  subst i
  apply pauliMaskByte.injective
  change pauliMaskByte (pauliMaskByte.symm (canonicalMask r s x s)) = pauliMaskByte 0
  rw [Equiv.apply_symm_apply,canonicalMask_at_zeroWire hrs,pauliMaskByte_zero]

theorem card_freeMaskData {n : ℕ} {r s : Fin n} (hrs : r ≠ s) :
    Fintype.card (FreeMaskData r s) = 4^(n-2) := by
  classical
  let J : Finset (Fin n) := (Finset.univ.erase r).erase s
  have hJ : J.card = n-2 := by
    have hs : s ∈ (Finset.univ : Finset (Fin n)).erase r := by simp [hrs.symm]
    change ((Finset.univ.erase r).erase s).card = _
    rw [Finset.card_erase_of_mem hs,Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ,Fintype.card_fin]
    omega
  let e : FreeMaskWire r s ≃ J := (Equiv.refl (Fin n)).subtypeEquiv fun t => by
    simp [J,and_comm]
  have hcard : Fintype.card (FreeMaskWire r s) = n-2 :=
    (Fintype.card_congr e).trans ((Fintype.card_coe J).trans hJ)
  rw [Fintype.card_fun,hcard]
  simp [PauliMask]

def canonicalSectorRay {n : ℕ} (a b : Bit) (r s : Fin n) (x : FreeMaskData r s) :
    Module.End ℂ (jointSector n a b) :=
  jointRestriction a b (pauli (canonicalLabel r s x)) (canonicalLabel_commutesWithGlobals r s x)

/-- Orthogonality of distinct canonical physical cosets makes the actual
restricted family linearly independent. -/
theorem canonicalSectorRay_linearIndependent {n : ℕ} (hn : Even n) (a b : Bit)
    {r s : Fin n} (hrs : r ≠ s) : LinearIndependent ℂ (canonicalSectorRay a b r s) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc x
  let raw (y : FreeMaskData r s) : globalCommutingSpace n :=
    ⟨pauli (canonicalLabel r s y),canonicalLabel_commutesWithGlobals r s y⟩
  let A := ∑ y : FreeMaskData r s, c y • raw y
  have hA : jointRestrictionLinear a b A = 0 := by
    change jointRestrictionLinear a b (∑ y : FreeMaskData r s,c y • raw y) = 0
    rw [map_sum]
    simp only [map_smul]
    exact hc
  have hAz : jointRestrictionLinear a b A = jointRestrictionLinear a b 0 := by
    rw [hA,map_zero]
  have hcomp : jointCompressed a b A.val = 0 := by
    have h := (jointRestriction_eq_iff_compressed_eq hn a b A.property
      (show CommutesWithGlobals (0 : globalCommutingSpace n).val from (0 : globalCommutingSpace n).property)).mp hAz
    simpa [jointCompressed] using h
  have hAval : A.val = ∑ y : FreeMaskData r s, c y • pauli (canonicalLabel r s y) := by
    change (globalCommutingSpace n).subtype (∑ y : FreeMaskData r s,c y • raw y) = _
    simp only [map_sum,map_smul]
    rfl
  let p := canonicalLabel r s x
  have htrace := congrArg (fun T : QubitMatrix n => Matrix.trace (pauli p * T)) hcomp
  change Matrix.trace (pauli p * (A.val * jointProjector a b)) = _ at htrace
  rw [hAval,Finset.sum_mul,Matrix.mul_sum,Matrix.trace_sum] at htrace
  simp only [smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,mul_zero,Matrix.trace_zero] at htrace
  have hs : (∑ y : FreeMaskData r s,
      c y • Matrix.trace (pauli p * (pauli (canonicalLabel r s y) * jointProjector a b))) =
      c x • Matrix.trace (pauli p * (pauli p * jointProjector a b)) := by
    apply Finset.sum_eq_single x
    · intro y _ hy
      have hneq : p ≠ canonicalLabel r s y := fun he => hy ((canonicalLabel_injective r s he).symm)
      have hncoset := supported_labels_not_sameGlobalCoset (show s ∉ ({s} : Set (Fin n))ᶜ by simp)
        (canonicalLabel_supported hrs x) (canonicalLabel_supported hrs y) hneq
      rw [← Matrix.mul_assoc,trace_pauli_pair_projector_eq_zero a b hncoset,smul_zero]
    · simp
  rw [hs,← Matrix.mul_assoc,pauli_square,one_mul,smul_eq_mul] at htrace
  exact (mul_eq_zero.mp htrace).resolve_right
    (trace_jointProjector_ne_zero (Nat.zero_lt_of_lt r.isLt) a b)

/-- These literal orthogonal rays already span all sector operators. -/
theorem canonicalSectorRay_span {n : ℕ} (hn : Even n) (hn₂ : 2 ≤ n) (a b : Bit)
    {r s : Fin n} (hrs : r ≠ s) :
    Submodule.span ℂ (Set.range (canonicalSectorRay a b r s)) = ⊤ := by
  apply (canonicalSectorRay_linearIndependent hn a b hrs).span_eq_top_of_card_eq_finrank'
  rw [card_freeMaskData hrs,Module.finrank_linearMap,finrank_jointSector hn hn₂,← mul_pow]
  norm_num

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
