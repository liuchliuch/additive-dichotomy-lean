import AdditiveDichotomyRebuild.NativePhysicalV4Faithful
import AdditiveDichotomyRebuild.NativeLocalFrameDescentPauli

/-! Descent from the actual physical centralizer rays in the joint sector
to the full original matrix Pauli normalizer, with two spectators. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics PauliSamplingCoordinates Matrix
open NativeFiniteTowerCliffordAssemblyLocalAlgebras NativeLocalFrameDescent
open GlobalCommonDiagonal LocalAdjointProductRigidity
open OneSitePauliAlgebra (pauliX pauliZ)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def axisLabel (z : Bool) : Fin 4 := if z then 3 else 1

def oneSiteLabel {n : ℕ} (c : Fin 4) (i : Fin n) : Label n :=
  fun j => if j = i then c else 0

def pairLabel {n : ℕ} (c : Fin 4) (i j : Fin n) : Label n :=
  fun t => if t = i ∨ t = j then c else 0

theorem sitePauli_eq_labeled {n : ℕ} (i : Fin n) (z : Bool) :
    (sitePauli z i).val = pauli (oneSiteLabel (axisLabel z) i) := by
  rw [sitePauli_val]
  change tensor (siteFactors i (axis z)) = tensor (fun j => unaryPauli (oneSiteLabel (axisLabel z) i j))
  congr 1
  funext j
  by_cases h : j = i <;> cases z <;> simp [siteFactors,oneSiteLabel,axis,axisLabel,h,unaryPauli]

private theorem factorProduct_comm (a b : Fin 4) : factorProduct a b = factorProduct b a := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem factorProduct_zero_right (a : Fin 4) : factorProduct a 0 = a := by
  fin_cases a <;> rfl

private theorem factorPhase_zero_left (a : Fin 4) : factorPhase 0 a = 1 := by
  fin_cases a <;> rfl

private theorem factorPhase_zero_right (a : Fin 4) : factorPhase a 0 = 1 := by
  fin_cases a <;> rfl

private theorem factorPhase_square_comm (a b : Fin 4) : factorPhase a b ^ 2 = factorPhase b a ^ 2 := by
  fin_cases a <;> fin_cases b <;> simp [factorPhase,pow_two,Complex.I_mul_I]

theorem pairLabel_supported {n : ℕ} (c : Fin 4) (i j : Fin n) {S : Set (Fin n)}
    (hi : i ∈ S) (hj : j ∈ S) : pairLabel c i j ∈ supportedLabels S := by
  intro t ht
  have hti : t ≠ i := fun h => ht (h ▸ hi)
  have htj : t ≠ j := fun h => ht (h ▸ hj)
  simp [pairLabel,hti,htj]

private theorem sitePauli_pair_eq_labeled {n : ℕ} {i j : Fin n} (hij : i ≠ j) (z : Bool) :
    (sitePauli z i).val * (sitePauli z j).val = pauli (pairLabel (axisLabel z) i j) := by
  rw [sitePauli_eq_labeled,sitePauli_eq_labeled,pauli_product]
  have hlabel : labelProduct (oneSiteLabel (axisLabel z) i) (oneSiteLabel (axisLabel z) j) =
      pairLabel (axisLabel z) i j := by
    funext t
    by_cases hi : t = i
    · subst t
      simp [labelProduct,oneSiteLabel,pairLabel,hij,factorProduct_zero_right]
    · simp [labelProduct,oneSiteLabel,pairLabel,hi,factorProduct_zero_left]
  have hphase : labelPhase (oneSiteLabel (axisLabel z) i) (oneSiteLabel (axisLabel z) j) = 1 := by
    apply Finset.prod_eq_one
    intro t _
    by_cases hi : t = i
    · subst t
      simp [oneSiteLabel,hij,factorPhase_zero_right]
    · simp [oneSiteLabel,hi,factorPhase_zero_left]
  rw [hlabel,hphase,one_smul]

private theorem product_pair_values {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a : Fin 4) (f : Fin 4 → ℂ) (h0 : f 0 = 1) :
    (∏ t : Fin n, f (pairLabel a i j t)) = f a ^ 2 := by
  have he (t : Fin n) : f (pairLabel a i j t) =
      (if t = i then f a else 1) * (if t = j then f a else 1) := by
    by_cases hi : t = i
    · subst t
      simp [pairLabel,hij]
    · by_cases hj : t = j
      · subst t
        simp [pairLabel,hij.symm]
      · simp [pairLabel,hi,hj,h0]
  simp_rw [he,Finset.prod_mul_distrib]
  simp [pow_two]

/-- Both global axes commute with every same-axis physical pair. -/
theorem pairLabel_commutesWithGlobals {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : Fin 4) :
    CommutesWithGlobals (pauli (pairLabel a i j)) := by
  have h (b : Fin 4) : Commute (pauli (pairLabel a i j)) (globalPauli n b) := by
    let p := pairLabel a i j
    let q := globalLabel n b
    change pauli p * pauli q = pauli q * pauli p
    rw [pauli_product p q,pauli_product q p]
    have hl : labelProduct p q = labelProduct q p := by
      funext t
      exact factorProduct_comm (p t) (q t)
    have hp : labelPhase p q = factorPhase a b ^ 2 :=
      product_pair_values hij a (fun c => factorPhase c b) (factorPhase_zero_left b)
    have hq : labelPhase q p = factorPhase b a ^ 2 :=
      product_pair_values hij a (factorPhase b) (factorPhase_zero_right b)
    rw [hl,hp,hq,factorPhase_square_comm]
  exact ⟨h 1,h 3⟩

private theorem sitePauli_val_square {n : ℕ} (i : Fin n) (z : Bool) :
    (sitePauli z i).val * (sitePauli z i).val = 1 := by
  cases z
  · exact xPauli_mul_self i
  · exact zPauli_mul_self i

private theorem mem_pauliSubgroup_of_scaled_pauli_involution {n : ℕ} (A : (QubitMatrix n)ˣ)
    (hA₂ : A.val * A.val = 1) (p : Label n) (c : ℂ) (hA : A.val = c • pauli p) :
    A ∈ pauliSubgroup n := by
  have hs : c^2 • (1 : QubitMatrix n) = 1 := by
    simpa only [hA,smul_mul_assoc,mul_smul_comm,smul_smul,pauli_square,pow_two] using hA₂
  let x : Bits n := fun _ => 0
  have hc : c^2 = 1 := by
    simpa using congrFun (congrFun hs x) x
  have he : (c-1)*(c+1) = 0 := by
    linear_combination hc
  rcases mul_eq_zero.mp he with hp | hn
  · have h := sub_eq_zero.mp hp
    have hval : A = pauliUnit p := by
      apply Units.ext
      change A.val = pauli p
      rw [hA,h,one_smul]
    rw [hval]
    exact pauliUnit_mem p
  · have h := add_eq_zero_iff_eq_neg.mp hn
    have hphase : (phasePauliUnit n * phasePauliUnit n).val = (-1:ℂ) • (1 : QubitMatrix n) := by
      change (Complex.I • (1 : QubitMatrix n)) * (Complex.I • (1 : QubitMatrix n)) = _
      rw [smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,Complex.I_mul_I]
    have hval : A = (phasePauliUnit n * phasePauliUnit n) * pauliUnit p := by
      apply Units.ext
      change A.val = (phasePauliUnit n * phasePauliUnit n).val * pauli p
      rw [hphase,smul_mul_assoc,one_mul,hA,h]
    rw [hval]
    exact (pauliSubgroup n).mul_mem ((pauliSubgroup n).mul_mem (phasePauliUnit_mem n)
      (phasePauliUnit_mem n)) (pauliUnit_mem p)

private theorem conjugate_site_of_spectator {n : ℕ} {S : Set (Fin n)} {U : QubitMatrix n}
    (hU : U ∈ localSpace S) (hu : IsUnitary U) (i : Fin n) (hi : i ∉ S) (z : Bool) :
    conjugate U (sitePauli z i).val = (sitePauli z i).val := by
  rw [conjugate,sitePauli_val,local_operator_commutes_site hU i hi,Matrix.mul_assoc,hu.2,mul_one]

/-- If the joint sector rays are identified with the physical centralizer
quotient, preservation of those rays by a local gate with two spectators
implies the actual physical Clifford condition. -/
theorem clifford_of_jointSector_physical_rays {n : ℕ} (hn : Even n)
    (a b : Bit) (S : Finset (Fin n)) {j k : Fin n} (hjk : j ≠ k)
    (hj : j ∉ S) (hk : k ∉ S) {U : QubitMatrix n}
    (hU : U ∈ localSpace (S : Set (Fin n))) (hu : IsUnitary U)
    (hRay : ∀ p : Label n, CommutesWithGlobals (pauli p) → ∃ (q : Label n) (c : ℂ),
      CommutesWithGlobals (pauli q) ∧ c ≠ 0 ∧
        jointCompressed a b (conjugate U (pauli p)) = c • jointCompressed a b (pauli q)) :
    IsCliffordUnitary U := by
  refine ⟨hu,normalizer_of_sites (toMatrixUnit U hu) fun i z => ?_⟩
  let W := toMatrixUnit U hu
  let C := W * sitePauli z i * W⁻¹
  change C ∈ pauliSubgroup n
  have hval : C.val = conjugate U (sitePauli z i).val := rfl
  by_cases hi : i ∈ S
  · have hij : i ≠ j := fun he => hj (he ▸ hi)
    let T := insert j S
    have hkT : k ∉ (T : Set (Fin n)) := by simp [T,hjk.symm,hk]
    have hiT : i ∈ (T : Set (Fin n)) := Finset.mem_insert_of_mem hi
    have hjT : j ∈ (T : Set (Fin n)) := Finset.mem_insert_self _ _
    let p := pairLabel (axisLabel z) i j
    have hpT : pauli p ∈ localSpace (T : Set (Fin n)) := pauli_mem_localSpace _
      (pairLabel_supported _ _ _ hiT hjT)
    have hUT : U ∈ localSpace (T : Set (Fin n)) :=
      localSpace_mono (fun _ h => Finset.mem_insert_of_mem h) hU
    have hloc : conjugate U (pauli p) ∈ localSpace (T : Set (Fin n)) :=
      localSpace_mul_mem T (localSpace_mul_mem T hUT hpT) (localSpace_conjTranspose_mem T hUT)
    obtain ⟨q,c,_,hc,he⟩ := hRay p (pairLabel_commutesWithGlobals hij _)
    obtain ⟨r,_,d,_,hr⟩ := pauli_of_localSpace_of_compressed_pauliRay hn hkT a b hloc q hc he
    have hPair : conjugate U (sitePauli z i).val * (sitePauli z j).val = d • pauli r := by
      rw [← conjugate_site_of_spectator hU hu j hj z,conjugate_mul U hu,
        sitePauli_pair_eq_labeled hij]
      exact hr
    have hC : C.val = (d • pauli r) * (sitePauli z j).val := by
      calc
        _ = (conjugate U (sitePauli z i).val * (sitePauli z j).val) * (sitePauli z j).val := by
          rw [Matrix.mul_assoc,sitePauli_val_square,mul_one,hval]
        _ = _ := by rw [hPair]
    have hC₂ : C.val * C.val = 1 := by
      rw [hval,conjugate_mul U hu,sitePauli_val_square,conjugate,mul_one,hu.2]
    have hmul := hC
    rw [sitePauli_eq_labeled,smul_mul_assoc,pauli_product,smul_smul] at hmul
    exact mem_pauliSubgroup_of_scaled_pauli_involution C hC₂ _ _ hmul
  · have hC : C = sitePauli z i := Units.ext (hval.trans (conjugate_site_of_spectator hU hu i hi z))
    rw [hC]
    exact sitePauli_mem z i

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
