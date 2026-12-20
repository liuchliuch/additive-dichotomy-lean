import AdditiveDichotomyRebuild.NativeCanonicalWeilTypesCollective
import AdditiveDichotomyRebuild.NativeExtraspecialPauliFrameBilinear
import CFSG.ClassicalGroups.Unitary.Finite
import CFSG.LieType.Steinberg.CentralExt.PerfectLift

/-! Perfectness removes the scalar ambiguity of ordinary canonical lifts.
The cubic central element is normalized by determinant and order. -/

namespace AdditiveDichotomyRebuild.NativeCanonicalWeilTypes

open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear
open NativeCanonicalWeilOrbits NativeCanonicalWeilCenter
open CFSG.LieType.Steinberg CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open GateSemantics TensorFrameReflection TensorMonomialReflection Matrix
open scoped Matrix Kronecker

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Finite K] [CharP K 2] {n : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem standardSU_isPerfect (hK : Nat.card K = 4) (hn : 4 ≤ n) :
    Group.IsPerfect (StandardSU K n) := by
  have hK' : Nat.card K = (2 ^ 1) ^ 2 := hK
  obtain ⟨P, hP⟩ := exists_wittMatrix hK' n
  let e := conjEquiv P hP
  haveI : Group.IsPerfect (SUid (unitaryInvolution K 2 1) n) :=
    CFSG.ClassicalGroups.Unitary.isPerfect_SUid
      (CFSG.ClassicalGroups.Unitary.isUnitaryInvolution_unitaryInvolution hK')
      (by omega) (fun hn' => by omega)
  exact Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective

private theorem project_ker_central : (project (ι := ι)).ker ≤ Subgroup.center (MatUnit ι) := by
  intro U hU
  obtain ⟨c, hc⟩ := (project_eq_iff U 1).mp (by simpa using hU)
  rw [hc, mul_one]
  exact Subgroup.mem_center_iff.mpr fun V => (FormConventionBridge.scalarMatrixUnit_commute c V).symm

/-- Two genuine homomorphisms with the same projective action coincide. -/
theorem lift_eq_of_projective_eq (hK : Nat.card K = 4) (hn : 4 ≤ n)
    (ρ τ : StandardSU K n →* MatUnit ι) (h : ∀ g, project (ρ g) = project (τ g)) :
    ρ = τ := by
  letI := standardSU_isPerfect hK hn
  apply eq_of_comp_eq_of_isPerfect project_ker_central
  exact MonoidHom.ext h

/-- The determinant character of every ordinary lift is trivial. -/
theorem lift_det_eq_one (hK : Nat.card K = 4) (hn : 4 ≤ n)
    (ρ : StandardSU K n →* MatUnit ι) (g : StandardSU K n) :
    (ρ g : Mat ι).det = 1 := by
  haveI := standardSU_isPerfect hK hn
  let χ := Matrix.GeneralLinearGroup.det.comp ρ
  have hmem : g ∈ commutator (StandardSU K n) := by
    rw [Group.IsPerfect.commutator_eq_top]
    trivial
  exact congrArg Units.val (Abelianization.commutator_subset_ker χ hmem)

private theorem tensorPower_det_eq_one {D : UnaryMatrix} (hD : D.det = 1) (n : ℕ) :
    (tensorPower D n).det = 1 := by
  induction n with
  | zero =>
    have hzero : tensorPower D 0 = 1 := by
      ext y x
      have : y = x := Subsingleton.elim _ _
      simp [tensorPower, Matrix.one_apply, this]
    exact hzero ▸ det_one
  | succ n ih =>
    let e : Bits 1 ≃ Bit :=
      ⟨fun x => x 0, fun c _ => c, fun x => by funext i; fin_cases i; rfl, fun _ => rfl⟩
    let b : Bits (n + 1) ≃ Bits n × Bit :=
      (bitsBlockEquiv n 1).trans (Equiv.prodCongr (Equiv.refl _) e)
    have hmat : tensorPower D (n + 1) =
        reindex b.symm b.symm (tensorPower D n ⊗ₖ D) := by
      ext y x
      rw [tensorPower_add_apply]
      change _ = tensorPower D n (fun i => y (leftIndex i)) (fun i => x (leftIndex i)) *
        D (y (rightIndex (0 : Fin 1))) (x (rightIndex (0 : Fin 1)))
      rw [show tensorPower D 1 (fun i => y (rightIndex i)) (fun i => x (rightIndex i)) =
        D (y (rightIndex (0 : Fin 1))) (x (rightIndex (0 : Fin 1))) by
          simp [tensorPower]]
    rw [hmat, det_reindex_self, det_kronecker, ih, hD, one_pow, one_pow, mul_one]

private theorem eq_of_projective_eq_and_cube_and_det (A B : MatUnit ι)
    (hP : project A = project B) (hA3 : A ^ 3 = 1) (hB3 : B ^ 3 = 1)
    (hA : (A : Mat ι).det = 1) (hB : (B : Mat ι).det = 1)
    (hcard : Nat.Coprime 3 (Fintype.card ι)) : A = B := by
  obtain ⟨c, hc⟩ := (project_eq_iff A B).mp hP
  have hc3 : c ^ 3 = 1 := by
    apply scalarHom_injective (ι := ι)
    have hs : Commute (scalarHom c) B := FormConventionBridge.scalarMatrixUnit_commute c B
    rw [hc, hs.mul_pow, hB3, mul_one] at hA3
    simpa only [map_pow, map_one] using hA3
  have hd : c ^ Fintype.card ι = 1 := by
    apply Units.ext
    have h := congrArg (fun T : MatUnit ι => (T : Mat ι).det) hc
    rw [Units.val_mul, scalarHom_val, smul_mul_assoc, one_mul, Matrix.det_smul, hA, hB, mul_one] at h
    exact h.symm
  have hord : orderOf c = 1 :=
    Nat.dvd_one.mp (hcard.gcd_eq_one ▸ Nat.dvd_gcd
      (orderOf_dvd_of_pow_eq_one hc3) (orderOf_dvd_of_pow_eq_one hd))
  rw [orderOf_eq_one_iff.mp hord, map_one, one_mul] at hc
  exact hc

/-- A cubic element with the scalar Clifford's projective image equals its
actual collective unit. The determinant normalization fixes the phase. -/
theorem lift_cubic_central_eq_collective (hK : Nat.card K = 4) (hn : 4 ≤ n)
    (ρ : StandardSU K n →* MatUnit (Bits n)) (g : StandardSU K n) (hg : g ^ 3 = 1)
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (hD3 : D ^ 3 = 1) (hD : D.det = 1)
    (hP : project (ρ g) = project (collectiveUnit D n hU)) :
    ρ g = collectiveUnit D n hU := by
  refine eq_of_projective_eq_and_cube_and_det _ _ hP ?_ ?_ (lift_det_eq_one hK hn ρ g)
    (tensorPower_det_eq_one hD n) ?_
  · rw [← map_pow, hg, map_one]
  · apply Units.ext
    change tensorPower D n ^ 3 = 1
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_pow, map_one]
    change collectiveOperator D n ^ 3 = 1
    rw [collectiveOperator_pow, hD3, collectiveOperator, tensorPower_one, map_one]
  · have hcard : Fintype.card (Bits n) = 2 ^ n := by simp [Bits, Bit]
    rw [hcard]
    exact (by decide : Nat.Coprime 3 2).pow_right n

end

end AdditiveDichotomyRebuild.NativeCanonicalWeilTypes
