import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSUNormalizerHerm
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSUCentralizerOrder
import CFSG.ClassicalGroups.Orthogonal.Matrix
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Solvable

/-! The binary normalizer modulo its natural special unitary subgroup
has a field component of order at most two and a determinant component
of order at most three. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary
open Matrix

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

abbrev suCoreInNormalizer (K : Type) [Field K] [Finite K] [CharP K 2] (n : ℕ) :
    Subgroup (suNormalizer K n) := (suImage K n).subgroupOf (suNormalizer K n)

abbrev suNormalizerLinearKernel (hK : Fintype.card K = 4) (hn : 4 ≤ n) :
    Subgroup (suNormalizer K n) := (normalizerFieldHom hK hn).ker

private def linearKernelEquiv (hK : Fintype.card K = 4) (hn : 4 ≤ n) :
    suNormalizerLinearKernel hK hn →* ((Fin n → K) ≃ₗ[K] (Fin n → K)) where
  toFun f :=
    { toAddEquiv := f.val.val.toAdd
      map_smul' := (normalizerFieldHom_eq_one_iff hK hn f.val).mp f.property }
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

private def linearKernelMatrix (hK : Fintype.card K = 4) (hn : 4 ≤ n) :
    suNormalizerLinearKernel hK hn →* GL (Fin n) K :=
  (CFSG.ClassicalGroups.Orthogonal.toLinEquiv (Fin n) K).symm.toMonoidHom.comp
    (linearKernelEquiv hK hn)

private theorem linearKernelMatrix_mulVec (hK : Fintype.card K = 4) (hn : 4 ≤ n)
    (f : suNormalizerLinearKernel hK hn) (x : Fin n → K) :
    (linearKernelMatrix hK hn f : Matrix (Fin n) (Fin n) K) *ᵥ x = f.val.val.toAdd x := by
  change CFSG.ClassicalGroups.Orthogonal.toLinEquiv (Fin n) K (linearKernelMatrix hK hn f) x = _
  unfold linearKernelMatrix
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
  rfl

/-- The determinant of the actual four-element-field linear part. -/
def normalizerLinearDet (hK : Fintype.card K = 4) (hn : 4 ≤ n) :
    suNormalizerLinearKernel hK hn →* Kˣ :=
  Matrix.GeneralLinearGroup.det.comp (linearKernelMatrix hK hn)

theorem suCore_le_linearKernel (hK : Fintype.card K = 4) (hn : 4 ≤ n) :
    suCoreInNormalizer K n ≤ suNormalizerLinearKernel hK hn := by
  rintro f ⟨g,hg⟩
  apply (normalizerFieldHom_eq_one_iff hK hn f).mpr
  intro a x
  change naturalSUAction K n g = f.val at hg
  rw [← hg]
  exact smul_comm g a x

/-- The kernel of determinant on the linear part is precisely the
original natural special unitary image. -/
theorem normalizerLinearDet_ker (hK : Fintype.card K = 4) (hn : 4 ≤ n) :
    (normalizerLinearDet hK hn).ker = (suCoreInNormalizer K n).subgroupOf
      (suNormalizerLinearKernel hK hn) := by
  ext f
  change normalizerLinearDet hK hn f = 1 ↔ f.val.val ∈ suImage K n
  constructor
  · intro hdet
    let A := linearKernelMatrix hK hn f
    have hd : (A : Matrix (Fin n) (Fin n) K).det = 1 := congrArg Units.val hdet
    have hA : A ∈ naturalSU K n := by
      apply (mem_SUid_iff (sigmaFour K)).mpr
      refine ⟨hd,fun x y => ?_⟩
      change herm (sigmaFour K) ((linearKernelMatrix hK hn f : Matrix (Fin n) (Fin n) K) *ᵥ x)
        ((linearKernelMatrix hK hn f : Matrix (Fin n) (Fin n) K) *ᵥ y) = herm (sigmaFour K) x y
      rw [linearKernelMatrix_mulVec,linearKernelMatrix_mulVec]
      exact normalizer_hermitian_of_field_one hK hn f.val f.property x y
    refine ⟨⟨A,hA⟩,?_⟩
    change (naturalSUAction K n ⟨A,hA⟩).toAdd = f.val.val.toAdd
    apply AddEquiv.ext
    intro x
    exact linearKernelMatrix_mulVec hK hn f x
  · rintro ⟨g,hg⟩
    have hA : linearKernelMatrix hK hn f = g.val := by
      apply Units.ext
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [linearKernelMatrix_mulVec,← hg]
      rfl
    apply Units.ext
    change (linearKernelMatrix hK hn f : Matrix (Fin n) (Fin n) K).det = 1
    rw [hA]
    exact ((mem_SUid_iff (sigmaFour K)).mp g.property).1

/-- The full normalizer index over the natural SU subgroup divides six. -/
theorem suCore_index_dvd_six (hK : Fintype.card K = 4) (hn : 4 ≤ n) :
    (suCoreInNormalizer K n).index ∣ 6 := by
  have h₂ : (suNormalizerLinearKernel hK hn).index ∣ 2 := by
    rw [suNormalizerLinearKernel,Subgroup.index_ker,← ringAut_four_card hK]
    exact Subgroup.card_subgroup_dvd_card _
  have h₃ : (suCoreInNormalizer K n).relIndex (suNormalizerLinearKernel hK hn) ∣ 3 := by
    have hcard : Nat.card Kˣ = 3 := by rw [Nat.card_units,Nat.card_eq_fintype_card,hK]
    rw [Subgroup.relIndex,← normalizerLinearDet_ker,Subgroup.index_ker,← hcard]
    exact Subgroup.card_subgroup_dvd_card _
  rw [← Subgroup.relIndex_mul_index (suCore_le_linearKernel hK hn)]
  exact Nat.mul_dvd_mul h₃ h₂

/-- The same bound holds for every overgroup of the natural SU subgroup
contained in its binary normalizer. -/
theorem suCore_relIndex_dvd_six (hK : Fintype.card K = 4) (hn : 4 ≤ n)
    (Q : Subgroup (BinaryAutomorphism K n)) (hU : suImage K n ≤ Q) (hQ : Q ≤ suNormalizer K n) :
    (suImage K n).relIndex Q ∣ 6 := by
  have hd : (suImage K n).relIndex Q ∣ (suImage K n).relIndex (suNormalizer K n) :=
    dvd_of_mul_right_eq _ (Subgroup.relIndex_mul_relIndex _ _ _ hU hQ)
  exact hd.trans (suCore_index_dvd_six hK hn)

/-- The full normalizer quotient is an extension of a determinant
subgroup of the field units by the field automorphism group. -/
theorem suNormalizer_quotient_solvable (hK : Fintype.card K = 4) (hn : 4 ≤ n) :
    Group.IsSolvable (suNormalizer K n ⧸ suCoreInNormalizer K n) := by
  let T := suNormalizerLinearKernel hK hn
  let U := suCoreInNormalizer K n
  let S := U.subgroupOf T
  let D := normalizerLinearDet hK hn
  have hD : D.ker = S := normalizerLinearDet_ker hK hn
  let e := (QuotientGroup.quotientMulEquivOfEq hD.symm).trans (QuotientGroup.quotientKerEquivRange D)
  have : Group.IsSolvable (T ⧸ S) :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  let _ : IsCyclic (RingAut K) := isCyclic_of_prime_card (ringAut_four_card hK)
  let i : T ⧸ S →* suNormalizer K n ⧸ U := QuotientGroup.map S U T.subtype le_rfl
  let π : suNormalizer K n ⧸ U →* RingAut K :=
    QuotientGroup.lift U (normalizerFieldHom hK hn) (suCore_le_linearKernel hK hn)
  apply Group.isSolvable_of_ker_le_range i π
  intro x hx
  obtain ⟨f,rfl⟩ := QuotientGroup.mk'_surjective U x
  exact ⟨QuotientGroup.mk' S ⟨f,hx⟩,rfl⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
