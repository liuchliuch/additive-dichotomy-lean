import AdditiveDichotomyRebuild.NativeCanonicalWeilOrbits
import CFSG.ClassicalGroups.UnitaryFlag.GramForm
import CFSG.LieType.Universal.Unitary.Comparison

/-! The orbit partition for the actual antidiagonal matrix model of SU(n,2). -/

namespace AdditiveDichotomyRebuild.NativeCanonicalWeilOrbits

open CFSG.ClassicalGroups.UnitaryFlag CFSG.LinearGroups
open CFSG.LocalAnalysis.ComponentInitial CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits Matrix
open scoped Matrix BigOperators

noncomputable section

variable {K : Type} [Field K] [Finite K] [CharP K 2] {n : ℕ}

abbrev StandardSU (K : Type) [Field K] [Finite K] [CharP K 2] (n : ℕ) :=
  SU (unitaryInvolution K 2 1) n

omit [Finite K] [CharP K 2] in
theorem fourField (hK : Nat.card K = 4) : UnitaryFieldData 2 1 K :=
  ⟨Nat.prime_two, le_rfl, by simpa using hK⟩

/-- The sesquilinear form on the same vector model as the canonical natural label action. -/
abbrev naturalForm (hK : Nat.card K = 4) (n : ℕ) :=
  gramForm (fourField hK) (antidiag n : Matrix (Fin n) (Fin n) K)

theorem naturalForm_isSymm (hK : Nat.card K = 4) : (naturalForm hK n).IsSymm := by
  apply gramForm_isSymm
  ext i j
  have hij : i = Fin.rev j ↔ j = Fin.rev i := by
    constructor <;> intro hij <;> simp [hij]
  simp [antidiag, hij, apply_ite]

theorem naturalForm_separatingLeft (hK : Nat.card K = 4) :
    (naturalForm hK n).SeparatingLeft :=
  gramForm_separatingLeft _ (det_antidiag_ne_zero n)

private theorem bar_eq_standard (hK : Nat.card K = 4) :
    (fourField hK).bar = (unitaryInvolution K 2 1).toRingHom := by
  ext a
  exact ((fourField hK).bar_apply a).trans (unitaryInvolution_apply K 2 1 a).symm

theorem toLin_mem_naturalFormSU_iff (hK : Nat.card K = 4) (A : GL (Fin n) K) :
    Matrix.GeneralLinearGroup.toLin A ∈ sesqSpecialUnitaryGroup (naturalForm hK n) ↔
      A ∈ StandardSU K n := by
  rw [toLin_mem_sesqSpecialUnitaryGroup_iff, mem_gramSU, mem_SU, bar_eq_standard hK]
  exact and_comm

/-- The matrix and form groups have identical actions after the standard matrix-to-linear map. -/
def naturalFormEquiv (hK : Nat.card K = 4) (n : ℕ) :
    StandardSU K n ≃ sesqSpecialUnitaryGroup (naturalForm hK n) :=
  Matrix.GeneralLinearGroup.toLin.toEquiv.subtypeEquiv fun A =>
    (toLin_mem_naturalFormSU_iff hK A).symm

/-- The natural action on column vectors, in the coordinates of the Pauli label module. -/
instance naturalAction : MulAction (StandardSU K n) (Fin n → K) where
  smul A x := (A.val : Matrix (Fin n) (Fin n) K) *ᵥ x
  one_smul := one_mulVec
  mul_smul A C x := (mulVec_mulVec x (A.val : Matrix (Fin n) (Fin n) K) C.val).symm

theorem naturalFormEquiv_apply (hK : Nat.card K = 4) (A : StandardSU K n)
    (x : Fin n → K) :
    ((naturalFormEquiv hK n A).val : _ →ₗ[K] _) x = A • x := rfl

theorem naturalNorm_eq_zero_or_eq_one (hK : Nat.card K = 4) (x : Fin n → K) :
    naturalForm hK n x x = 0 ∨ naturalForm hK n x x = 1 := by
  have hs := (naturalForm_isSymm (n := n) hK).eq x x
  rw [(fourField hK).bar_apply] at hs
  norm_num at hs
  have hprod : naturalForm hK n x x * (naturalForm hK n x x - 1) = 0 := by
    linear_combination hs
  exact (mul_eq_zero.mp hprod).imp id sub_eq_zero.mp

theorem naturalNorm_smul (hK : Nat.card K = 4) (A : StandardSU K n) (x : Fin n → K) :
    naturalForm hK n (A • x) (A • x) = naturalForm hK n x x := by
  simp only [← naturalFormEquiv_apply hK]
  exact mem_sesqUnitaryGroup.mp
    (mem_sesqSpecialUnitaryGroup.mp (naturalFormEquiv hK n A).property).1 x x

/-- Orbit labels zero, nonzero isotropic, and norm one. -/
def orbitKind (hK : Nat.card K = 4) (x : Fin n → K) : Fin 3 := by
  classical
  exact if x = 0 then 0 else if naturalForm hK n x x = 0 then 1 else 2

theorem orbitKind_smul (hK : Nat.card K = 4) (A : StandardSU K n) (x : Fin n → K) :
    orbitKind hK (A • x) = orbitKind hK x := by
  classical
  have hz : A • x = 0 ↔ x = 0 := by
    constructor
    · intro hz
      apply (LinearMap.GeneralLinearGroup.toLinearEquiv
        (naturalFormEquiv hK n A).val).injective
      change ((naturalFormEquiv hK n A).val : (Fin n → K) →ₗ[K] (Fin n → K)) x =
        ((naturalFormEquiv hK n A).val : (Fin n → K) →ₗ[K] (Fin n → K)) 0
      rw [naturalFormEquiv_apply, map_zero, hz]
    · rintro rfl
      rw [← naturalFormEquiv_apply hK, map_zero]
  simp only [orbitKind, hz, naturalNorm_smul]

theorem exists_standardSU_smul_eq (hK : Nat.card K = 4) (hn : 3 ≤ n) {x y : Fin n → K}
    (hkind : orbitKind hK x = orbitKind hK y) :
    ∃ A : StandardSU K n, A • x = y := by
  classical
  have hdim : 3 ≤ Module.finrank K (Fin n → K) := by simpa using hn
  by_cases hx0 : x = 0
  · have hy0 : y = 0 := by
      by_contra hy0
      by_cases hy : naturalForm hK n y y = 0 <;> simp [orbitKind, hx0, hy0, hy] at hkind
    exact ⟨1, by simp [hx0, hy0]⟩
  have hy0 : y ≠ 0 := by
    intro hy0
    by_cases hx : naturalForm hK n x x = 0 <;> simp [orbitKind, hx0, hy0, hx] at hkind
  have hs : ∃ g : sesqSpecialUnitaryGroup (naturalForm hK n),
      (g.val : _ →ₗ[K] _) x = y := by
    by_cases hx : naturalForm hK n x x = 0
    · have hy : naturalForm hK n y y = 0 := by
        by_contra hy
        simp [orbitKind, hx0, hy0, hx, hy] at hkind
      exact exists_specialUnitary_map_isotropic (naturalForm_isSymm (n := n) hK)
        (naturalForm_separatingLeft (n := n) hK) hdim hx0 hy0 hx hy
    · have hy : naturalForm hK n y y ≠ 0 := by
        intro hy
        simp [orbitKind, hx0, hy0, hx, hy] at hkind
      exact exists_specialUnitary_map_norm_one (naturalForm_isSymm (n := n) hK)
        (naturalForm_separatingLeft (n := n) hK) (by omega)
        ((naturalNorm_eq_zero_or_eq_one hK x).resolve_left hx)
        ((naturalNorm_eq_zero_or_eq_one hK y).resolve_left hy)
  obtain ⟨g, hg⟩ := hs
  refine ⟨(naturalFormEquiv hK n).symm g, ?_⟩
  rw [← naturalFormEquiv_apply hK, Equiv.apply_symm_apply, hg]

theorem orbitKind_surjective (hK : Nat.card K = 4) (hn : 2 ≤ n) :
    Function.Surjective (orbitKind hK (n := n)) := by
  classical
  let B := naturalForm hK n
  obtain ⟨e, he⟩ := (fourField hK).exists_orthonormal_basis (naturalForm_isSymm (n := n) hK)
    (naturalForm_separatingLeft (n := n) hK)
  have hdim : 2 ≤ Module.finrank K (Fin n → K) := by simpa using hn
  let i : Fin (Module.finrank K (Fin n → K)) := ⟨0, by omega⟩
  let j : Fin (Module.finrank K (Fin n → K)) := ⟨1, by omega⟩
  have hij : i ≠ j := fun H => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val H)
  have hii : B (e i) (e i) = 1 := by simpa using he i i
  have hjj : B (e j) (e j) = 1 := by simpa using he j j
  have hij' : B (e i) (e j) = 0 := by simpa [hij] using he i j
  have hji' : B (e j) (e i) = 0 := by simpa [Ne.symm hij] using he j i
  have hi0 : e i ≠ 0 := fun hi => by simp [hi] at hii
  have hiso : B (e i + e j) (e i + e j) = 0 := by
    simp only [map_add, LinearMap.add_apply, hii, hjj, hij', hji', add_zero, zero_add]
    rw [one_add_one_eq_two, CharTwo.two_eq_zero]
  have hiso0 : e i + e j ≠ 0 := by
    intro hz
    have := congrArg (B (e i)) hz
    simp [map_add, hii, hij'] at this
  intro c
  fin_cases c
  · exact ⟨0, by simp [orbitKind]⟩
  · refine ⟨e i + e j, ?_⟩
    have hnorm : naturalForm hK n (e i + e j) (e i + e j) = 0 := hiso
    simp only [orbitKind, ite_eq_right hiso0, ite_eq_left hnorm]
    decide
  · exact ⟨e i, by simp [orbitKind, hi0, show naturalForm hK n _ _ = 1 from hii]⟩

/-- Exactly three SU(n,2) orbits on its finite natural module. -/
def naturalOrbitEquiv (hK : Nat.card K = 4) (hn : 3 ≤ n) :
    Quotient (MulAction.orbitRel (StandardSU K n) (Fin n → K)) ≃ Fin 3 := by
  let F : Quotient (MulAction.orbitRel (StandardSU K n) (Fin n → K)) → Fin 3 :=
    Quotient.lift (orbitKind hK (n := n)) fun x y hxy => by
      obtain ⟨A, hA⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
      rw [← hA, orbitKind_smul]
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro hxy
        obtain ⟨A, hA⟩ := exists_standardSU_smul_eq hK hn (Eq.symm hxy)
        exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨A, hA⟩))
  · intro i
    obtain ⟨x, hx⟩ := orbitKind_surjective (n := n) hK (by omega) i
    exact ⟨Quotient.mk _ x, hx⟩

theorem card_naturalOrbits (hK : Nat.card K = 4) (hn : 3 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (StandardSU K n) (Fin n → K))) = 3 :=
  (Nat.card_congr (naturalOrbitEquiv hK hn)).trans (Nat.card_fin 3)

end

end AdditiveDichotomyRebuild.NativeCanonicalWeilOrbits
